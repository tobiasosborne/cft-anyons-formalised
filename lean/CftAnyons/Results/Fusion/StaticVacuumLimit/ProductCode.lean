/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CyclicArc
public import CftAnyons.Defs.GroupCode
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.UnitSite
import CftAnyons.Defs.BinRun
import CftAnyons.ForMathlib.FinRotatePow
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.ForMathlib.RunWord
import CftAnyons.Results.Carrier.NeutralRingSchedule
import CftAnyons.Results.Carrier.UnitCodeRing
import CftAnyons.Results.Carrier.UnitSpinLift
import CftAnyons.Results.Fusion.ClockGroupCode
import CftAnyons.Results.Fusion.GroupCode
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.RingLocality
import CftAnyons.Results.Fusion.SiteSpinLift
import CftAnyons.Results.Fusion.StageAlgebra

/-!
# Lifts and rotation for product codes

A group code with one register state sends a spin word to one word of unit copies, one letter for
each group. An operator on the spins of a run of groups acts on these letters by its matrix, so it
lifts to the stage algebra without increasing the norm. The rotation of the ring by one group shifts
the letters.

## Main results

* `CategoryTheory.Center.exists_productLift`: the lift of an operator on a run of bins.
* `CategoryTheory.Center.rotation_comp_productCode`: the rotation by one group.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons ZMod
open ContinuousLinearMap
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

/-- The matrix of an operator in row form has at most its norm. -/
private theorem norm_rowMatrix_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (Matrix.of fun p q ↦ A (EuclideanSpace.single p 1) q))‖ ≤ ‖A‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  let x : EuclideanSpace ℂ κ := WithLp.toLp 2 fun q ↦ star (y q)
  have hx : ‖x‖ = ‖y‖ := by simp [x, EuclideanSpace.norm_eq]
  have hrow (p : κ) : Matrix.toEuclideanLin
      (Matrix.of fun p q ↦ A (EuclideanSpace.single p 1) q) y p = star (adjoint A x p) := by
    have h : ⟪adjoint A x, EuclideanSpace.single p 1⟫_ℂ = star (adjoint A x p) := by
      simp [EuclideanSpace.inner_single_right]
    rw [← h, adjoint_inner_left, PiLp.inner_apply]
    simp [x, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have h : ‖Matrix.toEuclideanLin (Matrix.of fun p q ↦ A (EuclideanSpace.single p 1) q) y‖ =
      ‖adjoint A x‖ := by
    simp only [EuclideanSpace.norm_eq, hrow, norm_star]
  refine h.trans_le ?_
  rw [← hx, ← LinearIsometryEquiv.norm_map adjoint A]
  exact le_opNorm _ _

/-- An operator that a coisometry carries to `T` has at most the norm of `T`. -/
private theorem norm_le_of_intertwine_unitary {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {W : E →L[ℂ] F} (hW : W ∘L adjoint W = 1) {S : F →L[ℂ] F} {T : E →L[ℂ] E}
    (h : S ∘L W = W ∘L T) : ‖S‖ ≤ ‖T‖ := by
  have hS : S = adjoint (adjoint W) ∘L T ∘L adjoint W := by
    calc S = S ∘L (W ∘L adjoint W) := by rw [hW]; rfl
      _ = (S ∘L W) ∘L adjoint W := rfl
      _ = _ := by rw [h, adjoint_adjoint]; rfl
  rw [hS]
  exact norm_adjoint_comp_comp_le (by rwa [adjoint_adjoint]) T

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Words

variable {X : C} {ι : Type*}

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem unitWord_comp {κ : Type*} (v : ι → (𝟙_ C ⟶ X)) (φ : κ → ι) (M : ℕ)
    (w : Fin M → κ) : unitWord (fun k ↦ v (φ k)) M w = unitWord v M (φ ∘ w) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [unitWord_succ, unitWord_succ, ih]
    rfl

variable [Fintype ι]

/-- The endomorphism of `r` cells that acts on the words by the matrix `t`. -/
private def wordLift (v : ι → (𝟙_ C ⟶ X)) {r : ℕ} (t : Matrix (Fin r → ι) (Fin r → ι) ℂ) :
    tensorPow X r ⟶ tensorPow X r :=
  ∑ p, ∑ q, t p q • ((unitWord v r p)† ≫ unitWord v r q)

private theorem unitWord_comp_wordLift {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) {r : ℕ}
    (t : Matrix (Fin r → ι) (Fin r → ι) ℂ) (u : Fin r → ι) :
    unitWord v r u ≫ wordLift v t = ∑ u', t u u' • unitWord v r u' := by
  have hw := hv.unitWord r
  rw [wordLift, Preadditive.comp_sum, Finset.sum_eq_single u]
  · rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Linear.comp_smul, ← Category.assoc, hw.1, Category.id_comp]
  · intro p _ hp
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [Linear.comp_smul, ← Category.assoc, hw.2 _ _ hp.symm, Limits.zero_comp, smul_zero]
  · simp

end Words

section Code

variable {Y : C} {n t d : ℕ} [NeZero n]

/-- The product code of the group letters `g`: the group code with one register state. -/
private abbrev productCode (n : ℕ) [NeZero n] (g : Fin d × Unit → (𝟙_ C ⟶ tensorPow Y t)) :
    SpinWords n d →L[ℂ] NeutralRing C Y (n * t) := groupCode (Λ := Unit) g fun _ ↦ 1

/-- The word of the group letters on the ring of groups. -/
private def groupKet (n : ℕ) [NeZero n] (g : Fin d × Unit → (𝟙_ C ⟶ tensorPow Y t))
    (w : ZMod n → Fin d) :
      RingSpace (Puncture.unit (C := C)).obj.obj Puncture.unit.dual (tensorPow Y t) n :=
  unitWord (fun x ↦ g (x, ())) n (w ∘ ZMod.finEquiv n)

private theorem productCode_apply (g : Fin d × Unit → (𝟙_ C ⟶ tensorPow Y t))
    (w : ZMod n → Fin d) : productCode n g (spinWordBasis n d w) =
      siteRegroup (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y t n rfl
        (groupKet n g w) := by
  refine (groupCode_apply g _ w).trans ?_
  rw [Fintype.sum_unique]
  refine (one_smul ℂ _).trans ?_
  refine Eq.trans ?_ (siteRegroup_apply (Puncture.unit (C := C)).obj.obj _ Y t n rfl
    (groupKet n g w)).symm
  rw [eqToHom_refl, Category.comp_id]
  exact congrArg (· ≫ (blockPowerIso Y t n).hom)
    (unitWord_comp g (fun x ↦ (x, ())) n (w ∘ ZMod.finEquiv n)).symm

variable (Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']

/-- The rotation by one group of `t` sites is the shift of the bins on a product code.
Auxiliary to `module: static-vacuum-limit.main`. -/
theorem rotation_comp_productCode (g : Fin d × Unit → (𝟙_ C ⟶ tensorPow Y t))
    {S : SpinWords n d →L[ℂ] SpinWords n d} (hS : IsBinShift (spinWordBasis n d) S) :
    (ringOp Puncture.unit.dual (ringRotation Puncture.unit.obj.obj Y Y' (n * t)).toLinearMap ^ t :
        NeutralRing C Y (n * t) →L[ℂ] NeutralRing C Y (n * t)) ∘L
        groupCode (Λ := Unit) g (fun _ ↦ 1) = groupCode (Λ := Unit) g (fun _ ↦ 1) ∘L S := by
  let _ := tensorPowExactPairing Y Y' t
  have : IsStandard (tensorPow Y t) (dualPow Y' t) := isStandard_tensorPowExactPairing Y Y' t
  have hz : (Puncture.unit (C := C)).obj.obj.2.IsUnitary := (Puncture.unit (C := C)).obj.property
  have h1 := siteRotation_comp_siteRegroup _ hz (Puncture.unit (C := C)).dual Y Y' t n rfl
  refine wordBasis_ext (b := spinWordBasis n d) fun w ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hS w]
  refine (congrArg _ (productCode_apply g w)).trans (Eq.trans ?_ (productCode_apply g _).symm)
  refine (DFunLike.congr_fun h1 (groupKet n g w)).trans
    (congrArg (siteRegroup (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y t n rfl) ?_)
  have hw (f : 𝟙_ C ⟶ tensorPow (tensorPow Y t) n) : 𝟙 (𝟙_ C) ≫ f = f := Category.id_comp f
  refine (congrArg (ringRotation (Puncture.unit (C := C)).obj.obj (tensorPow Y t) (dualPow Y' t) n)
    (hw _).symm).trans ((ringRotation_comp_unitWord _ hz (tensorPow Y t)
      (dualPow Y' t) _ n (𝟙 (𝟙_ C)) _).trans ((hw _).trans ?_))
  refine congrArg (unitWord (fun x ↦ g (x, ())) n) (funext fun i ↦ congrArg w ?_)
  obtain ⟨i, rfl⟩ := (finRotate n).surjective i
  rw [Equiv.symm_apply_apply, finEquiv_finRotate, add_sub_cancel_right]

/-- The lift of an operator on `r` bins from the bin `j`: an element of the algebra of the `r`
groups that has at most the norm of the operator at all punctures together and acts on a product
code as the operator, as does its adjoint. Auxiliary to `module: static-vacuum-limit.main`. -/
theorem exists_productLift [NeZero d] [NeZero (n * t)] {r l : ℕ}
    {g : Fin d × Unit → (𝟙_ C ⟶ tensorPow Y t)} (hg : IsUnitCopies g) (hr : r < n)
    (h : t * r + l = n * t) (j : ZMod n) (O : SpinWords n d →L[ℂ] SpinWords n d)
    (hO : IsBinSupportedOn (spinWordBasis n d) (cyclicArc n r j : Set (ZMod n)) O) :
    ∃ x ∈ stageArc Y Y' h (((t : ℤ) * (j.val : ℤ) : ℤ) : ZMod (n * t)), ‖x‖ ≤ ‖O‖ ∧
      stageProjection Y _ x ∘L groupCode (Λ := Unit) g (fun _ ↦ 1) =
        groupCode (Λ := Unit) g (fun _ ↦ 1) ∘L O ∧
      stageProjection Y _ (star x) ∘L groupCode (Λ := Unit) g (fun _ ↦ 1) =
        groupCode (Λ := Unit) g (fun _ ↦ 1) ∘L adjoint O := by
  let _ := tensorPowExactPairing Y Y' t
  have : IsStandard (tensorPow Y t) (dualPow Y' t) := isStandard_tensorPowExactPairing Y Y' t
  have hz : (Puncture.unit (C := C)).obj.obj.2.IsUnitary := (Puncture.unit (C := C)).obj.property
  let v (x : Fin d) := g (x, ())
  have hv : IsUnitCopies v := ⟨fun x ↦ hg.1 _, fun x y hxy ↦ hg.2 _ _ (by simpa using hxy)⟩
  have hk : r + (n - r) = n := Nat.add_sub_of_le hr.le
  obtain ⟨A, hAn, -, hA⟩ := hO.exists_run_operator hk j
  let M (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :
      Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ := .of fun p q ↦ A (EuclideanSpace.single p 1) q
  have hM : (wordLift v (M A))† = wordLift v (M (adjoint A)) := by
    refine (dagger_wordLift v r (M A)).trans (congrArg (wordLift v) ?_)
    ext p q
    have := adjoint_inner_right A (EuclideanSpace.single q 1) (EuclideanSpace.single p 1)
    simpa [M, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using this.symm
  obtain ⟨x, hx, hblock⟩ := exists_siteGate Y Y' (m := t) (N := n) rfl hk (mul_comm t r) h
    (j.val : ℤ) (((t : ℤ) * (j.val : ℤ) : ℤ) : ZMod (n * t)) (by rw [mul_comm (t : ℤ)])
    (wordLift v (M A))
  let W := siteRegroup (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y t n rfl
  let G (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :=
    ringOp Puncture.unit.dual
      (arcOp (Puncture.unit (C := C)).obj.obj (tensorPow Y t) (dualPow Y' t) hk (j.val : ℤ)
        (wordLift v (M A)))
  let S : RingSpace (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y (n * t) →L[ℂ]
      RingSpace (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y (n * t) :=
    stageProjection Y (n * t) x
  have hW := siteRegroup_unitary (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y t n rfl
  have hS : S ∘L W = W ∘L G A := by
    have := hblock Puncture.unit
    change stageProjection Y (n * t) x ∘L _ = _
    rw [stageProjection_apply]
    exact this
  have hGs : adjoint (G A) = G (adjoint A) := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro a b
    have := traceForm_arcOp _ hz (Puncture.unit (C := C)).dual (tensorPow Y t) (dualPow Y' t) hk
      (j.val : ℤ) ((wordLift v (M A))†) a b
    rw [DaggerCategory.dagger_dagger, hM] at this
    exact this
  have hSs : adjoint S ∘L W = W ∘L G (adjoint A) := by
    rw [← hGs]
    calc adjoint S ∘L W = (W ∘L adjoint W) ∘L adjoint S ∘L W := by rw [hW.2]; rfl
      _ = W ∘L adjoint (S ∘L W) ∘L W := by rw [ContinuousLinearMap.adjoint_comp]; rfl
      _ = W ∘L adjoint (G A) ∘L (adjoint W ∘L W) := by
          rw [hS, ContinuousLinearMap.adjoint_comp]; rfl
      _ = _ := by rw [hW.1]; rfl
  have hG (A) (u : Fin r → Fin d) (e : Fin (n - r) → Fin d) :
      G A (groupKet n g (runWord hk j u e)) =
        ∑ u', A (EuclideanSpace.single u 1) u' • groupKet n g (runWord hk j u' e) := by
    have hw (f : 𝟙_ C ⟶ tensorPow (tensorPow Y t) n) : 𝟙 (𝟙_ C) ≫ f = f := Category.id_comp f
    have hket (u : Fin r → Fin d) : groupKet n g (runWord hk j u e) =
        𝟙 (𝟙_ C) ≫ unitWord v n (Fin.append u e ∘ Fin.cast hk.symm ∘
          ⇑(finRotate n ^ (-(j.val : ℤ)))) :=
      (congrArg (unitWord v n) (funext fun i ↦ runWord_finEquiv hk j u e i)).trans (hw _).symm
    simp only [hket]
    exact arcOp_comp_unitWord _ hz (tensorPow Y t) (dualPow Y' t) v hk _ (M A)
      (unitWord_comp_wordLift hv (M A)) (j.val : ℤ) (𝟙 (𝟙_ C)) u e
  have key {S' : RingSpace (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y (n * t) →L[ℂ]
        RingSpace (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y (n * t)} {A}
      {O : SpinWords n d →L[ℂ] SpinWords n d}
      (hS' : S' ∘L W = W ∘L G A) (hO' : ∀ u e, O (spinWordBasis n d (runWord hk j u e)) =
        ∑ u', A (EuclideanSpace.single u 1) u' • spinWordBasis n d (runWord hk j u' e)) :
      S' ∘L productCode n g = productCode n g ∘L O := by
    refine wordBasis_ext (b := spinWordBasis n d) fun y ↦ ?_
    obtain ⟨u, e, rfl⟩ := runWord_surjective hk j y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hO', map_sum]
    refine (congrArg S' (productCode_apply g _)).trans
      ((DFunLike.congr_fun hS' _).trans ((congrArg W (hG A u e)).trans ?_))
    rw [map_sum]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [map_smul, map_smul]
    exact congrArg _ (productCode_apply g _).symm
  refine ⟨x, hx, ?_, key hS fun u e ↦ (hA u e).1, ?_⟩
  · refine (norm_le_of_blocks x fun p ↦ ?_).trans hAn
    have hWp := siteRegroup_unitary p.obj.obj p.dual Y t n rfl
    exact (norm_le_of_intertwine_unitary hWp.2 (hblock p)).trans
      ((norm_ringOp_arcOp_wordLift_le p.obj.obj p.obj.property p.dual (tensorPow Y t)
        (dualPow Y' t) hv hk (M A) (j.val : ℤ)).trans (norm_rowMatrix_le A))
  · rw [map_star]
    exact key hSs fun u e ↦ (hA u e).2

end Code

end CategoryTheory.Center
