/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CyclicArc
public import CftAnyons.Defs.SpinArc
public import CftAnyons.Defs.SpinGate
public import CftAnyons.Defs.UnitaryFusion.UnitBlock
public import CftAnyons.ForMathlib.FinRotatePow
public import CftAnyons.Results.Carrier.NeutralRingIdle
public import CftAnyons.Results.Carrier.NeutralRingSchedule
public import CftAnyons.Results.Carrier.UnitCodeRing
public import CftAnyons.Results.Carrier.UnitSpinLift

/-!
# Spin operators on the groups of the neutral ring

An operator on an arc of `r` bins is a matrix `A` on the words of length `r`. The spin gate of `A`
acts on `r` groups of `R` blocks. Its arc operators have norm at most `‖A‖` at every puncture, and
on the neutral ring the comparison map intertwines them with `A` on the arc, also over the seam.
-/

@[expose] public section

universe v u

open CftAnyons CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CftAnyons

open ContinuousLinearMap

/-! ### Operators on an arc of bins -/

private theorem spin_ext {n d : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : SpinWords n d →L[ℂ] F}
    (h : ∀ w, S (EuclideanSpace.single w 1) = T (EuclideanSpace.single w 1)) : S = T :=
  wordBasis_ext (b := spinWordBasis n d) fun w ↦ by
    simpa [OrthonormalBasis.coe_toHilbertBasis] using h w

/-- The `r ≤ n` bins from `j` are different, also over the seam and for `r = n`. -/
private theorem arcPos_injective {n r : ℕ} [NeZero n] (hr : r ≤ n) (j : ℤ) :
    Function.Injective fun i : Fin r ↦ (j : ZMod n) + (i.val : ZMod n) := by
  intro i k h
  have h' := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hr),
    ZMod.val_natCast_of_lt (k.isLt.trans_le hr)] at h'
  exact Fin.ext h'

private theorem mem_range_arcPos {n r : ℕ} [NeZero n] (j : ℤ) (i : ZMod n) :
    i ∈ Set.range (fun i : Fin r ↦ (j : ZMod n) + (i.val : ZMod n)) ↔
      i ∈ (cyclicArc n r (j : ZMod n) : Set (ZMod n)) := by
  rw [Finset.mem_coe, mem_cyclicArc]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k.isLt, hk⟩, fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩⟩

/-- An operator on the spin words that acts only on the `r` bins from `j` is the spin arc operator
of a matrix on the words of length `r` of no larger norm. `module: neutral-ring-spin-action.support`
-/
theorem exists_eq_spinArc {n d r : ℕ} [NeZero n] (hr : r < n) (j : ℤ)
    (O : SpinWords n d →L[ℂ] SpinWords n d)
    (hO : IsBinSupportedOn (spinWordBasis n d) (cyclicArc n r (j : ZMod n) : Set (ZMod n)) O) :
    ∃ A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d),
      O = spinArc j A ∧ ‖A‖ ≤ ‖O‖ := by
  classical
  rcases isEmpty_or_nonempty (Fin d) with hd | ⟨⟨c⟩⟩
  · exact ⟨0, spin_ext fun w ↦ isEmptyElim (w 0), by simp⟩
  let pos (i : Fin r) : ZMod n := (j : ZMod n) + (i.val : ZMod n)
  have hpos : Function.Injective pos := arcPos_injective hr.le j
  let e (v : Fin r → Fin d) : ZMod n → Fin d := Function.extend pos v fun _ ↦ c
  have he (v : Fin r → Fin d) : e v ∘ pos = v := Function.extend_comp hpos v _
  let B := EuclideanSpace.basisFun (Fin r → Fin d) ℂ
  let V₀ : EuclideanSpace ℂ (Fin r → Fin d) →ₗ[ℂ] SpinWords n d :=
    B.toBasis.constr ℂ fun v ↦ EuclideanSpace.single (e v) (1 : ℂ)
  have hV₀ (v : Fin r → Fin d) :
      V₀ (EuclideanSpace.single v 1) = EuclideanSpace.single (e v) 1 := by
    have h := B.toBasis.constr_basis ℂ
      (fun v ↦ (EuclideanSpace.single (e v) (1 : ℂ) : SpinWords n d)) v
    rwa [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
  have hVo : Orthonormal ℂ (V₀ ∘ B.toBasis) := by
    have h := (EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).orthonormal.comp e
      (Function.LeftInverse.injective (g := (· ∘ pos)) he)
    convert h using 1
    funext v
    simpa [B] using hV₀ v
  let V := V₀.isometryOfOrthonormal (v := B.toBasis) (by simp) hVo
  have hV (v : Fin r → Fin d) : V.toContinuousLinearMap (EuclideanSpace.single v 1) =
      EuclideanSpace.single (e v) 1 := hV₀ v
  refine ⟨adjoint V.toContinuousLinearMap ∘L O ∘L V.toContinuousLinearMap, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hO
    refine wordBasis_matrix_ext (b := spinWordBasis n d) (spinWordBasis n d) fun w' w ↦ ?_
    rw [hf]
    have hf' (w' w : ZMod n → Fin d) := hf w' w
    simp only [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply] at hf' ⊢
    refine Eq.trans ?_ (inner_spinArc_single j _ w' w).symm
    have hoff : (∀ i ∉ (cyclicArc n r (j : ZMod n) : Set (ZMod n)), w' i = w i) ↔
        ∀ i ∉ Set.range pos, w i = w' i :=
      forall_congr' fun i ↦ by rw [← mem_range_arcPos, eq_comm]
    have hon (x : ZMod n → Fin d) : (fun i : (cyclicArc n r (j : ZMod n) : Set (ZMod n)) ↦
        e (x ∘ pos) i) = fun i ↦ x i.val := by
      funext ⟨i, hi⟩
      obtain ⟨k, rfl⟩ := (mem_range_arcPos j i).2 hi
      exact congrFun (he (x ∘ pos)) k
    by_cases h : ∀ i ∉ Set.range pos, w i = w' i
    · rw [ite_eq_left (hoff.2 h), ite_eq_left h]
      change _ = ⟪_, adjoint V.toContinuousLinearMap (O (V.toContinuousLinearMap _))⟫_ℂ
      rw [adjoint_inner_right, hV, hV]
      refine Eq.trans ?_ (hf' _ _).symm
      rw [ite_eq_left, hon, hon]
      intro i hi
      have hi' : ¬ ∃ k, pos k = i := fun hk ↦ hi ((mem_range_arcPos j i).1 hk)
      have hc (v : Fin r → Fin d) : e v i = c := Function.extend_apply' _ _ _ hi'
      rw [hc, hc]
    · rw [ite_eq_right (mt hoff.1 h), ite_eq_right h]
  · have hn := V.norm_toContinuousLinearMap_le
    have hn' : ‖adjoint V.toContinuousLinearMap‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
    calc _ ≤ ‖adjoint V.toContinuousLinearMap‖ * (‖O‖ * ‖V.toContinuousLinearMap‖) :=
          (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖O‖ * 1) := by gcongr
      _ = ‖O‖ := by ring

end CftAnyons

namespace CategoryTheory

open MonoidalCategory ExactPairing ContinuousLinearMap

/-! ### Group words as words of blocks -/

section Words

variable {n R d : ℕ}

private theorem idleLetter_inj {V : Type*} {p q : Prop} [Decidable p] [Decidable q] {x y : Option V}
    (h : (idleLetter p x : Letter n R V) = idleLetter q y) : (p ↔ q) ∧ x = y := by
  have h₁ := congrArg (fun l ↦ l.1) h
  have h₂ := congrArg (fun l ↦ List.ofFn l.2.1) h
  have hl (p : Prop) [Decidable p] (x : Option V) :
      List.ofFn (idleLetter p x : Letter n R V).2.1 = [x] := by
    by_cases hp : p
    · rw [idleLetter_pos hp]
      rfl
    · rw [idleLetter_neg hp]
      rfl
  refine ⟨?_, by simpa [hl] using h₂⟩
  by_cases hp : p <;> by_cases hq : q <;> simp [idleLetter, hp, hq] at h₁ ⊢

/-- The idle letters of a group. -/
private def groupWord (n : ℕ) (p : Fin d × Option (Fin R)) (i : Fin R) : Letter n R (Fin d) :=
  idleLetter (p.2 = some i) (if i.val = 0 then some p.1 else none)

private theorem groupWord_injective (hR : 0 < R) :
    Function.Injective (groupWord n : Fin d × Option (Fin R) → _) := by
  intro p q h
  have h' (i : Fin R) := idleLetter_inj (congrFun h i)
  exact Prod.ext (by simpa using (h' ⟨0, hR⟩).2) (Option.ext fun i ↦ by simpa using (h' i).1)

/-- The word of blocks of a word of groups. -/
private def flat (n : ℕ) {k : ℕ} (p : Fin k → Fin d × Option (Fin R)) (i : Fin (k * R)) :
    Letter n R (Fin d) :=
  groupWord n (p i.divNat) i.modNat

private theorem flat_apply {k : ℕ} (p : Fin k → Fin d × Option (Fin R)) (g : Fin k) (s : Fin R) :
    flat n p (finProdFinEquiv (g, s)) = groupWord n (p g) s := by
  have h := finProdFinEquiv.symm_apply_apply (g, s)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  rw [flat, h.1, h.2]

private theorem flat_injective (hR : 0 < R) {k : ℕ} :
    Function.Injective (flat n : (Fin k → Fin d × Option (Fin R)) → _) := by
  intro p q h
  refine funext fun g ↦ groupWord_injective (n := n) hR (funext fun s ↦ ?_)
  rw [← flat_apply, ← flat_apply, h]

/-- The matrix of a spin gate on the words of groups. -/
private noncomputable def groupMatrix {r : ℕ}
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :
    Matrix (Fin r → Fin d × Option (Fin R)) (Fin r → Fin d × Option (Fin R)) ℂ :=
  open Classical in fun p q ↦
    if (fun i ↦ (p i).2) = (fun i ↦ (q i).2) then
      ⟪(EuclideanSpace.single (fun i ↦ (q i).1) 1 : EuclideanSpace ℂ (Fin r → Fin d)),
        A (EuclideanSpace.single (fun i ↦ (p i).1) 1)⟫_ℂ else 0

/-- A sum over the second word in a row of `groupMatrix` keeps the marks. -/
private theorem sum_groupMatrix {r : ℕ}
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d))
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (F : (Fin r → Fin d × Option (Fin R)) → M)
    (v : Fin r → Fin d) (m : Fin r → Option (Fin R)) :
    ∑ q, groupMatrix A (fun i ↦ (v i, m i)) q • F q =
      ∑ v' : Fin r → Fin d,
        ⟪(EuclideanSpace.single v' 1 : EuclideanSpace ℂ (Fin r → Fin d)),
          A (EuclideanSpace.single v 1)⟫_ℂ • F (fun i ↦ (v' i, m i)) := by
  classical
  refine (Fintype.sum_of_injective (fun (v' : Fin r → Fin d) i ↦ (v' i, m i)) (fun x y h ↦
    funext fun i ↦ (Prod.ext_iff.1 (congrFun h i)).1) _ _ (fun q hq ↦ ?_) fun v' ↦ ?_).symm
  · rw [groupMatrix, ite_eq_right, zero_smul]
    intro h
    exact hq ⟨fun i ↦ (q i).1, funext fun i ↦ Prod.ext rfl (congrFun h i)⟩
  · simp [groupMatrix]

/-- The matrix of a spin gate on the words of blocks: zero off the words of groups. -/
private noncomputable def blockMatrix (n : ℕ) {r : ℕ}
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :
    Matrix (Fin (r * R) → Letter n R (Fin d)) (Fin (r * R) → Letter n R (Fin d)) ℂ :=
  open Classical in fun u u' ↦
    ∑ p, ∑ q, if u = flat n p ∧ u' = flat n q then groupMatrix A p q else 0

private theorem sum_blockMatrix (hR : 0 < R) {r : ℕ}
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d))
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (F : (Fin (r * R) → Letter n R (Fin d)) → M)
    (p : Fin r → Fin d × Option (Fin R)) :
    ∑ u', blockMatrix n A (flat n p) u' • F u' = ∑ q, groupMatrix A p q • F (flat n q) := by
  classical
  have h (u' : Fin (r * R) → Letter n R (Fin d)) : blockMatrix n A (flat n p) u' =
      ∑ q, if u' = flat n q then groupMatrix A p q else 0 := by
    rw [blockMatrix, Finset.sum_eq_single p]
    · simp
    · intro p' _ hp
      simp [(flat_injective (n := n) hR).ne hp.symm]
    · simp
  simp only [h, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem blockMatrix_eq_zero {r : ℕ}
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d))
    {u : Fin (r * R) → Letter n R (Fin d)}
    (hu : u ∉ Set.range (flat n : (Fin r → Fin d × Option (Fin R)) → _))
    (u' : Fin (r * R) → Letter n R (Fin d)) : blockMatrix n A u u' = 0 := by
  rw [blockMatrix]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun h ↦ ?_
  exact hu ⟨p, h.1.symm⟩

/-- The matrix on the words of blocks has no larger norm than `A`. -/
private theorem norm_blockMatrix_le (hR : 0 < R) {r : ℕ}
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d))
    [DecidableEq (Letter n R (Fin d))] :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (blockMatrix (R := R) n A))‖ ≤ ‖A‖ := by
  classical
  refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  let e := Equiv.arrowProdEquivProdArrow (Fin r) (fun _ ↦ Fin d) (fun _ ↦ Option (Fin R))
  let x (m : Fin r → Option (Fin R)) : EuclideanSpace ℂ (Fin r → Fin d) :=
    WithLp.toLp 2 fun v ↦ star (y (flat n fun i ↦ (v i, m i)))
  have hrow (v : Fin r → Fin d) (m : Fin r → Option (Fin R)) :
      Matrix.toEuclideanLin (blockMatrix (R := R) n A) y (flat n fun i ↦ (v i, m i)) =
        ⟪adjoint A (x m), EuclideanSpace.single v 1⟫_ℂ := by
    rw [adjoint_inner_left]
    refine (sum_blockMatrix hR A (fun u ↦ y u) _).trans ((sum_groupMatrix A _ v m).trans ?_)
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun v' _ ↦ ?_
    simp [x, EuclideanSpace.inner_single_left]
  calc ‖Matrix.toEuclideanLin (blockMatrix (R := R) n A) y‖ ^ 2
      = ∑ m, ‖adjoint A (x m)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [← Fintype.sum_of_injective (flat n) (flat_injective hR)
          (fun p ↦ ‖Matrix.toEuclideanLin (blockMatrix (R := R) n A) y (flat n p)‖ ^ 2) _ ?_
          fun _ ↦ rfl]
        · rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          refine (congrArg (‖·‖ ^ 2) (hrow v m)).trans ?_
          simp [EuclideanSpace.inner_single_right]
        · intro u hu
          have h0 : Matrix.toEuclideanLin (blockMatrix (R := R) n A) y u = 0 :=
            Finset.sum_eq_zero fun u' _ ↦ by simp [blockMatrix_eq_zero A hu]
          simp [h0]
    _ ≤ ∑ m, ‖A‖ ^ 2 * ‖x m‖ ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [← mul_pow, ← LinearIsometryEquiv.norm_map adjoint A]
        exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm _ _) 2
    _ ≤ (‖A‖ * ‖y‖) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [EuclideanSpace.norm_sq_eq y]
        have h : ∑ m, ‖x m‖ ^ 2 = ∑ p, ‖y (flat n p)‖ ^ 2 := by
          rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [x, norm_star]
          rfl
        rw [h, ← Finset.sum_image (f := fun u ↦ ‖y u‖ ^ 2) (flat_injective hR).injOn]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity

end Words

/-! ### The gate -/

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem unitWord_comp {X : C} {ι κ : Type*} (v : ι → (𝟙_ C ⟶ X)) (φ : κ → ι) (M : ℕ)
    (w : Fin M → κ) : unitWord (fun k ↦ v (φ k)) M w = unitWord v M (φ ∘ w) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [unitWord_succ, unitWord_succ, ih]
    rfl

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem unitWord_groupCopies {B : C} {n R d : ℕ} (b : Letter n R (Fin d) → (𝟙_ C ⟶ B))
    (k : ℕ) (p : Fin k → Fin d × Option (Fin R)) :
    unitWord (groupCopies b) k p ≫ (blockPowerIso B R k).hom = unitWord b (k * R) (flat n p) :=
  (congrArg (· ≫ (blockPowerIso B R k).hom) (unitWord_comp (unitWord b R) (groupWord n) k p)).trans
    (unitWord_unitWord_comp_blockPowerIso b R k _)

/-- The spin gate in the words of blocks. This uses that the regrouping is unitary. -/
private theorem spinGate_eq {B : C} {n R d r : ℕ} (hR : 0 < R)
    (b : Letter n R (Fin d) → (𝟙_ C ⟶ B))
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :
    spinGate b A = ∑ u, ∑ u', blockMatrix n A u u' •
      ((unitWord b (r * R) u)† ≫ unitWord b (r * R) u') := by
  classical
  have h₁ : spinGate b A = (blockPowerIso B R r).inv ≫ (∑ p, ∑ q, groupMatrix A p q •
      ((unitWord (groupCopies b) r p)† ≫ unitWord (groupCopies b) r q)) ≫
        (blockPowerIso B R r).hom := rfl
  have hg : (blockPowerIso B R r).inv = (blockPowerIso B R r).hom† :=
    Eq.symm (blockPowerIso_isUnitary B R r)
  rw [h₁, hg, ← Fintype.sum_of_injective (flat n) (flat_injective hR)
    (fun p ↦ ∑ u', blockMatrix n A (flat n p) u' •
      ((unitWord b (r * R) (flat n p))† ≫ unitWord b (r * R) u')) _ ?_ fun _ ↦ rfl]
  · simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sum_blockMatrix hR A fun u' ↦ (unitWord b (r * R) (flat n p))† ≫ unitWord b (r * R) u']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← unitWord_groupCopies, ← unitWord_groupCopies, DaggerCategory.dagger_comp]
    simp only [Category.assoc]
  · intro u hu
    simp [blockMatrix_eq_zero A hu]

private theorem dagger_spinGate {B : C} {n R d r : ℕ} (b : Letter n R (Fin d) → (𝟙_ C ⟶ B))
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :
    (spinGate b A)† = spinGate b (adjoint A) := by
  classical
  have h₁ (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :
      spinGate b A = (blockPowerIso B R r).inv ≫ (∑ p, ∑ q, groupMatrix A p q •
        ((unitWord (groupCopies b) r p)† ≫ unitWord (groupCopies b) r q)) ≫
          (blockPowerIso B R r).hom := rfl
  have hg : (blockPowerIso B R r).inv = (blockPowerIso B R r).hom† :=
    Eq.symm (blockPowerIso_isUnitary B R r)
  have ht : (groupMatrix A : Matrix (Fin r → Fin d × Option (Fin R)) _ ℂ).conjTranspose =
      groupMatrix (adjoint A) := by
    ext p q
    rw [Matrix.conjTranspose_apply, groupMatrix, groupMatrix, adjoint_inner_right]
    by_cases h : (fun i ↦ (p i).2) = fun i ↦ (q i).2
    · rw [ite_eq_left h, ite_eq_left h.symm]
      exact inner_conj_symm _ _
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
  rw [h₁, h₁, hg, DaggerCategory.dagger_comp, DaggerCategory.dagger_comp,
    DaggerCategory.dagger_dagger, dagger_wordLift, ht, Category.assoc]

/-- The adjoint of a spin gate is the spin gate of the adjoint, and its arc operators at a puncture
with unitary half-braiding have norm at most `‖A‖`. The number of blocks of the ring need not be a
multiple of `R`. `module: neutral-ring-spin-action.gate` -/
theorem spinGate_spec {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {B : C} {n R d r : ℕ}
    (hR : 0 < R) {b : Letter n R (Fin d) → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b)
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :
    (spinGate b A)† = spinGate b (adjoint A) ∧
      ∀ (z : Center C) (_ : z.2.IsUnitary) (a' B' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
        [ExactPairing B B'] [IsStandard B B'] {l N : ℕ} (h : r * R + l = N) (j : ℤ),
        ‖(z.ringOp a' (z.arcOp B B' h j (spinGate b A)) :
          z.RingSpace a' B N →L[ℂ] z.RingSpace a' B N)‖ ≤ ‖A‖ := by
  classical
  refine ⟨dagger_spinGate b A, fun z hz a' B' _ _ _ _ l N h j ↦ ?_⟩
  rw [spinGate_eq hR]
  exact (Center.norm_ringOp_arcOp_wordLift_le z hz a' B B' hb h _ j).trans
    (norm_blockMatrix_le hR A)

namespace Center

/-! ### Rotations of the groups -/

section Rotation

variable {n R d : ℕ}

/-- The word of blocks of a word `x'` of groups that has the letters `q` on the window from `j` and
agrees with `x` off it, read from the block `j * R`. -/
private theorem flat_eq_append (hR : 0 < R) {r l : ℕ} (hr : r ≤ n) (h : r * R + l = n * R) (j : ℤ)
    (x x' : Fin n → Fin d × Option (Fin R)) (q : Fin r → Fin d × Option (Fin R))
    (hq : ∀ i, x' ((finRotate n ^ j) (Fin.castLE hr i)) = q i)
    (hx : ∀ g, (∀ i, (finRotate n ^ j) (Fin.castLE hr i) ≠ g) → x' g = x g) :
    flat n x' = Fin.append (flat n q) (fun i ↦ flat n x
      ((finRotate (n * R) ^ (j * R)) (Fin.cast h (Fin.natAdd (r * R) i)))) ∘ Fin.cast h.symm ∘
        ⇑(finRotate (n * R) ^ (-(j * R))) := by
  funext i
  obtain ⟨t, rfl⟩ := (finRotate (n * R) ^ (j * R)).surjective i
  rw [Function.comp_apply, Function.comp_apply, zpow_neg, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]
  obtain ⟨t, rfl⟩ := (finCongr h).surjective t
  change _ = Fin.append _ _ t
  induction t using Fin.addCases with
  | left t =>
    rw [Fin.append_left]
    obtain ⟨⟨g, s⟩, rfl⟩ := finProdFinEquiv.surjective t
    have ht : finCongr h (Fin.castAdd l (finProdFinEquiv (g, s))) =
        finProdFinEquiv (Fin.castLE hr g, s) := Fin.ext rfl
    rw [ht, finRotate_zpow_finProdFinEquiv hR, flat_apply, flat_apply, hq]
  | right t =>
    rw [Fin.append_right]
    change flat n x' ((finRotate (n * R) ^ (j * R)) (Fin.cast h (Fin.natAdd (r * R) t))) = _
    obtain ⟨⟨g, s⟩, hg⟩ := finProdFinEquiv.surjective (Fin.cast h (Fin.natAdd (r * R) t))
    rw [← hg, finRotate_zpow_finProdFinEquiv hR, flat_apply, flat_apply, hx]
    intro i hi
    have hi' := (finRotate n ^ j).injective hi
    have h₁ := congrArg Fin.val hg
    simp only [finProdFinEquiv_apply_val, Fin.val_cast, Fin.val_natAdd, ← hi',
      Fin.val_castLE] at h₁
    have h₂ : R * (i + 1) ≤ R * r := Nat.mul_le_mul_left R i.isLt
    have := s.isLt
    rw [Nat.mul_comm R r] at h₂
    linarith

end Rotation

/-! ### The lift -/

/-- The state of a word of spins and marks. -/
private def groupKet (B : C) {n R d : ℕ} [NeZero n] (b : Letter n R (Fin d) → (𝟙_ C ⟶ B))
    (m : Fin n → Option (Fin R)) (w : ZMod n → Fin d) :
    RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) :=
  unitWord b (n * R) (flat n fun l ↦ (w (ZMod.finEquiv n l), m l))

private theorem idleComparison_groupKet (B : C) [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)]
    {n R d : ℕ} [NeZero n] (hR : 0 < R) {b : Letter n R (Fin d) → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b)
    (w : ZMod n → Fin d) :
    idleComparison B hR b (EuclideanSpace.single w 1) = ((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) •
      ∑ g : Fin n, ∑ i : Fin R, groupKet B b (fun l ↦ if l = g then some i else none) w :=
  ((idleComparison_groups B hR hb).2 w).trans (congrArg _ (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ unitWord_groupCopies b n _))

open Classical in
/-- The spin gate acts on the spin letters of a word of groups and leaves the marks alone. -/
private theorem arcOp_groupKet (B B' : C) [ExactPairing B B'] [IsStandard B B']
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] {n R d r l : ℕ} [NeZero n] (hR : 0 < R) (hr : r ≤ n)
    (h : r * R + l = n * R) {b : Letter n R (Fin d) → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (j : ℤ)
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d))
    (m : Fin n → Option (Fin R)) (w : ZMod n → Fin d) :
    let pos (i : Fin r) : ZMod n := (j : ZMod n) + (i.val : ZMod n)
    ringOp (𝟙_ C) (arcOp (𝟙_ (Center C)) B B' h (j * R) (spinGate b A)) (groupKet B b m w) =
      ∑ w' : ZMod n → Fin d, (if ∀ i ∉ Set.range pos, w i = w' i then
        ⟪(EuclideanSpace.single (w' ∘ pos) 1 : EuclideanSpace ℂ (Fin r → Fin d)),
          A (EuclideanSpace.single (w ∘ pos) 1)⟫_ℂ else 0) • groupKet B b m w' := by
  intro pos
  have hpos : Function.Injective pos := arcPos_injective hr j
  let win (i : Fin r) : Fin n := (finRotate n ^ j) (Fin.castLE hr i)
  have hwin (i : Fin r) : ZMod.finEquiv n (win i) = pos i := finEquiv_finRotate_zpow j _
  let x (w : ZMod n → Fin d) (l : Fin n) : Fin d × Option (Fin R) := (w (ZMod.finEquiv n l), m l)
  let rest (i : Fin l) := flat n (x w)
    ((finRotate (n * R) ^ (j * R)) (Fin.cast h (Fin.natAdd (r * R) i)))
  let word (u : Fin (r * R) → Letter n R (Fin d)) : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) :=
    unitWord b (n * R) (Fin.append u rest ∘ Fin.cast h.symm ∘ ⇑(finRotate (n * R) ^ (-(j * R))))
  -- the words with other spins on the window
  have hword (w' : ZMod n → Fin d) (hw' : ∀ i ∉ Set.range pos, w' i = w i) :
      groupKet B b m w' = word (flat n fun i ↦ (w' (pos i), m (win i))) := by
    refine congrArg (unitWord b (n * R)) (flat_eq_append hR hr h j (x w) (x w') _ (fun i ↦ ?_)
      fun g hg ↦ ?_)
    · exact Prod.ext (congrArg w' (hwin i)) rfl
    · refine Prod.ext (hw' _ ?_) rfl
      rintro ⟨i, hi⟩
      exact hg i ((ZMod.finEquiv n).injective ((hwin i).trans hi))
  have hT (u : Fin (r * R) → Letter n R (Fin d)) : unitWord b (r * R) u ≫ spinGate b A =
      ∑ u', blockMatrix n A u u' • unitWord b (r * R) u' := by
    have hu := hb.unitWord (r * R)
    rw [spinGate_eq hR, Preadditive.comp_sum, Finset.sum_eq_single u]
    · rw [Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Linear.comp_smul, ← Category.assoc, hu.1, Category.id_comp]
    · intro u₁ _ h₁
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun u' _ ↦ ?_
      rw [Linear.comp_smul, ← Category.assoc, hu.2 _ _ h₁.symm, Limits.zero_comp, smul_zero]
    · simp
  have harc (u : Fin (r * R) → Letter n R (Fin d)) :
      ringOp (𝟙_ C) (arcOp (𝟙_ (Center C)) B B' h (j * R) (spinGate b A)) (word u) =
        ∑ u', blockMatrix n A u u' • word u' := by
    have h₁ := arcOp_comp_unitWord (𝟙_ (Center C)) (isUnitary C).prop_unit B B' b h (spinGate b A)
      (blockMatrix n A) hT (j * R) (𝟙 (𝟙_ C)) u rest
    refine (congrArg (arcOp (𝟙_ (Center C)) B B' h (j * R) (spinGate b A))
      (Category.id_comp _).symm).trans (h₁.trans ?_)
    exact Finset.sum_congr rfl fun u' _ ↦ congrArg _ (Category.id_comp _)
  rw [hword w fun _ _ ↦ rfl, harc]
  refine ((sum_blockMatrix hR A word _).trans
    (sum_groupMatrix A (fun q ↦ word (flat n q)) (w ∘ pos) (m ∘ win))).trans ?_
  refine Fintype.sum_of_injective (fun v ↦ Function.extend pos v w)
    (Function.LeftInverse.injective (g := (· ∘ pos)) fun v ↦ Function.extend_comp hpos v w) _ _
    (fun w' hw' ↦ ?_) fun v ↦ ?_
  · rw [ite_eq_right, zero_smul]
    intro ho
    refine hw' ⟨w' ∘ pos, funext fun i ↦ ?_⟩
    by_cases hi : ∃ k, pos k = i
    · obtain ⟨k, rfl⟩ := hi
      exact hpos.extend_apply _ _ k
    · exact (Function.extend_apply' _ _ _ hi).trans (ho i hi)
  · have ho : ∀ i ∉ Set.range pos, Function.extend pos v w i = w i :=
      fun i hi ↦ Function.extend_apply' _ _ _ hi
    have hv : Function.extend pos v w ∘ pos = v := Function.extend_comp hpos v w
    rw [ite_eq_left fun i hi ↦ (ho i hi).symm, hword _ ho, hv]
    refine congrArg _ (congrArg word (congrArg (flat n) (funext fun i ↦ ?_)))
    exact Prod.ext (congrFun hv i).symm rfl

/-- On the neutral ring the comparison map intertwines a spin operator on `r` bins from `j` with the
spin gate on the `r` groups from the block `j * R`, also over the seam.
`module: neutral-ring-spin-action.lift` -/
theorem spinGate_comp_idleComparison {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (B B' : C)
    [ExactPairing B B'] [IsStandard B B']
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)]
    {n R d r l : ℕ} [NeZero n] (hR : 0 < R) (hr : r < n) (h : r * R + l = n * R)
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (j : ℤ)
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :
    ringOp (𝟙_ C) (arcOp (𝟙_ (Center C)) B B' h (j * R) (spinGate b A)) ∘L idleComparison B hR b =
      idleComparison B hR b ∘L spinArc j A := by
  classical
  refine spin_ext fun w ↦ ?_
  change ringOp (𝟙_ C) (arcOp (𝟙_ (Center C)) B B' h (j * R) (spinGate b A))
    (idleComparison B hR b (EuclideanSpace.single w 1)) =
      idleComparison B hR b (spinArc j A (EuclideanSpace.single w 1))
  rw [spinArc_single, idleComparison_groupKet B hR hb, map_smul_of_tower]
  simp only [map_sum, map_smul, idleComparison_groupKet B hR hb, arcOp_groupKet B B' hR hr.le h hb]
  simp only [smul_comm _ ((Real.sqrt (n * R : ℕ))⁻¹ : ℝ), ← Finset.smul_sum]
  refine congrArg _ ?_
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm_cycle]

-- In finite-dimensional Hilbert spaces: the swap of the bins `2` and `0` of a ring of three bins,
-- an arc over the seam, with groups of two blocks.
example : ∃ (B B' : GradedHilb Unit) (_ : ExactPairing B B') (_ : IsStandard B B')
    (_ : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)))
    (b : Letter 3 2 (Fin 2) → (𝟙_ (GradedHilb Unit) ⟶ B))
    (A : EuclideanSpace ℂ (Fin 2 → Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 → Fin 2)),
    let D := idleComparison B (by decide : 0 < 2) b
    let T := ringOp (𝟙_ _) (arcOp (𝟙_ (Center (GradedHilb Unit))) B B'
      (by decide : 2 * 2 + 2 = 3 * 2) (2 * (2 : ℕ)) (spinGate b A))
    IsUnitCopies b ∧ (spinArc 2 A : SpinWords 3 2 →L[ℂ] _) ≠ 1 ∧ ‖T‖ ≤ ‖A‖ ∧
      T ∘L D = D ∘L spinArc 2 A := by
  classical
  obtain ⟨B, B', hB, hB', b, hb⟩ := GradedHilb.exists_isUnitCopies (Letter 3 2 (Fin 2))
  let e : (Fin 2 → Fin 2) ≃ (Fin 2 → Fin 2) := (Equiv.swap 0 1).arrowCongr (Equiv.refl _)
  let A : EuclideanSpace ℂ (Fin 2 → Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 → Fin 2) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toContinuousLinearEquiv.toContinuousLinearMap
  have hA (w : Fin 2 → Fin 2) :
      A (EuclideanSpace.single w 1) = EuclideanSpace.single (e w) 1 :=
    LinearIsometryEquiv.piLpCongrLeft_single e w (1 : ℂ)
  let : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)) := exactPairingUnit
  have : IsStandard (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)) :=
    isStandard_tensorUnit
  refine ⟨B, B', hB, hB', _, b, A, hb, fun h ↦ ?_,
    (spinGate_spec (by decide) hb A).2 _ (isUnitary _).prop_unit _ _ _ _,
    spinGate_comp_idleComparison B B' (by decide) (by decide) _ hb 2 A⟩
  -- the diagonal matrix element at a word with different letters at the bins `2` and `0`
  let w : ZMod 3 → Fin 2 := Pi.single 0 1
  have h₁ := (inner_spinArc_single 2 A w w).trans (ite_eq_left fun _ _ ↦ rfl)
  rw [h, one_apply_eq_self, hA] at h₁
  have h₂ : (fun i : Fin 2 ↦ w (2 + (i.val : ZMod 3))) ≠
      e (fun i : Fin 2 ↦ w (2 + (i.val : ZMod 3))) := by decide
  exact h₂ (by simpa [EuclideanSpace.inner_single_left, Function.comp_def] using h₁)

end Center

end CategoryTheory
