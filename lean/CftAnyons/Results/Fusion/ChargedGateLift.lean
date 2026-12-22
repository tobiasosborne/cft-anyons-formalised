/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcUnitaryLayers
public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.ChargedGroupCode
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.PunctureProjection
import CftAnyons.Defs.BinRun
import CftAnyons.ForMathlib.LpDiagonal
import CftAnyons.ForMathlib.OperatorExpansion
import CftAnyons.Results.Carrier.OneMarkRotation
import CftAnyons.Results.Fusion.ChargedGateLift.Words
import CftAnyons.Results.Fusion.ChargedGroupCode
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.PunctureProjection
import CftAnyons.Results.Fusion.RingLocality
import CftAnyons.Results.Fusion.RingOfBlocks
import CftAnyons.Results.Fusion.StageAlgebra
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Lifts of spin operators to the rings with one charged mark

Module `charged-gate-lift`. An operator on the spin words of a run of groups acts by one matrix on
the letters of the run. On the orthonormal words of the run, without a mark or with any trial at any
position, the same matrix defines one endomorphism, extended by zero or by the identity to the
complement. The endomorphisms of the run act at all punctures together as natural families in the
arc subalgebra, compatibly with products and adjoints. Seen from the start of the run, the mark is
at another cell and the vector of the puncture is changed by a twist at the seam, which does not
depend on the letters. So one natural family lifts the operator for all punctures, trials, vectors
and phases.

## Main results

* `CategoryTheory.Center.exists_chargedLift`: the lift of an operator on a run of bins.
* `CategoryTheory.Center.exists_chargedGateLift`: the unitary lift of a gate.
* `CategoryTheory.Center.exists_chargedLayerLift`: the lift of all layers of a circuit.
* `CategoryTheory.Center.exists_chargedSiteLift`: the lift to the stage algebra for the site codes.

The words with a mark are treated in `ChargedGateLift.Words`.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons ContinuousLinearMap ZMod
open scoped InnerProductSpace DaggerCategory

namespace CategoryTheory.Center

/-! ### Operators on the multiplicity of orthonormal copies -/

section CopyGate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  {U Ω : Type*} [Fintype U] [DecidableEq U] [Fintype Ω] {A : Ω → C} {X : C}
  (t : ∀ q : U × Ω, A q.2 ⟶ X)

/-- The combination of the copies of `A α` with the coefficients `x`. -/
private noncomputable def copyVec (α : Ω) : EuclideanSpace ℂ U →ₗ[ℂ] (A α ⟶ X) where
  toFun x := ∑ u, x u • t (u, α)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

/-- The endomorphism that acts by `T` on the multiplicity index of the copies and vanishes on their
complement. -/
private noncomputable def copyGate (T : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U) : X ⟶ X :=
  ∑ q : U × Ω, (t q)† ≫ copyVec t q.2 (T (EuclideanSpace.single q.1 1))

omit [DaggerCategory C] [Fintype Ω] in
private theorem copyVec_single (u : U) (α : Ω) :
    copyVec t α (EuclideanSpace.single u 1) = t (u, α) := by
  simp [copyVec, ite_smul]

variable {t}

private theorem copyVec_comp_copyGate (ht : IsObjectCopies t)
    (T : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U) (α : Ω) (x : EuclideanSpace ℂ U) :
    copyVec t α x ≫ copyGate t T = copyVec t α (T x) := by
  classical
  have h (u : U) : t (u, α) ≫ copyGate t T = copyVec t α (T (EuclideanSpace.single u 1)) := by
    rw [copyGate, Preadditive.comp_sum, Finset.sum_eq_single (u, α)]
    · rw [← Category.assoc, ht.1, Category.id_comp]
    · intro q _ hq
      rw [← Category.assoc, ht.2 _ _ hq.symm, Limits.zero_comp]
    · simp
  have hx : x = ∑ u, x u • EuclideanSpace.single u (1 : ℂ) := by
    ext v
    simp [Pi.single_apply]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, ← h]
  simp [copyVec, Preadditive.sum_comp]

private theorem copyGate_comp (ht : IsObjectCopies t)
    (S T : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U) :
    copyGate t S ≫ copyGate t T = copyGate t (T * S) := by
  conv_lhs => rw [copyGate, Preadditive.sum_comp]
  simp only [Category.assoc, copyVec_comp_copyGate ht]
  rfl

variable (t) in
private theorem dagger_copyGate [DaggerPreadditive C] [DaggerLinear ℂ C]
    (T : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U) :
    (copyGate t T)† = copyGate t (star T) := by
  have hT (u v : U) : star T (EuclideanSpace.single u 1) v =
      starRingEnd ℂ (T (EuclideanSpace.single v 1) u) := by
    have h := adjoint_inner_right T (EuclideanSpace.single v 1) (EuclideanSpace.single u 1)
    simpa [star_eq_adjoint, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
      using h
  have h₁ : (copyGate t T)† = ∑ α, ∑ u, ∑ v,
      starRingEnd ℂ (T (EuclideanSpace.single u 1) v) • (t (v, α))† ≫ t (u, α) := by
    simp [copyGate, copyVec, Preadditive.comp_sum, Fintype.sum_prod_type_right]
  have h₂ : copyGate t (star T) = ∑ α, ∑ v, ∑ u,
      starRingEnd ℂ (T (EuclideanSpace.single u 1) v) • (t (v, α))† ≫ t (u, α) := by
    simp [copyGate, copyVec, Preadditive.comp_sum, Fintype.sum_prod_type_right, hT]
  rw [h₁, h₂]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The matrix of the endomorphism on the copies, also after an extension by a scalar on their
complement. -/
private theorem comp_copyGate_add (ht : IsObjectCopies t)
    (T : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U) (κ : ℂ) (u : U) (α : Ω) :
    t (u, α) ≫ (copyGate t T + κ • (𝟙 X - copyGate t 1)) =
      ∑ u', T (EuclideanSpace.single u 1) u' • t (u', α) := by
  have h (T) := copyVec_comp_copyGate ht T α (EuclideanSpace.single u 1)
  simp only [copyVec_single] at h
  rw [Preadditive.comp_add, Linear.comp_smul, Preadditive.comp_sub, Category.comp_id, h, h,
    one_apply_eq_self, copyVec_single, sub_self, smul_zero, add_zero]
  rfl

variable (t) in
private theorem copyGate_add (S T : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U) :
    copyGate t (S + T) = copyGate t S + copyGate t T := by
  simp [copyGate, Finset.sum_add_distrib]

variable (t) in
private theorem copyGate_smul (c : ℂ) (T : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U) :
    copyGate t (c • T) = c • copyGate t T := by
  simp [copyGate, Finset.smul_sum]

/-- The extension of a unitary by the identity on the complement of the copies is unitary. -/
private theorem copyGate_unitary [DaggerPreadditive C] [DaggerLinear ℂ C]
    (ht : IsObjectCopies t)
    {T : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U} (hT : T ∈ unitary _) :
    let B := copyGate t T + (𝟙 X - copyGate t 1)
    B ≫ B† = 𝟙 X ∧ B† ≫ B = 𝟙 X := by
  intro B
  have hB : B† = copyGate t (star T) + (𝟙 X - copyGate t 1) := by
    simp [B, dagger_copyGate, sub_eq_add_neg]
  rw [hB]
  constructor <;>
  simp [B, copyGate_comp ht, Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub,
    Preadditive.sub_comp, Unitary.star_mul_self_of_mem hT, Unitary.mul_star_self_of_mem hT]

end CopyGate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-! ### The endomorphisms of a run as natural families -/

section RunGate

/-- The regrouping of the ring of `m` groups of `s` sites at a puncture. -/
private noncomputable def regroup (p : Puncture C) (Y : C) (s m : ℕ) :
    RingSpace p.obj.obj p.dual (tensorPow Y s) m ≃ₗᵢ[ℂ] RingSpace p.obj.obj p.dual Y (m * s) :=
  (exists_blockPower_linearIsometryEquiv p.obj.obj p.dual Y s m).choose

private theorem regroup_apply (p : Puncture C) (Y : C) (s m : ℕ)
    (f : p.obj.obj.1 ⟶ tensorPow (tensorPow Y s) m) :
    regroup p Y s m f = f ≫ (blockPowerIso Y s m).hom :=
  (exists_blockPower_linearIsometryEquiv p.obj.obj p.dual Y s m).choose_spec f

variable (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m s r k : ℕ} (hk : r + k = m) (j : ℕ)

/-- The operator of an endomorphism of `r` groups on the ring of groups. -/
private noncomputable def groupOp (p : Puncture C)
    (B : tensorPow (tensorPow Y s) r ⟶ tensorPow (tensorPow Y s) r) :
    RingSpace p.obj.obj p.dual (tensorPow Y s) m →L[ℂ]
      RingSpace p.obj.obj p.dual (tensorPow Y s) m :=
  letI := tensorPowExactPairing Y Y' s
  ringOp p.dual (arcOp p.obj.obj (tensorPow Y s) (dualPow Y' s) hk j B)

private theorem adjoint_groupOp (p : Puncture C)
    (B : tensorPow (tensorPow Y s) r ⟶ tensorPow (tensorPow Y s) r) :
    adjoint (groupOp Y Y' hk j p B) = groupOp Y Y' hk j p (B†) := by
  let := tensorPowExactPairing Y Y' s
  have := isStandard_tensorPowExactPairing Y Y' s
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [adjoint_inner_right]
  exact traceForm_arcOp p.obj.obj p.obj.property p.dual _ _ hk j B f g

/-- The natural family `T` acts at every puncture as the endomorphism `B` of a run of groups. -/
private def IsRunGate (B : tensorPow (tensorPow Y s) r ⟶ tensorPow (tensorPow Y s) r)
    (T : naturalFamilyAlgebra C Y (m * s)) : Prop :=
  ∀ p x, punctureProjection p Y (m * s) T (regroup p Y s m x) =
    regroup p Y s m (groupOp Y Y' hk j p B x)

variable {Y Y' hk j} {B B' : tensorPow (tensorPow Y s) r ⟶ tensorPow (tensorPow Y s) r}
  {S T : naturalFamilyAlgebra C Y (m * s)}

omit [IsStandard Y Y'] in
/-- The diagonal blocks determine a natural family. -/
private theorem IsRunGate.unique (hS : IsRunGate Y Y' hk j B S) (hT : IsRunGate Y Y' hk j B T) :
    S = T := by
  refine Subtype.ext (lp.ext_operatorBlock fun p q ↦ ?_)
  by_cases hpq : p = q
  · subst q
    refine ContinuousLinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := (regroup p Y s m).surjective y
    exact (hS p x).trans (hT p x).symm
  · exact (S.2.1.1 p q hpq).trans (T.2.1.1 p q hpq).symm

omit [IsStandard Y Y'] in
private theorem IsRunGate.mul (hS : IsRunGate Y Y' hk j B S) (hT : IsRunGate Y Y' hk j B' T) :
    IsRunGate Y Y' hk j (B' ≫ B) (S * T) := fun p x ↦ by
  rw [map_mul, mul_apply_eq_comp, hT, hS, groupOp, groupOp, groupOp, arcOp_comp, ringOp_comp]
  rfl

private theorem IsRunGate.star (hT : IsRunGate Y Y' hk j B T) :
    IsRunGate Y Y' hk j (B†) (star T) := fun p x ↦ by
  refine ext_inner_left ℂ fun y ↦ ?_
  obtain ⟨y, rfl⟩ := (regroup p Y s m).surjective y
  rw [map_star, star_eq_adjoint, adjoint_inner_right, hT, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map, ← adjoint_groupOp, adjoint_inner_right]

omit [IsStandard Y Y'] in
private theorem isRunGate_one :
    IsRunGate (s := s) Y Y' hk j (𝟙 (tensorPow (tensorPow Y s) r)) 1 := fun p x ↦ by
  rw [map_one, groupOp, arcOp_id, ringOp_id]
  rfl

omit [IsStandard Y Y'] in
private theorem IsRunGate.add (hS : IsRunGate Y Y' hk j B S) (hT : IsRunGate Y Y' hk j B' T) :
    IsRunGate Y Y' hk j (B + B') (S + T) := fun p x ↦ by
  rw [map_add, add_apply, hS, hT, groupOp, groupOp, groupOp, arcOp_add, ringOp_add, add_apply,
    map_add]

omit [IsStandard Y Y'] in
private theorem IsRunGate.smul (c : ℂ) (hT : IsRunGate Y Y' hk j B T) :
    IsRunGate Y Y' hk j (c • B) (c • T) := fun p x ↦ by
  rw [map_smul, smul_apply, hT, groupOp, groupOp, arcOp_smul, ringOp_smul, smul_apply, map_smul]

variable (Y Y' hk) in
/-- Every endomorphism of a run of groups is a natural family in the subalgebra of the run. -/
private theorem exists_isRunGate [NeZero (m * s)] {l : ℕ} (h : s * r + l = m * s) (j : ℕ)
    (B : tensorPow (tensorPow Y s) r ⟶ tensorPow (tensorPow Y s) r) :
    ∃ T ∈ arcSubalgebra Y Y' h ((s * j : ℕ) : ZMod (m * s)), IsRunGate Y Y' hk j B T := by
  have h' : r * s + k * s = m * s := by rw [← add_mul, hk]
  obtain ⟨T, hT, hb⟩ := exists_mem_arcSubalgebra_blockArc Y Y' hk h' j B
  refine ⟨T, ?_, fun p x ↦ ?_⟩
  · have key {a l a' l' : ℕ} (ha : a = a') (e : a + l = m * s) (e' : a' + l' = m * s)
        {i i' : ZMod (m * s)} (hi : i = i') (hT : T ∈ arcSubalgebra Y Y' e i) :
        T ∈ arcSubalgebra Y Y' e' i' := by
      obtain rfl : l = l' := by lia
      subst ha hi
      exact hT
    exact key (mul_comm _ _) h' h (by push_cast; ring) hT
  · refine (congrArg _ (regroup_apply p Y s m x)).trans ((hb p x).trans ?_)
    exact (regroup_apply p Y s m _).symm

end RunGate

/-! ### The words of a run -/

section Run

variable {η : Type*} {b : η → C} {X : C} {d : ℕ} (v : Fin d → (𝟙_ C ⟶ X))
  (c : Fin d → ∀ y, b y ⟶ X)

/-- The words of a run of `r` groups, without a mark or with one mark at one position. -/
private def runCopies (r : ℕ) : ∀ q : (Fin r → Fin d) × Option (Fin r × η),
    markObj (fun x : Fin r × η ↦ b x.2) q.2 ⟶ tensorPow X r
  | (u, none) => unitWord v r u
  | (u, some (x, y)) => markWord (c (u x) y) v r x u

variable {v c}

private theorem isObjectCopies_runCopies (hv : IsUnitCopies v)
    (hc : IsObjectCopies fun q : Fin d × η ↦ c q.1 q.2) (hcv : ∀ x y i, c x y ≫ (v i)† = 0)
    (r : ℕ) : IsObjectCopies (runCopies v c r) := by
  classical
  have hvc (x y i) : v i ≫ (c x y)† = 0 := by
    simpa using congrArg DaggerCategory.dagger (hcv x y i)
  refine ⟨?_, ?_⟩
  · rintro ⟨u, _ | ⟨x, y⟩⟩
    · exact (unitWord_comp_unitWord_dagger hv r u u).trans (ite_eq_left rfl)
    · refine (markWord_comp_dagger _ _ hv (hcv _ y) (hvc _ y) r x x _ _).trans ?_
      exact (ite_eq_left (And.intro rfl fun _ _ ↦ rfl)).trans (hc.1 (_, y))
  · rintro ⟨u, _ | ⟨x, y⟩⟩ ⟨u', _ | ⟨x', y'⟩⟩ h
    · exact (unitWord_comp_unitWord_dagger hv r u u').trans
        (ite_eq_right fun h' ↦ h (by rw [h']))
    · have h₀ := congrArg DaggerCategory.dagger
        (markWord_comp_dagger_unitWord (hcv (u' x') y') x' u' u)
      rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger,
        DaggerCategory.dagger_zero] at h₀
      exact h₀
    · exact markWord_comp_dagger_unitWord (hcv _ y) x _ _
    · refine (markWord_comp_dagger _ _ hv (hcv _ y) (hvc _ y') r x x' _ _).trans ?_
      refine ite_eq_right_iff.2 fun ⟨hx, hu⟩ ↦ hc.2 (_, y) (_, y') fun h₁ ↦ h ?_
      subst hx
      obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h₁
      have huu : u = u' := funext fun i ↦ by
        obtain rfl | hi := eq_or_ne i x
        · exact h₁
        · exact hu i hi
      rw [huu]

end Run

/-! ### The lifts -/

section Lift

variable {ι : Type*} {b : ι → C} {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y']
  {m s d R r k : ℕ} [NeZero m]
  {g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y s}

variable (g) in
/-- The words of the group letters on a run of `r` groups. -/
private abbrev runLetters (r : ℕ) : ∀ q : (Fin r → Fin d) × Option (Fin r × ι × Fin R),
    markObj (fun x : Fin r × ι × Fin R ↦ b x.2.1) q.2 ⟶ tensorPow (tensorPow Y s) r :=
  runCopies (b := fun y : ι × Fin R ↦ b y.1) (fun x ↦ g (x, none)) (fun x y ↦ g (x, some y)) r

omit [ExactPairing Y Y'] [IsStandard Y Y'] in
private theorem isObjectCopies_runLetters (hg : IsObjectCopies g) (r : ℕ) :
    IsObjectCopies (runLetters g r) :=
  isObjectCopies_runCopies
    ⟨fun x ↦ hg.1 (x, none), fun x x' h ↦ hg.2 _ _ fun h' ↦ h (Prod.ext_iff.1 h').1⟩
    ⟨fun q ↦ hg.1 (q.1, some q.2), fun q q' h ↦ hg.2 (q.1, some q.2) (q'.1, some q'.2) fun h' ↦
      h (Prod.ext (Prod.ext_iff.1 h').1 (Option.some.inj (Prod.ext_iff.1 h').2))⟩
    (fun x y i ↦ hg.2 (x, some y) (i, none) (by simp)) r

variable (g) in
/-- The state of the word `w` with the trial `c` at the block `l.2` of the group `l.1`. -/
private def markState (p : Puncture C) (c : ι) (f : p.obj.obj.1 ⟶ b c) (l : Fin m × Fin R)
    (w : ZMod m → Fin d) : RingSpace p.obj.obj p.dual (tensorPow Y s) m :=
  f ≫ markWord (g (w (ZMod.finEquiv m l.1), some (c, l.2))) (fun x ↦ g (x, none)) m l.1
    (w ∘ ZMod.finEquiv m)

omit [ExactPairing Y Y'] [IsStandard Y Y'] in
private theorem chargedCode_eq_sum (p : Puncture C) (c : ι) (f : p.obj.obj.1 ⟶ b c) (q : ℂ)
    (w : ZMod m → Fin d) : chargedCode p.obj.obj p.dual g c f q (spinWordBasis m d w) =
      ∑ l : Fin m × Fin R, ((((Real.sqrt (m * R : ℕ))⁻¹ : ℝ) : ℂ) * q ^ (l.1.val * R + l.2.val)) •
        regroup p Y s m (markState g p c f l w) := by
  refine (chargedCode_apply p.obj.obj p.dual g c f q w).trans ?_
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  exact congrArg (_ • ·) ((regroup_apply p Y s m _).trans (Category.assoc _ _ _)).symm

/-- The endomorphism acts by the matrix on the letters of the run of every state. -/
private theorem groupOp_markState (hk : r + k = m) (j : ZMod m)
    {B : tensorPow (tensorPow Y s) r ⟶ tensorPow (tensorPow Y s) r}
    {F : (Fin r → Fin d) → (Fin r → Fin d) → ℂ}
    (hB : ∀ u α, runLetters g r (u, α) ≫ B = ∑ u', F u' u • runLetters g r (u', α))
    (p : Puncture C) (c : ι) (f : p.obj.obj.1 ⟶ b c) (l : Fin m × Fin R) (u : Fin r → Fin d)
    (e : Fin k → Fin d) :
    groupOp Y Y' hk j.val p B (markState g p c f l (runWord hk j u e)) =
      ∑ u', F u' u • markState g p c f l (runWord hk j u' e) := by
  let := tensorPowExactPairing Y Y' s
  have := isStandard_tensorPowExactPairing Y Y' s
  exact arcOp_comp_markWord_run p.obj.obj p.obj.property p.dual
    (dualPow Y' s) hk j (b := fun y : ι × Fin R ↦ b y.1) (c := fun x y ↦ g (x, some y))
    (fun u ↦ hB u none) (fun u x y ↦ hB u (some (x, y))) (c, l.2) f l.1 u e

/-- A natural family that acts as an endomorphism of the run, whose matrix on the words of the run
is the one of `O` on the letters, lifts `O` for all punctures, trials, vectors and phases. -/
private theorem IsRunGate.comp_chargedCode {hk : r + k = m} {j : ZMod m}
    {B : tensorPow (tensorPow Y s) r ⟶ tensorPow (tensorPow Y s) r}
    {T : naturalFamilyAlgebra C Y (m * s)} (hT : IsRunGate Y Y' hk j.val B T)
    {F : (Fin r → Fin d) → (Fin r → Fin d) → ℂ}
    (hB : ∀ u α, runLetters g r (u, α) ≫ B = ∑ u', F u' u • runLetters g r (u', α))
    {O : SpinWords m d →L[ℂ] SpinWords m d}
    (hO : ∀ u e, O (spinWordBasis m d (runWord hk j u e)) =
      ∑ u', F u' u • spinWordBasis m d (runWord hk j u' e))
    (p : Puncture C) (c : ι) (f : p.obj.obj.1 ⟶ b c) (q : ℂ) :
    punctureProjection p Y (m * s) T ∘L chargedCode p.obj.obj p.dual g c f q =
      chargedCode p.obj.obj p.dual g c f q ∘L O := by
  refine wordBasis_ext (b := spinWordBasis m d) fun y ↦ ?_
  obtain ⟨u, e, rfl⟩ := runWord_surjective hk j y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hO]
  refine apply_eq_of_expansions _ _ (chargedCode_eq_sum p c f q _)
    (q := fun u' l ↦ regroup p Y s m (markState g p c f l (runWord hk j u' e)))
    (fun u' ↦ chargedCode_eq_sum p c f q _) fun l ↦ ?_
  rw [hT, groupOp_markState hk j hB, map_sum]
  simp only [map_smul]

end Lift

/-- The operators on the words of `r` letters act on the words of a run as natural families, all
punctures together, without increasing the norm. -/
private theorem exists_contractive_runGate {U Ω : Type*} [Fintype U] [DecidableEq U] [Fintype Ω]
    {A : Ω → C} (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m s r k l : ℕ} [NeZero (m * s)]
    (hk : r + k = m) (h : s * r + l = m * s) (j : ℕ)
    {t : ∀ q : U × Ω, A q.2 ⟶ tensorPow (tensorPow Y s) r} (ht : IsObjectCopies t)
    (T : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U) :
    ∃ W ∈ arcSubalgebra Y Y' h ((s * j : ℕ) : ZMod (m * s)),
      IsRunGate Y Y' hk j (copyGate t T) W ∧ ‖W‖ ≤ ‖T‖ := by
  choose W hW hWg using exists_isRunGate Y Y' hk h j
  let φ : (EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U) →⋆ₙₐ[ℂ]
      naturalFamilyAlgebra C Y (m * s) :=
    { toFun := fun T ↦ W (copyGate t T)
      map_smul' := fun c T ↦ (hWg _).unique (by
        rw [copyGate_smul]
        exact (hWg _).smul c)
      map_zero' := (hWg _).unique (by
        have h := (hWg (copyGate t 0)).smul 0
        rw [← copyGate_smul, zero_smul, zero_smul] at h
        exact h)
      map_add' := fun S T ↦ (hWg _).unique (by
        rw [copyGate_add]
        exact (hWg _).add (hWg _))
      map_mul' := fun S T ↦ (hWg _).unique (by
        rw [← copyGate_comp ht]
        exact (hWg _).mul (hWg _))
      map_star' := fun T ↦ (hWg _).unique (by
        rw [← dagger_copyGate]
        exact (hWg _).star) }
  exact ⟨φ T, hW _, hWg _, NonUnitalStarAlgHom.norm_apply_le φ T⟩

/-- The lift of an operator on a run of at most `m` bins: one natural family in the arc subalgebra
of the groups of the run, of no larger norm, for all punctures, trials, vectors and phases.
`module: charged-gate-lift.operator` -/
theorem exists_chargedLift {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {ι : Type*} [Finite ι]
    {b : ι → C} {m s d R r l : ℕ} [NeZero m] [NeZero (m * s)]
    {g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y s}
    (hg : IsObjectCopies g) (hr : r ≤ m) (h : s * r + l = m * s) (j : ZMod m)
    (O : SpinWords m d →L[ℂ] SpinWords m d)
    (hO : IsBinSupportedOn (spinWordBasis m d) (cyclicArc m r j : Set (ZMod m)) O) :
    ∃ W ∈ arcSubalgebra Y Y' h ((s * j.val : ℕ) : ZMod (m * s)), ‖W‖ ≤ ‖O‖ ∧
      ∀ (p : Puncture C) (c : ι) (f : p.obj.obj.1 ⟶ b c) (q : ℂ),
        punctureProjection p Y (m * s) W ∘L chargedCode p.obj.obj p.dual g c f q =
          chargedCode p.obj.obj p.dual g c f q ∘L O ∧
        punctureProjection p Y (m * s) (star W) ∘L chargedCode p.obj.obj p.dual g c f q =
          chargedCode p.obj.obj p.dual g c f q ∘L adjoint O := by
  have := Fintype.ofFinite ι
  obtain rfl | hd := d.eq_zero_or_pos
  · exact ⟨0, zero_mem _, by simp, fun p c f q ↦
      ⟨wordBasis_ext (b := spinWordBasis m 0) fun w ↦ (w 0).elim0,
        wordBasis_ext (b := spinWordBasis m 0) fun w ↦ (w 0).elim0⟩⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hk : r + (m - r) = m := Nat.add_sub_of_le hr
  obtain ⟨A, hA, -, hOA⟩ := hO.exists_run_operator hk j
  have ht := isObjectCopies_runLetters hg r
  obtain ⟨W, hW, hWg, hWn⟩ := exists_contractive_runGate Y Y' hk h j.val ht A
  have hB (A) (u α) := comp_copyGate_add ht A 0 u α
  simp only [zero_smul, add_zero] at hB
  refine ⟨W, hW, hWn.trans hA, fun p c f q ↦
    ⟨hWg.comp_chargedCode (hB A) (fun u e ↦ (hOA u e).1) p c f q, ?_⟩⟩
  have hWs := hWg.star
  rw [dagger_copyGate] at hWs
  exact hWs.comp_chargedCode (hB _) (fun u e ↦ (hOA u e).2) p c f q

/-- The unitary lift of one gate, also through the seam and for gates longer than the ring, for all
punctures, trials, vectors and phases. `module: charged-gate-lift.gate` -/
theorem exists_chargedGateLift {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {ι : Type*} [Finite ι]
    {b : ι → C} {m s d R : ℕ} [NeZero m] [NeZero (m * s)]
    {g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y s}
    (hg : IsObjectCopies g) {width : ℕ} (G : BinGate (spinWordBasis m d) width) :
    ∃ W : naturalFamilyAlgebra C Y (m * s), W ∈ unitary (naturalFamilyAlgebra C Y (m * s)) ∧
      (∃ h : s * min G.size m + (m * s - s * min G.size m) = m * s,
        W ∈ arcSubalgebra Y Y' h ((s * G.start.val : ℕ) : ZMod (m * s))) ∧
      ∀ (p : Puncture C) (c : ι) (f : p.obj.obj.1 ⟶ b c) (q : ℂ),
        punctureProjection p Y (m * s) W ∘L chargedCode p.obj.obj p.dual g c f q =
          chargedCode p.obj.obj p.dual g c f q ∘L G.op := by
  have := Fintype.ofFinite ι
  have hr : s * min G.size m + (m * s - s * min G.size m) = m * s :=
    Nat.add_sub_cancel' ((Nat.mul_le_mul_left s (min_le_right _ _)).trans_eq (mul_comm s m))
  obtain rfl | hd := d.eq_zero_or_pos
  · exact ⟨1, one_mem _, ⟨hr, one_mem _⟩, fun p c f q ↦
      wordBasis_ext (b := spinWordBasis m 0) fun w ↦ (w 0).elim0⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hk : min G.size m + (m - min G.size m) = m := Nat.add_sub_of_le (min_le_right _ _)
  obtain ⟨A, -, hA, hOA⟩ := IsBinSupportedOn.exists_run_operator hk G.start
    (O := G.op) (by rw [cyclicArc_min]; exact G.isBinSupportedOn)
  have ht := isObjectCopies_runLetters hg (min G.size m)
  obtain ⟨hB₁, hB₂⟩ := copyGate_unitary ht (hA G.op_mem_unitary)
  obtain ⟨W, hW, hWg⟩ := exists_isRunGate Y Y' hk hr G.start.val
    (copyGate (runLetters g _) A + (𝟙 _ - copyGate (runLetters g _) 1))
  refine ⟨W, Unitary.mem_iff.2 ⟨?_, ?_⟩, ⟨hr, hW⟩, fun p c f q ↦
    hWg.comp_chargedCode (fun u α ↦ ?_) (fun u e ↦ (hOA u e).1) p c f q⟩
  · have h := hWg.star.mul hWg
    rw [hB₁] at h
    exact h.unique isRunGate_one
  · have h := hWg.mul hWg.star
    rw [hB₂] at h
    exact h.unique isRunGate_one
  · simpa only [one_smul] using comp_copyGate_add ht A 1 u α

/-- The lift of all layers of gates by layers of arc unitaries, for all punctures, trials, vectors
and phases. `module: charged-gate-lift.layers` -/
theorem exists_chargedLayerLift {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {ι : Type*} [Finite ι]
    {b : ι → C} {m s d R : ℕ} [NeZero m] [NeZero (m * s)]
    {g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y s}
    (hg : IsObjectCopies g) {depth width : ℕ}
    (Ls : List (List (BinGate (spinWordBasis m d) width))) (hdepth : Ls.length ≤ depth)
    (hdisj : ∀ L ∈ Ls, L.Pairwise fun G G' ↦
      Disjoint (cyclicArc m G.size G.start) (cyclicArc m G'.size G'.start)) :
    ∃ layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C Y (m * s))),
      ArcUnitaryLayers Y Y' m s depth width layers ∧
      ∀ (p : Puncture C) (c : ι) (f : p.obj.obj.1 ⟶ b c) (q : ℂ),
        punctureProjection p Y (m * s)
            (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod ∘L
              chargedCode p.obj.obj p.dual g c f q =
          chargedCode p.obj.obj p.dual g c f q ∘L
            (Ls.map fun L ↦ (L.map BinGate.op).prod).reverse.prod := by
  choose W hWu hWa hW using
    fun G : BinGate (spinWordBasis m d) width ↦ exists_chargedGateLift Y Y' hg G
  exact ⟨_, .of_gates Y' hWu hWa hdepth hdisj, fun p c f q ↦
    prod_layers_comp (punctureProjection p Y (m * s)) (fun G ↦ hW G p c f q) Ls⟩

/-- The lift of an operator on a run of bins to the stage algebra on the ring of sites, for all the
site codes at once. `module: charged-gate-lift.site` -/
theorem exists_chargedSiteLift {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {ι : Type*} [Finite ι]
    {ζ : ι → Puncture C} (spin : ι → ℝ) {n R m d r l : ℕ} [NeZero n] [NeZero (n * (R * m))]
    (hR : 0 < R)
    {e : ∀ x : Option (Fin d) × Option ι, markObj (fun c ↦ (ζ c).obj.obj.1) x.2 ⟶ tensorPow Y m}
    (he : IsObjectCopies e) (hr : r < n) (h : R * m * r + l = n * (R * m)) (j : ℤ)
    (O : SpinWords n d →L[ℂ] SpinWords n d)
    (hO : IsBinSupportedOn (spinWordBasis n d) (cyclicArc n r (j : ZMod n) : Set (ZMod n)) O) :
    ∃ x ∈ stageArc Y Y' h ((((R * m : ℕ) : ℤ) * j : ℤ) : ZMod (n * (R * m))), ‖x‖ ≤ ‖O‖ ∧
      ∀ c, stagePunctureProjection (ζ c) Y _ x ∘L chargedSiteCode ζ spin (R := R) e c =
          chargedSiteCode ζ spin (R := R) e c ∘L O ∧
        stagePunctureProjection (ζ c) Y _ (star x) ∘L chargedSiteCode ζ spin (R := R) e c =
          chargedSiteCode ζ spin (R := R) e c ∘L adjoint O := by
  obtain ⟨W, hW, hWn, hWO⟩ := exists_chargedLift Y Y' (isObjectCopies_chargedCopies hR he) hr.le h
    (j : ZMod n) O hO
  have hj : ((R * m * (j : ZMod n).val : ℕ) : ZMod (n * (R * m))) =
      (((R * m : ℕ) : ℤ) * j : ℤ) := by
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul (R * m),
      ZMod.val_intCast, ← mul_sub, Nat.cast_mul n, mul_comm (n : ℤ)]
    exact mul_dvd_mul_left _ (Int.dvd_self_sub_emod)
  have hx : stageEquiv Y _ ((stageEquiv Y _).symm W) = W := (stageEquiv Y _).apply_symm_apply W
  refine ⟨(stageEquiv Y _).symm W, ?_, ?_, fun c ↦ ⟨?_, ?_⟩⟩
  · rw [mem_stageArc, hx, ← hj]
    exact hW
  · rw [← norm_stageEquiv, hx]
    exact hWn
  · rw [stagePunctureProjection_apply, hx]
    exact (hWO (ζ c) c _ _).1
  · rw [stagePunctureProjection_apply, map_star, hx]
    exact (hWO (ζ c) c _ _).2

end CategoryTheory.Center
