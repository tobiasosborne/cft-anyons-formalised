/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleCuts
public import CftAnyons.Defs.CutLaw
public import CftAnyons.Defs.CutMoves
public import CftAnyons.Defs.PastedRepresentation
public import CftAnyons.Defs.TwoCopyTransition
public import CftAnyons.Defs.VacuumIntertwiner

/-! # The moving vacuum

For a net on the circle with rotations, a vacuum isometry at fixed reference cuts is carried to
every configuration of the cuts. Stage `0` moves the reference cuts to the given ones, in the frame
in which cut `0` does not move. Each later stage halves the radii of the old cuts, puts the vacuum
in the fresh slots and inserts the new cuts. The result is defined and an isometry for every
configuration. That it intertwines the vacuum with a pasted representation is not claimed here. -/

@[expose] public section

open Set Function

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

/-! ### Rotations as a function on the circle -/

namespace CircleNet.IsRotationCovariant

/-- The rotations as a function on the circle `ℝ / ℤ`. `db: circle-rotation` -/
noncomputable def onCircle (hR : A.IsRotationCovariant R) : UnitAddCircle → unitary (H →L[ℂ] H) :=
  Periodic.lift (f := R) (c := 1) fun x ↦ by rw [hR.map_add, hR.map_one, mul_one]

/-- The value at the class of a real number. `db: circle-rotation` -/
@[simp] theorem onCircle_coe (hR : A.IsRotationCovariant R) (x : ℝ) :
    hR.onCircle (x : UnitAddCircle) = R x := rfl

/-- The rotation by a sum is the product of the rotations. `db: circle-rotation` -/
theorem onCircle_add (hR : A.IsRotationCovariant R) (x y : UnitAddCircle) :
    hR.onCircle (x + y) = hR.onCircle x * hR.onCircle y := by
  induction x using QuotientAddGroup.induction_on with | H x =>
  induction y using QuotientAddGroup.induction_on with | H y =>
  exact hR.map_add x y

/-- The rotations are strongly continuous on the circle. `db: circle-rotation` -/
theorem continuous_onCircle (hR : A.IsRotationCovariant R) (η : H) :
    Continuous fun x ↦ (hR.onCircle x : H →L[ℂ] H) η :=
  isQuotientMap_quotient_mk'.continuous_iff.2 (hR.continuous η)

end CircleNet.IsRotationCovariant

/-! ### The data -/

/-- What the moving vacuum is built from: reference cuts with transitions and a vacuum isometry,
covariant transitions of the radius `cutRadius q k` for every stage `k`, and a covariant absorbing
family. `db: moving-vacuum-data` -/
structure MovingVacuumData (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) where
  /-- `R` is a rotation group of the net. -/
  rotation : A.IsRotationCovariant R
  /-- The number of reference cuts. -/
  m : ℕ
  /-- There is a reference cut. -/
  [neZero : NeZero m]
  /-- The number of reference cuts is even. -/
  even : Even m
  /-- The reference cuts. -/
  ξ : Fin m → ℝ
  /-- The reference radii. -/
  r : Fin m → ℝ
  /-- The first reference cut is at zero. -/
  ξ_zero : ξ 0 = 0
  /-- The reference cuts and radii are circle cuts. -/
  isCircleCuts : IsCircleCuts ξ r
  /-- The parameter of the schedule of radii and jitters. -/
  q : ℕ
  /-- The parameter of the schedule is positive. -/
  q_pos : 0 < q
  /-- The reference cells have at least the length `1 / q`. -/
  le_gap : ∀ i, 1 / q ≤ nextCut ξ i - ξ i
  /-- The reference cells are shorter than `1 / 16`. -/
  gap_lt : ∀ i, nextCut ξ i - ξ i < 1 / 16
  /-- With `gap_lt`: the neighbouring middles lie in the shoulders, also after the first moves. -/
  r_le : ∀ i, r i ≤ 1 / 32
  /-- The first moves stay inside the reference middles. -/
  jitter_add_radius_le : ∀ i, cutJitter q 0 + cutRadius q 0 ≤ r i
  /-- The reference transitions. -/
  V : Fin m → H ≃ₗᵢ[ℂ] H ⊗̂ H
  /-- `V i` is a two-copy transition at the reference cut `i`. -/
  isTransition_V : ∀ i, A.IsTwoCopyTransition (ξ i) (r i) (isCircleCuts.pos i)
    (isCircleCuts.small i) (V i)
  /-- The vacuum isometry at the reference cuts. -/
  J : H →ₗᵢ[ℂ] HilbertTensorPow H m
  /-- `J` intertwines the vacuum with a pasted representation at the reference cuts. -/
  isVacuumIntertwiner_J : ∃ π, A.IsPasted ξ r V π ∧
    A.IsVacuumIntertwiner π J.toContinuousLinearMap
  /-- The transitions of stage `k`, at every point of the circle. -/
  W : ℕ → UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)
  /-- `W k x` is a two-copy transition at `x` of the radius of stage `k`. -/
  isTransition_W : ∀ k (x : ℝ) (h₀ : 0 < cutRadius q k) (h₁ : cutRadius q k < 1 / 8),
    A.IsTwoCopyTransition x (cutRadius q k) h₀ h₁ (W k x)
  /-- The transitions of every stage are covariant under the rotations. -/
  covariant_W : ∀ k x (u : ℝ) η, W k (x + u) ((R u : H →L[ℂ] H) η) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (W k x η)
  /-- The absorbing unitaries, at every point of the circle. -/
  S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)
  /-- `S x` puts the algebra of the arc of radius `1 / 8` at `x` in the first copy. -/
  absorb : ∀ x : ℝ, ∀ a ∈ A.algebras (.ofTurnIoo (x - 1 / 8) (x + 1 / 8) (by linarith)
    (by linarith)), (S x).conjStarAlgEquiv a = HilbertTensor.map a 1
  /-- The absorbing unitaries are covariant under the rotations. -/
  covariant_S : ∀ x (u : ℝ) η, S (x + u) ((R u : H →L[ℂ] H) η) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x η)

attribute [instance] MovingVacuumData.neZero

/-! ### The isometries -/

namespace MovingVacuumData

variable (D : MovingVacuumData A R)

/-- The isometry `J_k(x)` from the vacuum space at the configuration `x` of stage `k`. It is defined
and an isometry for every configuration. `db: moving-vacuum` -/
noncomputable def movingVacuum : ∀ k, (Fin (cutCount D.m k) → UnitAddCircle) →
    (H →ₗᵢ[ℂ] HilbertTensorPow H (cutCount D.m k))
  | 0, x =>
    (Unitary.linearIsometryEquiv
      ⟨HilbertTensorPow.map D.m (D.rotation.onCircle (x (0 : Fin D.m)) : H →L[ℂ] H),
        map_mem_unitary (D.rotation.onCircle (x (0 : Fin D.m))).2⟩).toLinearIsometry.comp
      ((Unitary.linearIsometryEquiv
        (moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m)))).toLinearIsometry.comp
        (D.J.comp (Unitary.linearIsometryEquiv
          (D.rotation.onCircle (-x (0 : Fin D.m)))).toLinearIsometry))
  | k + 1, z =>
    (Unitary.linearIsometryEquiv (insertGates (fun i ↦ D.S (z (oddLabel i)))
      fun i ↦ D.W (k + 1) (z (oddLabel i)))).toLinearIsometry.comp
      ((fillSlots evenLabel A.vacuum A.vacuum_norm).comp
        ((Unitary.linearIsometryEquiv (moveGates (fun i ↦ D.W k (z (evenLabel i)))
          fun i ↦ D.W (k + 1) (z (evenLabel i)))).toLinearIsometry.comp
          (movingVacuum k (z ∘ evenLabel))))

/-- Stage `0`: rotate back by cut `0`, apply the reference isometry, move all cuts, and rotate every
copy forward. `db: moving-vacuum` -/
theorem movingVacuum_zero_apply (x : Fin (cutCount D.m 0) → UnitAddCircle) (η : H) :
    D.movingVacuum 0 x η =
      HilbertTensorPow.map D.m (D.rotation.onCircle (x (0 : Fin D.m)) : H →L[ℂ] H)
        ((moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m))).val
          (D.J ((D.rotation.onCircle (-x (0 : Fin D.m)) : H →L[ℂ] H) η))) := rfl

/-- Stage `k + 1`: move the old cuts to the new radius, fill the fresh slots with the vacuum, and
apply the gates of the new cuts. `db: moving-vacuum` -/
theorem movingVacuum_succ_apply (k : ℕ) (z : Fin (cutCount D.m (k + 1)) → UnitAddCircle) (η : H) :
    D.movingVacuum (k + 1) z η =
      (insertGates (fun i ↦ D.S (z (oddLabel i))) fun i ↦ D.W (k + 1) (z (oddLabel i))).val
        (fillSlots evenLabel A.vacuum A.vacuum_norm
          ((moveGates (fun i ↦ D.W k (z (evenLabel i))) fun i ↦ D.W (k + 1) (z (evenLabel i))).val
            (D.movingVacuum k (z ∘ evenLabel) η))) := rfl

end MovingVacuumData

/-! ### The trivial net -/

section trivial

private theorem eq_algebraMap (a : ℂ →L[ℂ] ℂ) : a = algebraMap ℂ (ℂ →L[ℂ] ℂ) (a 1) := by
  ext
  simp [Algebra.algebraMap_eq_smul_one]

private theorem conjStarAlgEquiv_eq_map (W : ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ) (a : ℂ →L[ℂ] ℂ) :
    W.conjStarAlgEquiv a = HilbertTensor.map a 1 := by
  rw [eq_algebraMap a, AlgHomClass.commutes]
  refine HilbertTensor.ext_tmul fun x y ↦ ?_
  have : HilbertTensor.tmul (a 1 * x) y = a 1 • HilbertTensor.tmul x y := by
    rw [← smul_eq_mul, map_smul, smul_apply]
  simp [Algebra.algebraMap_eq_smul_one, this]

/-- The gaps of 18 equidistant cuts. `db: next-cut` -/
theorem nextCut_eighteen (i : Fin 18) :
    nextCut (fun i : Fin 18 ↦ (i.val : ℝ) / 18) i - (i.val : ℝ) / 18 = 1 / 18 := by
  fin_cases i <;> norm_num [nextCut, Fin.val_add]

private theorem isCircleCuts_eighteen :
    IsCircleCuts (fun i : Fin 18 ↦ (i.val : ℝ) / 18) (fun _ ↦ 1 / 144) :=
  ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun i ↦ by linarith [nextCut_eighteen i]⟩

/-- Example: the trivial net has data of a moving vacuum, with 18 equidistant reference cuts and
`q = 18`. -/
noncomputable example : MovingVacuumData trivialCircleNet (fun _ ↦ 1) where
  rotation := trivialCircleNet_isRotationCovariant
  m := 18
  even := by decide
  ξ i := (i.val : ℝ) / 18
  r _ := 1 / 144
  ξ_zero := by simp
  isCircleCuts := isCircleCuts_eighteen
  q := 18
  q_pos := by norm_num
  le_gap i := by rw [nextCut_eighteen i]; norm_num
  gap_lt i := by rw [nextCut_eighteen i]; norm_num
  r_le _ := by norm_num
  jitter_add_radius_le _ := by norm_num [cutJitter, cutRadius]
  V _ := HilbertTensor.lid.symm
  isTransition_V _ := trivialCircleNet_isTwoCopyTransition _ _ _ _ _
  J := LinearIsometry.toSpanSingleton ℂ _ (v := ptmul fun _ ↦ (1 : ℂ)) (by simp)
  isVacuumIntertwiner_J := by
    refine ⟨fun _ ↦ place 0, ⟨((CircleNet.isLocallyNormalRep_id trivialCircleNet
      univ).starAlgHom_comp (place 0) (isNormalOn_place 0)).isLocallyNormalFamily,
      fun i _ _ a _ ↦ ?_, fun i h _ _ a _ ↦ ?_⟩, fun _ a _ ↦ ?_⟩
    · rw [eq_algebraMap a, AlgHomClass.commutes, AlgHomClass.commutes]
    · rw [eq_algebraMap a, AlgHomClass.commutes, AlgHomClass.commutes, AlgHomClass.commutes]
    · rw [eq_algebraMap a]
      change place 0 (algebraMap ℂ (ℂ →L[ℂ] ℂ) (a 1)) ∘L _ = _
      rw [AlgHomClass.commutes]
      ext
      simp [Algebra.algebraMap_eq_smul_one]
  W _ _ := HilbertTensor.lid.symm
  isTransition_W _ _ _ _ := trivialCircleNet_isTwoCopyTransition _ _ _ _ _
  covariant_W _ _ _ _ := by simp
  S _ := HilbertTensor.lid.symm
  absorb _ a _ := conjStarAlgEquiv_eq_map _ a
  covariant_S _ _ _ := by simp

end trivial

end CftAnyons
