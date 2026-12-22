/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingSector
import CftAnyons.Results.Nets.MovingVacuum

/-! # The moving sector intertwines a representation with pasted representations

One family of gates carries the reference isometry of every representation of the net to all
configurations of the cuts. The result is covariant for the rotations of period one and strongly
continuous. Where the amplitude does not vanish it intertwines the representation with every pasted
representation at the cuts, also after one pass of moves. For the vacuum it is the moving vacuum.

The gates have these properties without any source, which is proved in the parts of the module on the
moving vacuum. -/

@[expose] public section

namespace CftAnyons.MovingSectorData

open scoped HilbertTensor
open HilbertTensorPow

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

/-- The moving sector of the vacuum data is the moving vacuum. `module: moving-sector.vacuum` -/
theorem movingSector_vacuumSector (D : MovingVacuumData A R) (k : ℕ)
    (x : Fin (cutCount D.m k) → UnitAddCircle) :
    D.vacuumSector.movingSector k x = D.movingVacuum k x :=
  LinearIsometry.ext fun η ↦ (D.movingVacuum_eq_cutGates k x η).symm

variable {D : MovingVacuumData A R} {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
  (E : MovingSectorData D π) (k : ℕ)

/-- The moving sector is covariant under all rotations, for every configuration.
`module: moving-sector.covariant` -/
theorem movingSector_covariant (u : ℝ) (η : K) (x : Fin (cutCount D.m k) → UnitAddCircle) :
    E.movingSector k (fun i ↦ x i + u) ((E.rot u : K →L[ℂ] K) η) =
      HilbertTensorPow.map _ (R u : H →L[ℂ] H) (E.movingSector k x η) := by
  have h : E.rot (-(x 0 + u)) * E.rot u = E.rot (-x 0) := by
    rw [← E.rot_add, neg_add, neg_add_cancel_right]
  rw [movingSector_apply, movingSector_apply, D.cutGates_covariant, ← h, Submonoid.coe_mul,
    mul_apply_eq_comp]

/-- The moving sector is strongly continuous in the configuration, for every stage.
`module: moving-sector.continuous` -/
theorem continuous_movingSector (η : K) : Continuous fun x ↦ E.movingSector k x η :=
  D.continuous_cutGates k (E.J.continuous.comp
    ((E.continuous_rot η).comp (continuous_apply 0).neg))

/-- Where the amplitude does not vanish, the moving sector intertwines its representation with every
pasted representation at the cuts. `module: moving-sector.intertwines` -/
theorem isNetIntertwiner (hA : A.IsStronglyAdditive) {x : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) {y : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y i : UnitAddCircle) = x i) (hc : IsCircleCuts y fun _ ↦ cutRadius D.q k)
    {π₁} (h : A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π₁) :
    A.IsNetIntertwiner π π₁ (E.movingSector k x).toContinuousLinearMap :=
  (E.exists_isPasted_and_isNetIntertwiner hA k hx hy hc).2 π₁ h

/-- Where the amplitude does not vanish, the moving sector still intertwines after one pass of moves
to cuts at distance at most the next radius, which becomes the radius of the new cuts.
`module: moving-sector.moved` -/
theorem isNetIntertwiner_moveGates (hA : A.IsStronglyAdditive)
    {x x' : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1))
    {y' : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y' i : UnitAddCircle) = x' i) (hc : IsCircleCuts y' fun _ ↦ cutRadius D.q (k + 1))
    {π₁} (h : A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π₁) :
    A.IsNetIntertwiner π π₁ ((moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val ∘L
      (E.movingSector k x).toContinuousLinearMap) :=
  (E.exists_isPasted_and_isNetIntertwiner_moveGates hA k hx hxx' hy hc).2 π₁ h

end CftAnyons.MovingSectorData
