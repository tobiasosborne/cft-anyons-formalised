/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingVacuum
public import CftAnyons.Results.Nets.MovingVacuum.Continuity
public import CftAnyons.Results.Nets.MovingVacuum.Gates

/-! # The moving vacuum intertwines the vacuum with the pasted representation at the cuts

Where the amplitude of a configuration does not vanish, its cuts have real lifts in cyclic order
with room for the middles of their stage. There the moving vacuum intertwines the vacuum with every
pasted representation at the cuts, and still does after one pass of moves to nearby cuts with the
next radius. For every configuration the moving vacuum is covariant under the rotations and strongly
continuous.

The proofs do not use the vacuum as the source. The parts of this module prove the statements for
the gates of all stages and for the moving sector of any representation, and the lifts are there
too. The moving vacuum is the moving sector of the vacuum. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

namespace MovingVacuumData

variable (D : MovingVacuumData A R)

/-- The moving vacuum as a moving sector. -/
private theorem vacuumSector_movingSector (k : ℕ) (x : Fin (cutCount D.m k) → UnitAddCircle) :
    D.vacuumSector.movingSector k x = D.movingVacuum k x :=
  LinearIsometry.ext fun η ↦ (D.movingVacuum_eq_cutGates k x η).symm

/-! ### The intertwining property -/

/-- Where the amplitude does not vanish there is a pasted representation at every choice of lifts of
the cuts, and the moving vacuum intertwines the vacuum with every such representation.
`module: moving-vacuum.intertwines` -/
theorem isVacuumIntertwiner (hA : A.IsStronglyAdditive) (k : ℕ)
    {x : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) {y : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y i : UnitAddCircle) = x i) (hc : IsCircleCuts y fun _ ↦ cutRadius D.q k) :
    (∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π) ∧
      ∀ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π →
        A.IsVacuumIntertwiner π (D.movingVacuum k x).toContinuousLinearMap := by
  rw [← D.vacuumSector_movingSector]
  exact D.vacuumSector.exists_isPasted_and_isNetIntertwiner hA k hx hy hc

/-- Where the amplitude does not vanish, the moving vacuum still intertwines after one pass of moves
to cuts at distance at most the next radius, which becomes the radius of the new cuts.
`module: moving-vacuum.moved` -/
theorem isVacuumIntertwiner_moveGates (hA : A.IsStronglyAdditive) (k : ℕ)
    {x x' : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1))
    {y' : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y' i : UnitAddCircle) = x' i) (hc : IsCircleCuts y' fun _ ↦ cutRadius D.q (k + 1)) :
    (∃ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π) ∧
      ∀ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π →
        A.IsVacuumIntertwiner π ((moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val ∘L
          (D.movingVacuum k x).toContinuousLinearMap) := by
  rw [← D.vacuumSector_movingSector]
  exact D.vacuumSector.exists_isPasted_and_isNetIntertwiner_moveGates hA k hx hxx' hy hc

/-! ### Covariance and continuity -/

/-- The moving vacuum is covariant under all rotations, for every configuration.
`module: moving-vacuum.covariant` -/
theorem movingVacuum_covariant (u : ℝ) (η : H) (k : ℕ) (x : Fin (cutCount D.m k) → UnitAddCircle) :
    D.movingVacuum k (fun i ↦ x i + u) ((R u : H →L[ℂ] H) η) =
      HilbertTensorPow.map _ (R u : H →L[ℂ] H) (D.movingVacuum k x η) := by
  have h : D.rotation.onCircle (-(x 0 + u)) * R u = D.rotation.onCircle (-x 0) := by
    rw [← D.rotation.onCircle_coe u, ← D.rotation.onCircle_add, neg_add, neg_add_cancel_right]
  rw [movingVacuum_eq_cutGates, movingVacuum_eq_cutGates, cutGates_covariant, ← h,
    Submonoid.coe_mul, mul_apply_eq_comp]

/-- The moving vacuum is strongly continuous in the configuration, for every stage.
`module: moving-vacuum.continuous` -/
theorem continuous_movingVacuum (k : ℕ) (η : H) : Continuous fun x ↦ D.movingVacuum k x η := by
  simp only [movingVacuum_eq_cutGates]
  exact D.continuous_cutGates k (D.J.continuous.comp
    ((D.rotation.continuous_onCircle η).comp (continuous_apply 0).neg))

end MovingVacuumData

end CftAnyons
