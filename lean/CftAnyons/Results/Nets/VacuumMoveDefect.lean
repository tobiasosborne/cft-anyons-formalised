/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingVacuum
public import CftAnyons.Results.Nets.VacuumMoveDefect.Sector
import CftAnyons.Results.Nets.MovingVacuum

/-! # Moving the cuts of the vacuum by a small amount costs little in norm

For an irreducible net the norm of an intertwiner from the vacuum is the norm of its value on the
vacuum vector. The moving vacuum depends continuously on the cuts only vector by vector, but the
error of a small move of the cuts intertwines the vacuum with one pasted representation. So its
norm is that of one vector, which is continuous on a compact space of configurations.

The part of this module proves both statements for any representation with scalar commutant. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For an irreducible net an intertwiner from the vacuum is a multiple of an isometry, so its norm
is that of its value on the vacuum. `module: vacuum-move-defect.norm` -/
theorem CircleNet.IsVacuumIntertwiner.norm_eq {A : CircleNet H} (hA : A.IsIrreducible)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hstar : ∀ I, ∀ a ∈ A.algebras I, star (π I a) = π I (star a))
    {S : H →L[ℂ] K} (hS : A.IsVacuumIntertwiner π S) : ‖S‖ = ‖S A.vacuum‖ := by
  have : Nontrivial H := ⟨A.vacuum, 0, norm_ne_zero_iff.1 (by simp [A.vacuum_norm])⟩
  exact S.homothety_norm (CircleNet.IsNetIntertwiner.norm_apply_eq hA.exists_eq_smul_one
    (fun _ _ _ ↦ rfl) hstar (CircleNet.isNetIntertwiner_id_iff.2 hS) A.vacuum_norm)

namespace MovingVacuumData

variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-- Moving stage `k` from the cuts `x` to `x'` agrees up to `δ` in norm with stage `k` built at
`x'`, with their amplitudes, if the cuts move by at most some `h` that depends only on `k`, `δ` and
the data. `module: vacuum-move-defect.defect` -/
theorem exists_move_defect_le (hA : A.IsStronglyAdditive) (hirr : A.IsIrreducible) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ h > 0, ∀ x x' : Fin (cutCount D.m k) → UnitAddCircle, (∀ i, ‖x' i - x i‖ ≤ h) → ∀ η,
      ‖(cutLaw D.ξ (cutJitter D.q) k x : ℂ) •
          (moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val
            (D.movingVacuum k x η) -
        (cutLaw D.ξ (cutJitter D.q) k x' : ℂ) •
          (moveGates (fun i ↦ D.W k (x' i)) fun i ↦ D.W (k + 1) (x' i)).val
            (D.movingVacuum k x' η)‖ ≤ δ * ‖η‖ := by
  simp only [movingVacuum_eq_cutGates]
  exact D.vacuumSector.exists_move_defect_le_of_star k hA (fun _ _ _ ↦ rfl)
    hirr.exists_eq_smul_one hδ

end MovingVacuumData

end CftAnyons
