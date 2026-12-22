/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Nets.MovingVacuumDataExists

/-! # Data of a moving vacuum with any even number of at least 18 equidistant cuts

The reference cuts are the points `i / m`, all with the radius `1 / (8 m)`, and the schedule of
radii has the parameter `q = m`. Finer reference cuts serve longer arcs in the exterior
comparison. -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A net with the standing hypotheses has data of a moving vacuum for every even number `m ≥ 18` of
equidistant reference cuts, with the radius `1 / (8 m)` and the parameter `q = m`.
`module: moving-vacuum-data-fine.exists` -/
theorem CircleNet.exists_movingVacuumData_of_even
    [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    (hadd : A.IsStronglyAdditive) (hHD : A.IsHaagDual)
    (hrigid : A.HasLocalRigidity) (hsplit : A.HasSpatialSplit)
    (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) (hU : LocalImplementers A circleDiffeoGroup U)
    (hUc : IsProjectivelyContinuous U)
    (R : ℝ → unitary (H →L[ℂ] H)) (hR : A.IsRotationCovariant R) {m : ℕ} (hm : Even m)
    (h18 : 18 ≤ m) :
    ∃ D : MovingVacuumData A R, D.m = m ∧ D.q = m ∧ (∀ i, D.ξ i = (i.val : ℝ) / m) ∧
      ∀ i, D.r i = 1 / (8 * m) := by
  have h₀ : (0 : ℝ) < 1 / m := one_div_pos.2 (by exact_mod_cast (show 0 < m by omega))
  have h₁ : (1 : ℝ) / m ≤ 1 / 18 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h18)
  have h₂ : (1 : ℝ) / (8 * m) = 1 / 8 * (1 / m) := one_div_mul_one_div _ _ |>.symm
  exact A.exists_movingVacuumData_equidistant hadd hHD hrigid hsplit U hU hUc R hR hm h18
    (by linarith) (by linarith) (by linarith)

end CftAnyons
