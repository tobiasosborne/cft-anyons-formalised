/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocalRigidity
public import CftAnyons.Defs.MovingVacuum
public import CftAnyons.Results.Nets.MovingVacuumDataExists.Equidistant

/-! # Data of a moving vacuum exist

A net on the circle with the standing hypotheses has the data from which the moving vacuum is built.
The reference cuts are the 18 points `i / 18` with the radius `1 / 128`, and the schedule of radii
has the parameter `q = 18`. The construction for any even number of at least 18 equidistant cuts is
in the part `Equidistant`. -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A net with the standing hypotheses has data of a moving vacuum, with 18 reference cuts and the
parameter `q = 18`. `module: moving-vacuum-data-exists.exists` -/
theorem CircleNet.exists_movingVacuumData
    [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    (hadd : A.IsStronglyAdditive) (hHD : A.IsHaagDual)
    (hrigid : A.HasLocalRigidity) (hsplit : A.HasSpatialSplit)
    (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) (hU : LocalImplementers A circleDiffeoGroup U)
    (hUc : IsProjectivelyContinuous U)
    (R : ℝ → unitary (H →L[ℂ] H)) (hR : A.IsRotationCovariant R) :
    ∃ D : MovingVacuumData A R, D.m = 18 ∧ D.q = 18 := by
  obtain ⟨D, hm, hq, -, -⟩ := A.exists_movingVacuumData_equidistant hadd hHD hrigid hsplit U hU hUc
    R hR (m := 18) (by decide) le_rfl (r := 1 / 128) (by norm_num) (by norm_num) le_rfl
  exact ⟨D, hm, hq⟩

end CftAnyons
