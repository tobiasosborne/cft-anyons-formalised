/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.HalfE8Ring

/-!
# The fusion subsets of the half-`E₈` fusion ring

Module `half-e8-fusion-subsets`.

## Main results

* `CftAnyons.HalfE8.isFusionSubset_iff`: the fusion subsets are `{1}`, `{1, t}` and everything.
* `CftAnyons.HalfE8.eq_one_of_inter`: no fusion subset other than `{1}` meets `{1, t}` in `{1}`.
-/

public section

namespace CftAnyons.HalfE8

/-- The fusion subsets of the half-`E₈` fusion ring are `{1}`, `{1, t}` and the set of all labels.
`module: half-e8-fusion-subsets.subsets` -/
theorem isFusionSubset_iff {S : Finset Label} :
    fusionRing.IsFusionSubset S ↔ S = {.one} ∨ S = {.one, .t} ∨ S = Finset.univ := by
  simp only [FusionRing.isFusionSubset_iff, fusionRing, FusionTable.N_toFusionRing,
    FusionTable.unit_toFusionRing, FusionTable.dual_toFusionRing]
  revert S
  decide

/-- A fusion subset of the half-`E₈` fusion ring that meets `{1, t}` only in the unit is `{1}`.
`module: half-e8-fusion-subsets.no_complement` -/
theorem eq_one_of_inter {S : Finset Label} (hS : fusionRing.IsFusionSubset S)
    (h : S ∩ {.one, .t} = {.one}) : S = {.one} := by
  rcases isFusionSubset_iff.1 hS with rfl | rfl | rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end CftAnyons.HalfE8
