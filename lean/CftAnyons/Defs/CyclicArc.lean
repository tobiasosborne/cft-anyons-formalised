/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Data.ZMod.Basic

/-! # Arcs of cells on a ring -/

@[expose] public section

namespace CftAnyons

/-- The arc `{j, j + 1, …, j + k - 1}` of `k` cells on a ring of `M` cells.
`db: cyclic-arc` -/
def cyclicArc (M k : ℕ) [NeZero M] (j : ZMod M) : Finset (ZMod M) :=
  (Finset.range k).image fun r : ℕ ↦ j + (r : ZMod M)

/-- A cell lies on the arc from `j` when it is one of `j, …, j + k - 1`.
`db: cyclic-arc` -/
@[simp] theorem mem_cyclicArc {M k : ℕ} [NeZero M] {i j : ZMod M} :
    i ∈ cyclicArc M k j ↔ ∃ r < k, j + (r : ZMod M) = i := by
  simp [cyclicArc]

end CftAnyons
