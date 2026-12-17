/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Basic.Real.Basic

/-! # Symmetric transitions -/

@[expose] public section

namespace CftAnyons

/-- A symmetric transition vanishes on `(-∞, -1]`, is `1` on `[1, ∞)`, and satisfies
`G (-x) = 1 - G x`. Neither continuity nor monotonicity nor `0 ≤ G ≤ 1` is assumed.
`db: symmetric-transition` -/
structure IsSymmetricTransition (G : ℝ → ℝ) : Prop where
  /-- The transition has not started at or to the left of `-1`. -/
  eq_zero {x : ℝ} (hx : x ≤ -1) : G x = 0
  /-- The transition is complete at and to the right of `1`. -/
  eq_one {x : ℝ} (hx : 1 ≤ x) : G x = 1
  /-- The reflection symmetry about the midpoint. -/
  map_neg (x : ℝ) : G (-x) = 1 - G x

end CftAnyons
