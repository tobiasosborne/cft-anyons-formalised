/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The inverse square root as a real power -/

@[expose] public section

namespace Real

/-- The square of `x ^ (-1/2)` is `x⁻¹` for `x ≥ 0`. -/
theorem rpow_neg_half_mul_self {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow]
  · rw [← Real.rpow_add hx]
    norm_num [Real.rpow_neg_one]

end Real
