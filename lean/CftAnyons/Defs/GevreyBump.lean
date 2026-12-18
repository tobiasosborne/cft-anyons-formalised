/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The Gevrey bump -/

@[expose] public section

namespace CftAnyons

/-- The Gevrey bump of exponent `s₀`: `exp (-x ^ (-(1 / (s₀ - 1))))` for
`x > 0` and `0` for `x ≤ 0`, with the real power. It is total, defined for
all real `s₀` and `x`. `db: gevrey-bump` -/
noncomputable def gevreyBump (s₀ x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-x ^ (-(1 / (s₀ - 1)))) else 0

/-- The Gevrey bump at a positive point. -/
@[simp]
theorem gevreyBump_of_pos {s₀ x : ℝ} (hx : 0 < x) :
    gevreyBump s₀ x = Real.exp (-x ^ (-(1 / (s₀ - 1)))) := by
  simp [gevreyBump, hx]

/-- The Gevrey bump at a nonpositive point. -/
@[simp]
theorem gevreyBump_of_nonpos {s₀ x : ℝ} (hx : x ≤ 0) :
    gevreyBump s₀ x = 0 := by
  simp [gevreyBump, not_lt.2 hx]

/-- The Gevrey bump at zero. -/
@[simp]
theorem gevreyBump_zero (s₀ : ℝ) : gevreyBump s₀ 0 = 0 :=
  gevreyBump_of_nonpos le_rfl

/-- The Gevrey bump is nonnegative. -/
theorem gevreyBump_nonneg (s₀ x : ℝ) : 0 ≤ gevreyBump s₀ x := by
  by_cases hx : 0 < x
  · rw [gevreyBump_of_pos hx]; exact Real.exp_nonneg _
  · rw [gevreyBump_of_nonpos (le_of_not_gt hx)]

end CftAnyons
