/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Cosines of `π / 5` and `π / 15`, and the golden ratio

## Main results

* `Real.two_mul_cos_pi_div_five`: `2 * cos (π / 5)` is the golden ratio `φ`.
* `Real.sq_one_add_two_mul_cos_pi_div_fifteen`: `D = 1 + 2 * cos (π / 15)` satisfies
  `D ^ 2 = 1 + D + φ * D`.
-/

public section

open scoped goldenRatio

namespace Real

/-- Twice the cosine of `π / 5` is the golden ratio. -/
theorem two_mul_cos_pi_div_five : 2 * cos (π / 5) = φ := by
  rw [cos_pi_div_five, goldenRatio]
  ring

/-- The number `D = 1 + 2 * cos (π / 15)` is a root of `D ^ 2 = 1 + D + φ * D`. -/
theorem sq_one_add_two_mul_cos_pi_div_fifteen :
    (1 + 2 * cos (π / 15)) ^ 2 =
      1 + (1 + 2 * cos (π / 15)) + φ * (1 + 2 * cos (π / 15)) := by
  have h3 : 2 * (4 * cos (π / 15) ^ 3 - 3 * cos (π / 15)) = φ := by
    rw [← cos_three_mul, ← two_mul_cos_pi_div_five]
    ring_nf
  have hc : 0 < cos (π / 15) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hne : 2 * cos (π / 15) + φ - 1 ≠ 0 := by linarith [one_lt_goldenRatio]
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hne)
  linear_combination h3 - (1 + 2 * cos (π / 15)) * goldenRatio_sq

end Real
