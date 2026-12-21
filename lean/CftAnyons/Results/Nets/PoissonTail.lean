/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Summability of the Poisson tail and finite-code errors -/

@[expose] public section

namespace CftAnyons

/-- The square roots of the Poisson failure bounds form a summable sequence.

`module: poisson-tail.sqrt` -/
theorem summable_sqrt_poisson_tail :
    Summable fun k : ℕ ↦ Real.sqrt (2 * (32 * 2 ^ k) * Real.exp (-(2 * ((k : ℝ) + 1) ^ 2))) := by
  let r := Real.sqrt 2 / Real.exp 1
  have hsqrt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have he : (2 : ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hgeom : Summable (fun k : ℕ ↦ (8 * Real.exp (-1)) * r ^ k) :=
    (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one (Real.exp_pos 1)).2 (hsqrt.trans_le he))).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) fun k ↦ ?_
  let y := 8 * Real.sqrt 2 ^ k * Real.exp (-((k : ℝ) + 1) ^ 2)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy_sq : y * y = 2 * (32 * 2 ^ k) * Real.exp (-(2 * ((k : ℝ) + 1) ^ 2)) := by
    dsimp [y]
    have hp : Real.sqrt 2 ^ k * Real.sqrt 2 ^ k = (2 : ℝ) ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    rw [show -(2 * ((k : ℝ) + 1) ^ 2) = -((k : ℝ) + 1) ^ 2 + -((k : ℝ) + 1) ^ 2 by ring,
      Real.exp_add, ← hp]
    ring
  rw [← hy_sq, Real.sqrt_mul_self hy]
  have hle : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
  calc
    y ≤ 8 * Real.sqrt 2 ^ k * Real.exp (-((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) (by positivity)
    _ = _ := by
      rw [show -((k : ℝ) + 1) = -1 + (k : ℝ) * -1 by ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_neg, ← div_eq_mul_inv, div_pow]
      ring

/-- The errors from the two bin widths and the Poisson tail are summable.

`module: poisson-tail.delta` -/
theorem summable_finite_code_errors :
    Summable fun k : ℕ ↦ 3 * (2 : ℝ)⁻¹ ^ (k + 8) + 2 * (2 : ℝ)⁻¹ ^ (k + 9) +
      2 * Real.sqrt (2 * (32 * 2 ^ k) * Real.exp (-(2 * ((k : ℝ) + 1) ^ 2))) := by
  have hgeom : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hshift (j : ℕ) : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + j) := by
    simpa only [pow_add] using hgeom.mul_right ((2 : ℝ)⁻¹ ^ j)
  exact (((hshift 8).mul_left 3).add ((hshift 9).mul_left 2)).add
    (summable_sqrt_poisson_tail.mul_left 2)

end CftAnyons
