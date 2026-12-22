/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exponential growth against a quadratic exponent -/

@[expose] public section

open Filter
open scoped Topology

/-- If `c n ≥ n ^ 2`, then `a ^ n * exp (-(t * c n))` tends to zero for all positive `a` and `t`. -/
theorem Real.tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {c : ℕ → ℝ} (hc : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ c n) :
    Tendsto (fun n : ℕ ↦ a ^ n * Real.exp (-(t * c n))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun x : ℝ ↦ x * (t * x - Real.log a)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ht))
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hlin.comp tendsto_natCast_atTop_atTop))
  have h : a ^ n = Real.exp (n * Real.log a) := by rw [Real.exp_nat_mul, Real.exp_log ha]
  rw [h, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left (hc n) ht.le
  simp only [Function.comp_apply]
  linarith
