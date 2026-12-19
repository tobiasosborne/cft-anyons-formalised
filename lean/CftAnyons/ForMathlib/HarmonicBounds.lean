/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Logarithmic bounds for sums of reciprocals -/

@[expose] public section

/-- The sum of reciprocals over a natural interval bounds the logarithm of the endpoint ratio. -/
theorem Real.log_natCast_div_le_sum_Ico_inv {l r : ℕ} (hl : 0 < l) (hlr : l ≤ r) :
    Real.log ((r : ℝ) / l) ≤ ∑ j ∈ Finset.Ico l r, (j : ℝ)⁻¹ := by
  induction r, hlr using Nat.le_induction with
  | base =>
    have h : (l : ℝ) ≠ 0 := by positivity
    simp [h]
  | succ r hr ih =>
    rw [Finset.sum_Ico_succ_top hr, Nat.cast_succ]
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hr' : (0 : ℝ) < r := by exact_mod_cast hl.trans_le hr
    have h := Real.log_le_sub_one_of_pos
      (div_pos (show (0 : ℝ) < (r : ℝ) + 1 by positivity) hr')
    have he : ((r : ℝ) + 1) / r - 1 = (r : ℝ)⁻¹ := by
      field_simp [hr'.ne']
      ring
    rw [he] at h
    rw [Real.log_div (by positivity) hl'.ne'] at ⊢
    rw [Real.log_div hr'.ne' hl'.ne'] at ih
    rw [Real.log_div (by positivity) hr'.ne'] at h
    linarith only [ih, h]
