/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ExpLogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # From a Cauchy bound to a Gevrey bound

If a family `g n` of real functions vanishes on `(-∞, 0]` and satisfies
`|g n x| ≤ (n ! / c ^ n) * x ^ (-n) * exp (-(x ^ (-p) / 2))` for `x > 0`,
where `p * (s₀ - 1) = 1`, then
`|g n x| ≤ C₀ ^ n * (n !) ^ s₀` for all `x`, with the explicit constant
`C₀ = (2 * (s₀ - 1)) ^ (s₀ - 1) / c`. This is the maximisation step of
`gevrey-bump-bound`: with `v = x ^ (-p)` and `a = n * (s₀ - 1)` one has
`v ^ a * exp (-(v / 2)) ≤ (2 * a / exp 1) ^ a`, and `(n / exp 1) ^ n ≤ n !`.
-/

@[expose] public section

namespace CftAnyons

/-- The Gevrey bound with explicit constant, from a Cauchy-type bound.
See the module docstring for the statement in words. -/
theorem abs_le_pow_mul_rpow_factorial_of_exp_neg_rpow_le {s₀ p c : ℝ}
    {g : ℕ → ℝ → ℝ} (hd : 0 < s₀ - 1) (hp : p * (s₀ - 1) = 1) (hc : 0 < c)
    (hbound : ∀ n : ℕ, ∀ x : ℝ, 0 < x → |g n x|
      ≤ (n.factorial / c ^ n) * x ^ (-(n : ℝ)) * Real.exp (-(x ^ (-p) / 2)))
    (hzero : ∀ n : ℕ, ∀ x : ℝ, x ≤ 0 → g n x = 0) (n : ℕ) (x : ℝ) :
    |g n x| ≤ ((2 * (s₀ - 1)) ^ (s₀ - 1) / c) ^ n * (n.factorial : ℝ) ^ s₀ := by
  set d := s₀ - 1 with hd_def
  have hC0 : 0 < (2 * d) ^ d / c :=
    div_pos (Real.rpow_pos_of_pos (by linarith) _) hc
  by_cases hx : 0 < x
  swap
  · rw [hzero n x (le_of_not_gt hx), abs_zero]
    exact mul_nonneg (pow_nonneg hC0.le _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb := hbound 0 x hx
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul,
      Nat.cast_zero, neg_zero, Real.rpow_zero, Real.one_rpow, mul_one] at hb ⊢
    refine hb.trans (Real.exp_le_one_iff.2 ?_)
    have hv : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx _
    linarith
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hv : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx _
  have hxpow : x ^ (-(n : ℝ)) = (x ^ (-p)) ^ ((n : ℝ) * d) := by
    rw [← Real.rpow_mul hx.le]
    congr 1
    calc -(n : ℝ) = -((n : ℝ) * (p * d)) := by rw [hp]; simp
      _ = -p * ((n : ℝ) * d) := by ring
  have hmax := Real.rpow_mul_exp_neg_half_le (a := (n : ℝ) * d)
    (v := x ^ (-p)) (mul_nonneg hnR.le hd.le) hv
  have hfactor : (2 * ((n : ℝ) * d) / Real.exp 1) ^ ((n : ℝ) * d)
      ≤ ((2 * d) ^ d) ^ n * (n.factorial : ℝ) ^ d := by
    have e2d : (0 : ℝ) ≤ 2 * d := by linarith
    have en : (0 : ℝ) ≤ (n : ℝ) / Real.exp 1 := by positivity
    have hbase : 2 * ((n : ℝ) * d) / Real.exp 1
        = (2 * d) * ((n : ℝ) / Real.exp 1) := by ring
    have step_eq : ((2 * d) * ((n : ℝ) / Real.exp 1)) ^ ((n : ℝ) * d)
        = ((2 * d) ^ d) ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ d := by
      rw [Real.mul_rpow e2d en]
      congr 1
      · rw [← Real.rpow_natCast ((2 * d) ^ d) n, ← Real.rpow_mul e2d,
          mul_comm (n : ℝ) d]
      · rw [← Real.rpow_natCast ((n : ℝ) / Real.exp 1) n,
          ← Real.rpow_mul en]
    rw [hbase, step_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pow_nonneg en _)
        (Real.pow_div_exp_one_le_factorial n) hd.le)
      (pow_nonneg (Real.rpow_nonneg e2d _) _)
  have hK : (0 : ℝ) ≤ n.factorial / c ^ n :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc.le _)
  have hs0 : s₀ = 1 + d := by rw [hd_def]; ring
  calc |g n x|
      ≤ (n.factorial / c ^ n) * x ^ (-(n : ℝ))
        * Real.exp (-(x ^ (-p) / 2)) := hbound n x hx
    _ = (n.factorial / c ^ n)
        * ((x ^ (-p)) ^ ((n : ℝ) * d) * Real.exp (-(x ^ (-p) / 2))) := by
        rw [hxpow]; ring
    _ ≤ (n.factorial / c ^ n) * (((2 * d) ^ d) ^ n * (n.factorial : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left (hmax.trans hfactor) hK
    _ = ((2 * d) ^ d / c) ^ n * (n.factorial : ℝ) ^ s₀ := by
        rw [hs0, Real.rpow_add (by positivity), Real.rpow_one, div_pow]
        ring

end CftAnyons
