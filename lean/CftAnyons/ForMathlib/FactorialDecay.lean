/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith

/-! # Exponential decay from factorial bounds -/

@[expose] public section

/-- If all natural powers of `m` times `y` admit bounds proportional to `(n!) ^ s`,
choosing `n = ⌊m ^ (1 / s) / exp 1⌋₊` gives a stretched exponential bound on `y`. -/
theorem Real.le_exp_of_factorial_bounds {s m y B : ℝ} (hs : 0 < s) (hm : 0 ≤ m)
    (hB : 0 ≤ B) (h : ∀ n : ℕ, m ^ n * y ≤ B * (n.factorial : ℝ) ^ s) :
    y ≤ Real.exp s * B * Real.exp (-(s * (m ^ (1 / s) / Real.exp 1))) := by
  let q := m ^ (1 / s) / Real.exp 1
  let n := ⌊q⌋₊
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hn : (n : ℝ) ≤ q := Nat.floor_le hq
  have hqn : q < (n : ℝ) + 1 := Nat.lt_floor_add_one q
  have hy : y ≤ B * Real.exp (-s * n) := by
    by_cases hn₀ : n = 0
    · simpa [hn₀] using h 0
    have hm₀ : 0 < m := by
      by_contra! hle
      have heq : m = 0 := le_antisymm hle hm
      have hq₀ : q = 0 := by
        dsimp [q]
        rw [heq, Real.zero_rpow (one_div_ne_zero hs.ne'), zero_div]
      exact hn₀ (Nat.cast_eq_zero.mp (le_antisymm (hq₀ ▸ hn) (Nat.cast_nonneg n)))
    have hqs : q ^ s = m * Real.exp (-s) := by
      dsimp [q]
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hm,
        one_div_mul_cancel hs.ne', Real.rpow_one, Real.exp_one_rpow, Real.exp_neg, div_eq_mul_inv]
    have hfac : (n.factorial : ℝ) ^ s ≤ (m * Real.exp (-s)) ^ n := calc
      _ ≤ ((n : ℝ) ^ n) ^ s := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast n.factorial_le_pow) hs.le
      _ = ((n : ℝ) ^ s) ^ n := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm,
          Real.rpow_mul_natCast (by positivity)]
      _ ≤ (m * Real.exp (-s)) ^ n := by
        rw [← hqs]
        exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) hn hs.le) _
    apply le_of_mul_le_mul_left ?_ (pow_pos hm₀ n)
    calc
      m ^ n * y ≤ B * (n.factorial : ℝ) ^ s := h n
      _ ≤ B * (m * Real.exp (-s)) ^ n := mul_le_mul_of_nonneg_left hfac hB
      _ = m ^ n * (B * Real.exp (-s * n)) := by
        rw [mul_pow, Real.exp_mul, Real.rpow_natCast]
        ring
  calc
    y ≤ B * Real.exp (-s * n) := hy
    _ ≤ B * Real.exp (s - s * q) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB
      nlinarith [mul_le_mul_of_nonneg_left hqn.le hs.le]
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
