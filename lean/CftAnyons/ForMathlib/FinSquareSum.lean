/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sum of squares of spaced real numbers -/

@[expose] public section

private theorem sum_sq_sub_sum_sq {k : ℕ} (f : Fin k → ℝ) :
    ∑ i, ∑ j, (f j - f i) ^ 2 = 2 * (k * ∑ i, f i ^ 2) - 2 * (∑ i, f i) ^ 2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mul_assoc (2 : ℝ), ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

private theorem sum_fin_val (k : ℕ) :
    ∑ i : Fin k, ((i : ℕ) : ℝ) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

private theorem sum_sq_fin_val (k : ℕ) :
    ∑ i : Fin k, ((i : ℕ) : ℝ) ^ 2 = k * (k - 1) * (2 * k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

/-- Among (k) ordered real numbers with successive gaps at least one, the sum of squares
is at least that of (k) consecutive integers translated to have mean zero. -/
theorem Fin.sum_sq_lower_bound {k : ℕ} (f : Fin k → ℝ)
    (h : ∀ i j : Fin k, i ≤ j → ((j : ℕ) : ℝ) - (i : ℕ) ≤ f j - f i) :
    (k * (k ^ 2 - 1) / 12 : ℝ) ≤ ∑ i, f i ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  let g (i : Fin k) : ℝ := (i : ℕ)
  have hcompare : ∑ i, ∑ j, (g j - g i) ^ 2 ≤ ∑ i, ∑ j, (f j - f i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases le_total i j with hij | hji
    · exact pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast hij)) (h i j hij) _
    · rw [← neg_sub (g i) (g j), ← neg_sub (f i) (f j), neg_sq, neg_sq]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast hji)) (h j i hji) _
  rw [sum_sq_sub_sum_sq, sum_sq_sub_sum_sq] at hcompare
  dsimp only [g] at hcompare
  rw [sum_fin_val, sum_sq_fin_val] at hcompare
  have hm : 0 ≤ (∑ i, f i) ^ 2 := sq_nonneg _
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [hcompare, hm]
