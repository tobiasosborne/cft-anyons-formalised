/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Log-convex interpolation and positive-operator moments -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

private theorem all_pos_of_pos_succ (m : ℕ → ℝ) (h0 : ∀ l, 0 ≤ m l)
    (h : ∀ l, m (l + 1) ^ 2 ≤ m l * m (l + 2)) {j : ℕ} (hj : 0 < m (j + 1)) :
    ∀ l, 0 < m l := by
  have neighbors (n : ℕ) (hn : 0 < m (n + 1)) : 0 < m n ∧ 0 < m (n + 2) := by
    have hp := (pow_pos hn 2).trans_le (h n)
    exact ⟨pos_of_mul_pos_left hp (h0 _), pos_of_mul_pos_right hp (h0 _)⟩
  have backward (n : ℕ) (hn : n ≤ j) : 0 < m (n + 1) := by
    induction j, hn using Nat.le_induction with
    | base => exact hj
    | succ p _ ih => exact ih (neighbors (p + 1) hj).1
  have forward (n : ℕ) (hn : j ≤ n) : 0 < m (n + 1) :=
    Nat.le_induction hj (fun n _ hprev ↦ (neighbors n hprev).2) n hn
  intro l
  rcases l with _ | l
  · exact (neighbors 0 (backward 0 (Nat.zero_le _))).1
  · exact (le_total j l).elim (forward l) (backward l)

/-- Local log-convexity of a nonnegative sequence implies interpolation at all integer orders.
`module: moment-interpolation.sequence` -/
theorem pow_le_mul_pow_of_sq_le_mul (m : ℕ → ℝ) (h0 : ∀ l, 0 ≤ m l)
    (h : ∀ l, m (l + 1) ^ 2 ≤ m l * m (l + 2)) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    m j ^ (k - i) ≤ m i ^ (k - j) * m k ^ (j - i) := by
  rcases hij.eq_or_lt with rfl | hij
  · simp
  rcases hjk.eq_or_lt with rfl | hjk
  · simp
  rcases (h0 j).eq_or_lt with hj | hj
  · rw [← hj, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg (h0 _) _) (pow_nonneg (h0 _) _)
  have hp : ∀ l, 0 < m l := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact all_pos_of_pos_succ m h0 h hj
  let r (n : ℕ) := m (n + 1) / m n
  have hr0 (n : ℕ) : 0 ≤ r n := div_nonneg (h0 _) (h0 _)
  have hr : Monotone r := monotone_nat_of_le_succ fun n ↦
    (div_le_div_iff₀ (hp _) (hp _)).2 (by simpa [pow_two, mul_comm] using h n)
  have step (n : ℕ) : m (n + 1) = m n * r n := by
    rw [mul_comm, div_mul_cancel₀ _ (hp n).ne']
  have upper (n : ℕ) (hin : i ≤ n) (hnj : n ≤ j) : m n ≤ m i * r j ^ (n - i) := by
    induction n, hin using Nat.le_induction with
    | base => simp
    | succ n hin ih =>
      rw [step, show n + 1 - i = n - i + 1 by omega, pow_succ, ← mul_assoc]
      exact mul_le_mul (ih (by omega)) (hr (by omega)) (hr0 _)
        (mul_nonneg (h0 _) (pow_nonneg (hr0 _) _))
  have lower (n : ℕ) (hjn : j ≤ n) : m j * r j ^ (n - j) ≤ m n := by
    induction n, hjn using Nat.le_induction with
    | base => simp
    | succ n hjn ih =>
      rw [step, show n + 1 - j = n - j + 1 by omega, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (hr hjn) (hr0 _) (h0 _)
  have hu : m j / m i ≤ r j ^ (j - i) :=
    (div_le_iff₀ (hp i)).2 (by rw [mul_comm]; exact upper j hij.le le_rfl)
  have hl : r j ^ (k - j) ≤ m k / m j :=
    (le_div_iff₀ (hp j)).2 (by rw [mul_comm]; exact lower k hjk.le)
  have hu := pow_le_pow_left₀ (div_nonneg (h0 j) (h0 i)) hu (k - j)
  have hl := pow_le_pow_left₀ (pow_nonneg (hr0 j) _) hl (j - i)
  rw [← pow_mul, mul_comm (k - j), pow_mul] at hl
  have hquot := hu.trans hl
  rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos (hp i) _) (pow_pos (hp j) _),
    ← pow_add, show k - j + (j - i) = k - i by omega, mul_comm (m k ^ _)] at hquot
  exact hquot

private theorem re_inner_pow_smul_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (G : H →L[ℂ] H) (hG : IsSelfAdjoint G) (l : ℕ) (b : ℝ) (x : H) :
    let y := (b : ℂ) • x + G x
    (⟪y, (G ^ l) y⟫_ℂ).re =
      (⟪x, (G ^ l) x⟫_ℂ).re * (b * b) +
        (2 * (⟪x, (G ^ (l + 1)) x⟫_ℂ).re) * b + (⟪x, (G ^ (l + 2)) x⟫_ℂ).re := by
  have move (v w : H) : ⟪G v, w⟫_ℂ = ⟪v, G w⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hG) v w
  have apply_pow (n : ℕ) :
      (G ^ n) (G x) = (G ^ (n + 1)) x := by rw [pow_succ, mul_apply_eq_comp]
  have pow_apply (n : ℕ) :
      G ((G ^ n) x) = (G ^ (n + 1)) x := by rw [pow_succ', mul_apply_eq_comp]
  dsimp only
  rw [map_add, _root_.map_smul]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
  rw [move x ((G ^ l) x), move x ((G ^ l) (G x)), pow_apply l, apply_pow l, pow_apply (l + 1)]
  ring

/-- Finite sums of moments of a positive bounded operator are nonnegative and locally log-convex.
`module: moment-interpolation.operator` -/
theorem sum_inner_pow_sq_le_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (G : H →L[ℂ] H) (hG : 0 ≤ G) {ι : Type*} (s : Finset ι) (x : ι → H) :
    let m l := ∑ i ∈ s, (⟪x i, (G ^ l) (x i)⟫_ℂ).re
    (∀ l, 0 ≤ m l) ∧ ∀ l, m (l + 1) ^ 2 ≤ m l * m (l + 2) := by
  intro m
  have hG' := ContinuousLinearMap.nonneg_iff_isPositive.mp hG
  have hsa := hG'.isSelfAdjoint
  have hpos (l : ℕ) : ∀ y : H, 0 ≤ (⟪y, (G ^ l) y⟫_ℂ).re := by
    induction l using Nat.twoStepInduction with
    | zero => intro y; simpa using inner_self_nonneg (𝕜 := ℂ) (x := y)
    | one => intro y; simpa using hG'.re_inner_nonneg_right y
    | more n hn _ =>
      intro y
      rw [pow_succ G (n + 1), pow_succ' G n, mul_apply_eq_comp, mul_apply_eq_comp,
        ← hG'.inner_left_eq_inner_right]
      exact hn (G y)
  have hm (l : ℕ) : 0 ≤ m l :=
    Finset.sum_nonneg fun i _ ↦ hpos l (x i)
  refine ⟨hm, fun l ↦ ?_⟩
  have hquad (b : ℝ) : 0 ≤ m l * (b * b) + (2 * m (l + 1)) * b + m (l + 2) := by
    have hn := Finset.sum_nonneg (s := s) fun i _ ↦
      hpos l ((b : ℂ) • x i + G (x i))
    simp only [re_inner_pow_smul_add G hsa, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul] at hn
    simpa [m, mul_assoc] using hn
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith only [hd]

end CftAnyons
