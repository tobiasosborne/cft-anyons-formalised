/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# The power series of `(1 - x) ^ a` by its recursion

The coefficients `c k` of the power series of `(1 - x) ^ a` at `0` are determined by `c 0 = 1` and
`(k + 1) c (k + 1) = (k - a) c k`. Here Mathlib's binomial series is stated for every sequence with
this recursion, first for numbers `x` with `‖x‖ < 1`, then for continuous functions on a compact
space with values in the open unit disc, with uniform convergence.
-/

public section

namespace Complex

variable {a : ℂ} {c : ℕ → ℂ}

private theorem eq_neg_one_pow_mul_choose (h₀ : c 0 = 1)
    (hc : ∀ k : ℕ, (k + 1) * c (k + 1) = (k - a) * c k) (k : ℕ) :
    c k = (-1) ^ k * Ring.choose a k := by
  have hch (k : ℕ) : ((k : ℂ) + 1) * Ring.choose a (k + 1) = (a - k) * Ring.choose a k := by
    have h := Ring.descPochhammer_eq_factorial_smul_choose a (k + 1)
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
      Ring.descPochhammer_eq_factorial_smul_choose, Nat.factorial_succ] at h
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_succ, mul_one] at h
    refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k.factorial : ℂ) ≠ 0) ?_
    linear_combination -h
  induction k with
  | zero => simp [h₀]
  | succ k ih =>
    refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero k : (k : ℂ) + 1 ≠ 0) ?_
    rw [hc, ih, pow_succ]
    linear_combination (-1) ^ k * hch k

/-- There is a sequence with the recursion of the coefficients of `(1 - x) ^ a`. -/
theorem exists_coeff_one_sub_cpow (a : ℂ) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ ∀ k : ℕ, (k + 1) * c (k + 1) = (k - a) * c k := by
  refine ⟨fun k ↦ Nat.rec 1 (fun k x ↦ (k - a) * x / (k + 1)) k, rfl, fun k ↦ ?_⟩
  exact mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero k)

/-- The power series of `(1 - x) ^ a` converges absolutely in the open unit disc. -/
theorem summable_norm_coeff_one_sub_cpow (h₀ : c 0 = 1)
    (hc : ∀ k : ℕ, (k + 1) * c (k + 1) = (k - a) * c k) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun k ↦ ‖c k‖ * r ^ k := by
  lift r to NNReal using hr
  have h := (binomialSeries ℂ a).summable_norm_mul_pow (r := r)
    ((ENNReal.coe_lt_one_iff.mpr (by exact_mod_cast hr₁)).trans_le binomialSeries_radius_ge_one)
  refine h.congr fun k ↦ ?_
  rw [eq_neg_one_pow_mul_choose h₀ hc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    binomialSeries, FormalMultilinearSeries.ofScalars_norm]

/-- **Binomial series** for `(1 - x) ^ a`, with the coefficients given by their recursion. -/
theorem hasSum_one_sub_cpow (h₀ : c 0 = 1)
    (hc : ∀ k : ℕ, (k + 1) * c (k + 1) = (k - a) * c k) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k ↦ c k * x ^ k) ((1 - x) ^ a) := by
  have h := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (y := -x)
    (by rw [mem_eball_zero_iff, eNorm_neg, eNorm_eq_nnNorm]; exact_mod_cast hx)
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun k ↦ ?_
  rw [eq_neg_one_pow_mul_choose h₀ hc, binomialSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, neg_pow]
  ring

end Complex

/-- The binomial series of a continuous function `x` with `‖x‖ < 1` on a compact space converges
uniformly to the continuous function `(1 - x) ^ a`. -/
theorem ContinuousMap.exists_hasSum_one_sub_cpow {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a : ℂ} {c : ℕ → ℂ} (h₀ : c 0 = 1) (hc : ∀ k : ℕ, (k + 1) * c (k + 1) = (k - a) * c k)
    {x : C(X, ℂ)} (hx : ‖x‖ < 1) :
    ∃ y : C(X, ℂ), HasSum (fun k ↦ c k • x ^ k) y ∧ ∀ t, y t = (1 - x t) ^ a := by
  have hs : Summable fun k ↦ c k • x ^ k := by
    refine .of_norm_bounded
      (Complex.summable_norm_coeff_one_sub_cpow h₀ hc (norm_nonneg x) hx) fun k ↦ ?_
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    rw [ContinuousMap.pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (x.norm_coe_le_norm t) k
  refine ⟨_, hs.hasSum, fun t ↦ ?_⟩
  refine (((ContinuousMap.evalCLM ℂ t).hasSum hs.hasSum).congr_fun fun k ↦ ?_).unique
    (Complex.hasSum_one_sub_cpow h₀ hc ((x.norm_coe_le_norm t).trans_lt hx))
  simp
