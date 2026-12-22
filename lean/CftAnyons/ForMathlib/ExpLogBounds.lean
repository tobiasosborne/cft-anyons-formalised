/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Bounds for the complex logarithm and exponential

The norm of `Complex.log (1 + ζ)` for `‖ζ‖ < 1`, the bound
`‖Complex.exp u - 1‖ ≤ Real.exp ‖u‖ - 1`, the bound
`v ^ a * Real.exp (-(v / 2)) ≤ (2 * a / Real.exp 1) ^ a` and the bound
`(n / Real.exp 1) ^ n ≤ n !`.
-/

@[expose] public section

namespace Complex

/-- For `‖ζ‖ < 1`, the norm of `Complex.log (1 + ζ)` is at most
`‖ζ‖ / (1 - ‖ζ‖)`. -/
theorem norm_log_one_add_le_div {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ‖Complex.log (1 + ζ)‖ ≤ ‖ζ‖ / (1 - ‖ζ‖) := by
  have h1 : (0 : ℝ) < 1 - ‖ζ‖ := by linarith [norm_nonneg ζ]
  have hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) * ζ‖ ≤ ‖ζ‖ := by
    intro t ht
    rw [Set.mem_Icc] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg ζ, ht.2]
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + (t : ℂ) * ζ) ∈ slitPlane := by
    intro t ht
    apply Complex.mem_slitPlane_iff.2
    left
    have hre : (1 + (t : ℂ) * ζ).re = 1 + ((t : ℂ) * ζ).re := by simp
    have hle := neg_le_of_abs_le (Complex.abs_re_le_norm ((t : ℂ) * ζ))
    have hle2 := hnorm t ht
    linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => Complex.log (1 + (s : ℂ) * ζ))
        (ζ / (1 + (t : ℂ) * ζ)) (Set.Icc 0 1) t := by
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    have hinner : HasDerivAt (fun s : ℝ => (1 + (s : ℂ) * ζ)) ζ t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const ζ).const_add 1
    exact hinner.clog_real (hmem t ht)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖ζ / (1 + (t : ℂ) * ζ)‖ ≤ ‖ζ‖ / (1 - ‖ζ‖) := by
    intro t ht
    have hge : 1 - ‖ζ‖ ≤ ‖1 + (t : ℂ) * ζ‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * ζ))
      simp only [norm_neg, norm_one, sub_neg_eq_add] at h
      have ht1 := hnorm t ht
      linarith
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) h1 hge
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 1) (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
  simpa using h

/-- The norm of `Complex.exp u - 1` is at most `Real.exp ‖u‖ - 1`. -/
theorem norm_exp_sub_one_le_exp_norm_sub_one (u : ℂ) :
    ‖Complex.exp u - 1‖ ≤ Real.exp ‖u‖ - 1 := by
  have hnorm : Summable fun n => ‖u ^ (n + 1) / ((n + 1).factorial : ℂ)‖ :=
    (summable_nat_add_iff 1).mpr (NormedSpace.norm_expSeries_div_summable u)
  have hsum : Summable fun n => u ^ n / (n.factorial : ℂ) :=
    (NormedSpace.norm_expSeries_div_summable u).of_norm
  have hcexp : Complex.exp u - 1 = ∑' n, u ^ (n + 1) / ((n + 1).factorial : ℂ) := by
    have h1 : Complex.exp u = ∑' n, u ^ n / (n.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact congrFun NormedSpace.exp_eq_tsum_div u
    rw [h1, ← hsum.sum_add_tsum_nat_add 1]
    simp
  have hrexp : Real.exp ‖u‖ - 1 = ∑' n, ‖u‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have h1 : Real.exp ‖u‖ = ∑' n, ‖u‖ ^ n / (n.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact congrFun NormedSpace.exp_eq_tsum_div ‖u‖
    rw [h1, ← (Real.summable_pow_div_factorial ‖u‖).sum_add_tsum_nat_add 1]
    simp
  rw [hcexp, hrexp]
  refine (norm_tsum_le_tsum_norm hnorm).trans_eq (tsum_congr fun n => ?_)
  rw [norm_div, norm_pow, Complex.norm_natCast]

end Complex

namespace Real

/-- For `0 ≤ a` and `0 < v`, one has
`v ^ a * Real.exp (-(v / 2)) ≤ (2 * a / Real.exp 1) ^ a`, with the real
powers and `0 ^ 0 = 1`. -/
theorem rpow_mul_exp_neg_half_le {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    v ^ a * Real.exp (-(v / 2)) ≤ (2 * a / Real.exp 1) ^ a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [Real.rpow_zero, one_mul, mul_zero, zero_div]
    exact Real.exp_le_one_iff.2 (by linarith)
  · have h2a : (0 : ℝ) < 2 * a := by linarith
    have hbase : (0 : ℝ) < 2 * a / Real.exp 1 := by positivity
    have hpos1 : 0 < v ^ a * Real.exp (-(v / 2)) := by positivity
    have hpos2 : 0 < (2 * a / Real.exp 1) ^ a := Real.rpow_pos_of_pos hbase a
    rw [← Real.log_le_log_iff hpos1 hpos2]
    rw [Real.log_mul (Real.rpow_pos_of_pos hv a).ne' (Real.exp_ne_zero _),
      Real.log_rpow hv, Real.log_exp, Real.log_rpow hbase,
      Real.log_div h2a.ne' (Real.exp_ne_zero 1), Real.log_exp]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < v / (2 * a) by positivity)
    rw [Real.log_div hv.ne' h2a.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_sub, mul_sub, mul_one] at hmul
    have hdiv : a * (v / (2 * a)) = v / 2 := by field_simp
    linarith

/-- For every natural `n`, one has `(n / Real.exp 1) ^ n ≤ n !`. -/
theorem pow_div_exp_one_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ n.factorial := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hexp : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul]; simp
  have hfact : (0 : ℝ) < n.factorial := by positivity
  have he : (0 : ℝ) < Real.exp 1 ^ n := by positivity
  rw [div_pow, div_le_iff₀ he]
  rw [div_le_iff₀ hfact, hexp, mul_comm] at h
  exact h

end Real
