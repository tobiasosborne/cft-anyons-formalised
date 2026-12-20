/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Bounds on `Real.sinc` and the mean square chord of a rotating phase -/

@[expose] public section

namespace Real

/-- Away from the interval `(-2, 2)` the function `sinc` is at most `1 / 2`. -/
theorem sinc_le_half {y : ℝ} (hy : 2 ≤ |y|) : sinc y ≤ 1 / 2 := by
  have h0 : y ≠ 0 := by
    rintro rfl
    norm_num at hy
  refine (sinc_le_inv_abs h0).trans ?_
  rw [one_div]
  exact inv_anti₀ two_pos hy

/-- Near zero the function `sinc` is quadratically close to `1`. -/
theorem one_sub_sinc_le (y : ℝ) : 1 - sinc y ≤ y ^ 2 / 6 := by
  have key : ∀ z : ℝ, 0 < z → 1 - sinc z ≤ z ^ 2 / 6 := fun z hz ↦ by
    have h : 1 - z ^ 2 / 6 ≤ sin z / z := by
      rw [le_div_iff₀ hz]
      linarith [sin_ge_sub_cube hz.le]
    rw [sinc_of_ne_zero hz.ne']
    linarith
  rcases lt_trichotomy y 0 with h | rfl | h
  · simpa using key (-y) (neg_pos.2 h)
  · simp
  · exact key y h

/-- The integral of a cosine over a symmetric interval in terms of `sinc`. -/
theorem integral_cos_mul_eq_sinc (ω δ : ℝ) :
    ∫ t in (-δ)..δ, cos (t * ω) = 2 * δ * sinc (δ * ω) := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
    ring
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  rw [intervalIntegral.integral_comp_mul_right _ hω, integral_cos,
    sinc_of_ne_zero (mul_ne_zero hδ hω), neg_mul, sin_neg, smul_eq_mul]
  field

/-- The mean over `t ∈ [-δ, δ]` of the squared distance of the phase `exp (i t ω)` from `1`. -/
theorem mean_norm_exp_mul_I_sub_one_sq (ω : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (2 * δ)⁻¹ * ∫ t in (-δ)..δ, ‖Complex.exp ((t * ω : ℝ) * Complex.I) - 1‖ ^ 2 =
      2 * (1 - sinc (δ * ω)) := by
  have h (θ : ℝ) : ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 = 2 - 2 * cos θ := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    linarith [sin_sq_add_cos_sq θ]
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_cos_mul_eq_sinc,
    intervalIntegral.integral_const, smul_eq_mul]
  field

end Real
