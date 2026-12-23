/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Fourier integral of the Cauchy density

The integral of `(1 + t ^ 2)⁻¹ * exp (i s t)` over the real line is `π * exp (-|s|)`. The Fourier
transform of `exp (-|x|)` is computed on the two half-lines, and the inversion formula gives the
result.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real FourierTransform

private theorem exp_smul_exp_neg_abs_Iic (w : ℝ) {x : ℝ} (hx : x ∈ Iic (0 : ℝ)) :
    Complex.exp (↑(-2 * π * x * w) * Complex.I) • (Real.exp (-|x|) : ℂ) =
      Complex.exp ((1 - 2 * π * w * Complex.I) * x) := by
  rw [abs_of_nonpos hx, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem exp_smul_exp_neg_abs_Ioi (w : ℝ) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    Complex.exp (↑(-2 * π * x * w) * Complex.I) • (Real.exp (-|x|) : ℂ) =
      Complex.exp ((-1 - 2 * π * w * Complex.I) * x) := by
  rw [abs_of_pos hx, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem fourier_exp_neg_abs (w : ℝ) :
    𝓕 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) w = 2 * ((1 + (2 * π * w) ^ 2)⁻¹ : ℝ) := by
  have h1 : 0 < (1 - 2 * π * w * Complex.I : ℂ).re := by simp
  have h2 : (-1 - 2 * π * w * Complex.I : ℂ).re < 0 := by simp
  have h1' : (1 - 2 * π * w * Complex.I : ℂ) ≠ 0 := fun h ↦ by simp [h] at h1
  have h2' : (-1 - 2 * π * w * Complex.I : ℂ) ≠ 0 := fun h ↦ by simp [h] at h2
  have h3 : (1 + (2 * π * w) ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + (2 * π * w) ^ 2 : ℝ) ≠ 0)
  rw [Real.fourier_real_eq_integral_exp_smul, ← intervalIntegral.integral_Iic_add_Ioi (b := 0)
    ((integrableOn_exp_mul_complex_Iic h1 0).congr_fun
      (fun x hx ↦ (exp_smul_exp_neg_abs_Iic w hx).symm) measurableSet_Iic)
    ((integrableOn_exp_mul_complex_Ioi h2 0).congr_fun
      (fun x hx ↦ (exp_smul_exp_neg_abs_Ioi w hx).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Iic fun x hx ↦ exp_smul_exp_neg_abs_Iic w hx,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ exp_smul_exp_neg_abs_Ioi w hx,
    integral_exp_mul_complex_Iic h1, integral_exp_mul_complex_Ioi h2, Complex.ofReal_inv]
  push_cast
  simp only [mul_zero, Complex.exp_zero]
  rw [div_add_div _ _ h1' h2', ← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero h1' h2') h3]
  linear_combination (-(8 : ℂ) * π ^ 2 * w ^ 2) * Complex.I_sq

private theorem integrable_exp_neg_abs : Integrable fun x : ℝ ↦ Real.exp (-|x|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union
    ((integrableOn_exp_mul_Iic one_pos 0).congr_fun (fun x hx ↦ ?_) measurableSet_Iic)
    ((integrableOn_exp_mul_Ioi neg_one_lt_zero 0).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi)
  · simp [abs_of_nonpos (mem_Iic.mp hx)]
  · simp [abs_of_pos (mem_Ioi.mp hx)]

/-- The Fourier integral of the Cauchy density: the integral of `(1 + t ^ 2)⁻¹ * exp (i s t)` is
`π * exp (-|s|)`. -/
theorem integral_inv_one_add_sq_mul_cexp (s : ℝ) :
    ∫ t : ℝ, ((1 + t ^ 2)⁻¹ : ℝ) * Complex.exp (s * t * Complex.I) = π * Real.exp (-|s|) := by
  let g : ℝ → ℂ := fun t ↦ ((1 + t ^ 2)⁻¹ : ℝ) * Complex.exp (s * t * Complex.I)
  have hint : Integrable (𝓕 fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) := by
    rw [funext fourier_exp_neg_abs]
    exact ((integrable_inv_one_add_sq.comp_mul_left' Real.two_pi_pos.ne').ofReal).const_mul 2
  have h := congrFun (Continuous.fourierInv_fourier_eq (by fun_prop) integrable_exp_neg_abs.ofReal
    hint) s
  rw [Real.fourierInv_eq'] at h
  have hg (v : ℝ) : Complex.exp (↑(2 * π * inner ℝ v s) * Complex.I) •
      𝓕 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) v = 2 * g (2 * π * v) := by
    rw [fourier_exp_neg_abs]
    simp only [g, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf
  simp_rw [hg] at h
  rw [integral_const_mul, Measure.integral_comp_mul_left g, abs_of_pos (by positivity)] at h
  rw [← h, Complex.real_smul]
  change ∫ t, g t = _
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
