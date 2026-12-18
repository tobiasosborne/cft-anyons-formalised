/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The Fourier transform under an affine substitution -/

@[expose] public section

open scoped FourierTransform Real
open MeasureTheory

namespace Real

/-- The Fourier transform of `x ↦ h⁻¹ * f ((x - A) / h)`, for `h > 0`, is the
phase `exp (-2πi A ξ)` times the Fourier transform of `f` at `h ξ`. -/
theorem fourier_inv_mul_comp_sub_div (f : ℝ → ℂ) {h : ℝ} (hh : 0 < h) (A ξ : ℝ) :
    𝓕 (fun x ↦ (h : ℂ)⁻¹ * f ((x - A) / h)) ξ =
      Complex.exp ((-2 * π * A * ξ : ℝ) * Complex.I) * 𝓕 f (h * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let G : ℝ → ℂ := fun t ↦
    Complex.exp ((-2 * π * (A + h * t) * ξ : ℝ) * Complex.I) • ((h : ℂ)⁻¹ * f t)
  have hG : ∀ v : ℝ, Complex.exp ((-2 * π * v * ξ : ℝ) * Complex.I) •
      ((h : ℂ)⁻¹ * f ((v - A) / h)) = G ((v - A) / h) := by
    intro v
    simp only [G]
    have hrw : (-2 * π * (A + h * ((v - A) / h)) * ξ : ℝ) = -2 * π * v * ξ := by
      field_simp
      ring
    rw [hrw]
  simp only [hG]
  have step1 : (∫ v : ℝ, G ((v - A) / h)) = ∫ v : ℝ, G (v / h) := by
    have hsub := integral_sub_right_eq_self (fun u : ℝ ↦ G (u / h)) A (μ := volume)
    simpa using hsub
  rw [step1]
  have step2 : (∫ v : ℝ, G (v / h)) = (h : ℂ) * ∫ t : ℝ, G t := by
    have e : ∀ v : ℝ, v / h = h⁻¹ * v := fun v ↦ by rw [div_eq_inv_mul]
    simp only [e, Measure.integral_comp_mul_left, inv_inv, abs_of_pos hh]
    simp
  rw [step2, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [G, smul_eq_mul]
  have hexp : Complex.exp ((-2 * π * (A + h * t) * ξ : ℝ) * Complex.I) =
      Complex.exp ((-2 * π * A * ξ : ℝ) * Complex.I) *
        Complex.exp ((-2 * π * t * (h * ξ) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

/-- An integral of `f` against two phase factors whose phases sum to a
constant plus the Fourier phase at `ξ` is the constant phase times `𝓕 f ξ`. -/
theorem integral_mul_exp_mul_exp (f : ℝ → ℂ) {p q : ℝ → ℝ} {c ξ : ℝ}
    (h : ∀ j, p j + q j = c + -2 * π * j * ξ) :
    ∫ j, f j * Complex.exp ((p j : ℂ) * Complex.I) *
        Complex.exp ((q j : ℂ) * Complex.I) =
      Complex.exp ((c : ℂ) * Complex.I) * 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with j
  have hce : ((p j : ℂ) * Complex.I + (q j : ℂ) * Complex.I) =
      ((c : ℂ) * Complex.I + ((-2 * π * j * ξ : ℝ) : ℂ) * Complex.I) := by
    rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, h j]
  calc f j * Complex.exp ((p j : ℂ) * Complex.I) *
        Complex.exp ((q j : ℂ) * Complex.I) =
        f j * Complex.exp ((p j : ℂ) * Complex.I + (q j : ℂ) * Complex.I) := by
        rw [Complex.exp_add]
        ring
    _ = Complex.exp ((c : ℂ) * Complex.I) *
        (Complex.exp (((-2 * π * j * ξ : ℝ) : ℂ) * Complex.I) • f j) := by
        rw [hce, Complex.exp_add]
        simp only [smul_eq_mul]
        ring

end Real
