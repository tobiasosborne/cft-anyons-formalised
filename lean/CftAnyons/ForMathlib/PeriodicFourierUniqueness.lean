/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import CftAnyons.ForMathlib.PeriodicUnitaryEigenbasis

/-!
# Uniqueness of Fourier coefficients on the line

The Fourier coefficients of a continuous function of period `2π` on `ℝ`, written as integrals over
`[0, 2π]`, determine the function. This is `eq_zero_of_fourierCoeff_eq_zero` without the circle.

## Main results

* `Function.Periodic.eq_zero_of_integral_exp_mul_eq_zero`: all coefficients vanish.
* `Function.Periodic.eq_of_integral_exp_mul_eq_zero`: all coefficients except the one of `0` vanish.
-/

@[expose] public section

open Complex

namespace Function.Periodic

variable {f : ℝ → ℂ}

/-- A continuous function of period `2π` whose Fourier coefficients all vanish is zero. -/
theorem eq_zero_of_integral_exp_mul_eq_zero (hp : Periodic f (2 * Real.pi)) (hf : Continuous f)
    (h : ∀ n : ℤ, ∫ θ in (0 : ℝ)..2 * Real.pi, exp (-((n : ℂ) * (θ : ℂ) * I)) * f θ = 0) :
    f = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hf⟩
  have hF : F = 0 := by
    refine eq_zero_of_fourierCoeff_eq_zero fun n ↦ ?_
    rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
    refine smul_eq_zero_of_right _ (Eq.trans ?_ (h n))
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    change fourier (-n) (θ : AddCircle (2 * Real.pi)) • f θ = _
    rw [fourier_coe_apply, smul_eq_mul]
    congr 2
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  funext θ
  exact congr($hF (θ : AddCircle (2 * Real.pi)))

/-- A continuous function of period `2π` whose Fourier coefficients vanish, except possibly the one
of `0`, is constant. -/
theorem eq_of_integral_exp_mul_eq_zero (hp : Periodic f (2 * Real.pi)) (hf : Continuous f)
    (h : ∀ n : ℤ, n ≠ 0 →
      ∫ θ in (0 : ℝ)..2 * Real.pi, exp (-((n : ℂ) * (θ : ℂ) * I)) * f θ = 0) (x y : ℝ) :
    f x = f y := by
  let w : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ
  have h0 : (fun θ ↦ f θ - w) = 0 := by
    refine eq_zero_of_integral_exp_mul_eq_zero (fun θ ↦ by simp only [hp θ])
      (hf.sub continuous_const) fun n ↦ ?_
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [w, -mul_inv_rev]
    · have hc : -((n : ℂ) * I) ≠ 0 := by simp [hn]
      have he (θ : ℝ) : exp (-((n : ℂ) * (θ : ℂ) * I)) = exp (-((n : ℂ) * I) * θ) := by ring_nf
      have h1 : exp (-((n : ℂ) * I) * (2 * Real.pi : ℝ)) = 1 :=
        exp_eq_one_iff.mpr ⟨-n, by push_cast; ring⟩
      rw [h n hn, funext he, integral_exp_mul_complex hc, h1]
      simp
  exact (sub_eq_zero.mp congr($h0 x)).trans (sub_eq_zero.mp congr($h0 y)).symm

end Function.Periodic
