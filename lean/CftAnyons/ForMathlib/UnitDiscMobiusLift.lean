/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Lifts of the Möbius transformations of the unit circle

The Möbius transformation `z ↦ (α z + β) / (conj β z + conj α)` with `|α|² - |β|² = 1` maps the unit
circle onto itself. In turns it lifts to a map of the real line, whose derivative is
`|conj β z + conj α|⁻²`. The lift is the translation by the double argument of `α` minus the double
argument of `1 + γ z`, where `γ = conj β / conj α` has absolute value less than one.
-/

@[expose] public section

open Real
open scoped ComplexConjugate

/-- A Möbius transformation of the unit circle has a differentiable lift `φ` in turns with
`φ (t + 1) = φ t + 1`, and its derivative is the inverse square of the absolute value of the
denominator. -/
theorem Complex.exists_hasDerivAt_lift_mobius {α β : ℂ} (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1) :
    ∃ φ : ℝ → ℝ, (∀ t, φ (t + 1) = φ t + 1) ∧ ∀ t,
      HasDerivAt φ (‖conj β * Circle.exp (2 * π * t) + conj α‖ ^ 2)⁻¹ t ∧
        Circle.exp (2 * π * φ t) * (conj β * Circle.exp (2 * π * t) + conj α) =
          α * Circle.exp (2 * π * t) + β := by
  have hα : α ≠ 0 := by
    rintro rfl
    nlinarith [norm_zero (E := ℂ), sq_nonneg ‖β‖]
  have hα' : conj α ≠ 0 := (map_ne_zero _).mpr hα
  set γ : ℂ := conj β / conj α with hγ
  have hγα : conj α * γ = conj β := mul_div_cancel₀ _ hα'
  have hγn : ‖α‖ ^ 2 * (1 - ‖γ‖ ^ 2) = 1 := by
    rw [hγ, norm_div, RCLike.norm_conj, RCLike.norm_conj, div_pow, mul_sub, mul_one,
      mul_div_cancel₀ _ (by simpa using hα), h]
  have hγ1 : ‖γ‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← sub_pos]
    exact (pos_iff_pos_of_mul_pos (hγn ▸ one_pos)).mp (by positivity)
  let z (t : ℝ) : ℂ := Circle.exp (2 * π * t)
  have hz (t : ℝ) : ‖z t‖ = 1 := Circle.norm_coe _
  have hz' (t : ℝ) : HasDerivAt z (2 * π * I * z t) t := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ (2 * π * s : ℂ) * I) (2 * π * I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (2 * π : ℂ)).mul_const I
    have h₂ := h₁.cexp
    simpa [z, Circle.coe_exp, mul_comm, mul_left_comm] using h₂
  have hp (t : ℝ) : 1 + γ * z t ∈ slitPlane := by
    refine .inl ?_
    have := (abs_le.mp (abs_re_le_norm (γ * z t))).1
    rw [norm_mul, hz, mul_one] at this
    rw [add_re, one_re]
    linarith
  -- Multiplication by the double argument exchanges a number and its conjugate.
  have harg (x : ℂ) : conj x * Circle.exp (2 * arg x) = x := by
    have hx : (‖x‖ : ℂ) * Circle.exp (arg x) = x := by
      rw [Circle.coe_exp, norm_mul_exp_arg_mul_I]
    conv_lhs => rw [← hx, map_mul, conj_ofReal, hx]
    rw [two_mul, Circle.exp_add, Circle.coe_mul, mul_assoc, ← mul_assoc (conj _), conj_mul',
      Circle.norm_coe, ofReal_one, one_pow, one_mul, hx]
  have harg' (x : ℂ) : x * Circle.exp (-(2 * arg x)) = conj x := by
    conv_lhs => rw [← harg x]
    rw [mul_assoc, harg, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, mul_one]
  have hm (t : ℝ) : conj β * z t + conj α = conj α * (1 + γ * z t) := by
    rw [← hγα]
    ring
  refine ⟨fun t ↦ t + arg α / π - arg (1 + γ * z t) / π, fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · have hzp : z (t + 1) = z t := by simp only [z, mul_add, mul_one, Circle.exp_add_two_pi]
    simp only [hzp]
    ring
  · change HasDerivAt _ (‖conj β * z t + conj α‖ ^ 2)⁻¹ t
    have h₁ : HasDerivAt (fun s ↦ arg (1 + γ * z s))
        (γ * (2 * π * I * z t) / (1 + γ * z t)).im t := by
      simpa [Function.comp_def, log_im] using
        imCLM.hasFDerivAt.comp_hasDerivAt t (((hz' t).const_mul γ).const_add 1 |>.clog_real (hp t))
    convert! ((hasDerivAt_id t).add_const (arg α / π)).sub (h₁.div_const π) using 1
    have hu : normSq (γ * z t) = ‖γ‖ ^ 2 := by rw [normSq_eq_norm_sq, norm_mul, hz, mul_one]
    have hp₀ : normSq (1 + γ * z t) ≠ 0 := normSq_eq_zero.not.mpr (slitPlane_ne_zero (hp t))
    have him : γ * (2 * π * I * z t) / (1 + γ * z t) =
        ((2 * π : ℝ) : ℂ) * (1 - (1 + γ * z t)⁻¹) * I := by
      have := slitPlane_ne_zero (hp t)
      field_simp
      push_cast
      ring
    have hN : normSq (1 + γ * z t) = 1 + 2 * (γ * z t).re + ‖γ‖ ^ 2 := by
      rw [normSq_add, hu]
      simp
      ring
    have hα₂ : (‖α‖ ^ 2)⁻¹ = 1 - ‖γ‖ ^ 2 := inv_eq_of_mul_eq_one_right hγn
    rw [hm, norm_mul, RCLike.norm_conj, mul_pow, mul_inv, hα₂, ← normSq_eq_norm_sq (1 + _), him,
      mul_I_im, re_ofReal_mul, sub_re, inv_re, add_re, one_re, mul_right_comm,
      mul_div_cancel_right₀ _ pi_ne_zero, ← div_eq_mul_inv]
    field_simp
    rw [hN]
    ring
  · change _ * (conj β * z t + conj α) = α * z t + β
    have h₁ : (Circle.exp (2 * π * (t + arg α / π - arg (1 + γ * z t) / π)) : ℂ) =
        z t * Circle.exp (2 * arg α) * Circle.exp (-(2 * arg (1 + γ * z t))) := by
      rw [← Circle.coe_mul, ← Circle.coe_mul, ← Circle.exp_add, ← Circle.exp_add]
      congr 2
      field_simp
      ring
    have h₂ : α * conj γ = β := by rw [← conj_conj α, ← map_mul, hγα, conj_conj]
    have h₃ : z t * conj (z t) = 1 := by rw [mul_conj', hz, ofReal_one, one_pow]
    calc _ = z t * (conj α * Circle.exp (2 * arg α)) *
          ((1 + γ * z t) * Circle.exp (-(2 * arg (1 + γ * z t)))) := by rw [h₁, hm]; ring
      _ = α * z t + α * conj γ * (z t * conj (z t)) := by
        rw [harg, harg', map_add, map_mul, map_one]
        ring
      _ = α * z t + β := by rw [h₂, h₃, mul_one]
