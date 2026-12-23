/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The Fourier coefficients of a twice continuously differentiable function

Two integrations by parts show that the Fourier coefficient at `n` of a `C²` function on the circle
of length one is `O (n⁻²)`.
-/

@[expose] public section

open MeasureTheory Set

/-- The Fourier coefficient on `[0, 1]` of a function with equal boundary values is bounded by the
one of its derivative. -/
private theorem norm_fourierCoeffOn_le_deriv {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (h : g 1 = g 0)
    {n : ℕ} (hn : 0 < n) : ‖fourierCoeffOn zero_lt_one g (n : ℤ)‖ ≤
      ‖fourierCoeffOn zero_lt_one (deriv g) (n : ℤ)‖ / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  rw [fourierCoeffOn_of_hasDerivAt zero_lt_one (by exact_mod_cast hn.ne')
    (fun x _ ↦ (hg.differentiable one_ne_zero x).hasDerivAt) (hd.intervalIntegrable _ _), h,
    sub_self, mul_zero, zero_sub, norm_mul, norm_neg, norm_mul, div_eq_inv_mul _ (n : ℝ)]
  have h₁ : ‖1 / (-2 * Real.pi * Complex.I * ((n : ℤ) : ℂ))‖ ≤ (n : ℝ)⁻¹ := by
    have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    simp only [one_div, norm_inv, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le, Int.cast_natCast,
      Complex.norm_natCast]
    exact inv_anti₀ hn' (by nlinarith)
  refine mul_le_mul h₁ (by simp) (by positivity) (by positivity)

/-- The Fourier coefficient at `n` of a twice continuously differentiable function on the circle of
length one is at most a constant times `n⁻²`. -/
theorem exists_norm_fourierCoeff_le_div_sq {f : C(AddCircle (1 : ℝ), ℂ)}
    (hf : ContDiff ℝ 2 fun t : ℝ ↦ f t) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ‖fourierCoeff f (n : ℤ)‖ ≤ C / n ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t : ℝ ↦ f t := ⟨_, rfl⟩
  rw [← hg] at hf
  have hper (t : ℝ) : g (t + 1) = g t := by rw [hg]; exact congrArg f (AddCircle.coe_add_period 1 t)
  have hg₁ : ContDiff ℝ 1 (deriv g) := hf.deriv' (n := 1)
  have hper₁ : deriv g (0 + 1) = deriv g 0 := by
    rw [← deriv_comp_add_const, funext hper]
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg₁.continuous_deriv le_rfl).continuousOn
  have hcoeff (n : ℤ) : fourierCoeff f n = fourierCoeffOn zero_lt_one g n := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeffOn_eq_integral, hg]
    simp
  refine ⟨C, fun n hn ↦ ?_⟩
  have h₁ := norm_fourierCoeffOn_le_deriv (hf.of_le (by norm_num)) (by simpa using hper 0) hn
  have h₂ := norm_fourierCoeffOn_le_deriv hg₁ (by simpa using hper₁) hn
  have h₃ : ‖fourierCoeffOn zero_lt_one (deriv (deriv g)) (n : ℤ)‖ ≤ C := by
    rw [fourierCoeffOn_eq_integral]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
      (f := fun x ↦ fourier (-(n : ℤ)) (x : AddCircle ((1 : ℝ) - 0)) • deriv (deriv g) x)
      fun x hx ↦ by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        exact hC x (uIoc_subset_uIcc hx)
    simpa using this
  rw [hcoeff, sq, ← div_div]
  exact h₁.trans (by gcongr; exact h₂.trans (by gcongr))
