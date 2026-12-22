/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OscillatoryIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.PSeries

/-!
# Oscillatory Fourier integrals of a circle diffeomorphism

For a circle diffeomorphism with lift `φ` and a periodic amplitude `a`, the integral of
`a t * exp (2 π i (r t + q φ t))` over a period is at most `C / N ^ 2`, where `r, q ≥ 0` and
`r + q = N` is a positive integer. The constant depends only on bounds of `a`, `φ'` and their
derivatives.

`module: oscillatory-fourier`
-/

@[expose] public section

namespace CftAnyons

/-- The derivative of a function with `f (t + 1) = f t + k` has period one. -/
private theorem deriv_add_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {k : E} (h : ∀ t, f (t + 1) = f t + k) (t : ℝ) : deriv f (t + 1) = deriv f t := by
  rw [← deriv_comp_add_const, funext h, deriv_add_const]

/-- A uniform quadratic bound for the oscillatory Fourier integrals of a circle diffeomorphism. The
constant depends only on the lower bound `c` of `φ'` and on the bounds `A` of `a, a', a''` and `B`
of `φ'', φ'''`.
`module: oscillatory-fourier.bound` -/
theorem exists_norm_integral_mul_exp_le {c : ℝ} (hc : 0 < c) (A B : ℝ) :
    ∃ C : ℝ, ∀ (a : ℝ → ℂ) (φ : ℝ → ℝ),
    ContDiff ℝ 2 a → ContDiff ℝ 3 φ → (∀ t, a (t + 1) = a t) → (∀ t, φ (t + 1) = φ t + 1) →
    (∀ t, ‖a t‖ ≤ A ∧ ‖deriv a t‖ ≤ A ∧ ‖deriv (deriv a) t‖ ≤ A) →
    (∀ t, c ≤ deriv φ t ∧ |deriv (deriv φ) t| ≤ B ∧ |deriv (deriv (deriv φ)) t| ≤ B) →
    ∀ (r q : ℝ) (N : ℕ), 0 ≤ r → 0 ≤ q → 0 < N → r + q = N →
      ‖∫ t in (0 : ℝ)..1, a t * Complex.exp (2 * Real.pi * Complex.I * (r * t + q * φ t))‖ ≤
        C / N ^ 2 := by
  let μ := 2 * Real.pi * min 1 c
  let β := 2 * Real.pi * B
  have hμ : 0 < μ := by positivity
  refine ⟨A * (1 / μ ^ 2 + 4 * β / μ ^ 3 + 3 * β ^ 2 / μ ^ 4), ?_⟩
  intro a φ ha hφ pa pφ hA hB r q N hr hq hN hrq
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hqN : q ≤ N := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).2.1
  have ha1 : ContDiff ℝ 1 (deriv a) := ha.deriv' (n := 1)
  have hφ1 : ContDiff ℝ 2 (deriv φ) := hφ.deriv' (n := 2)
  have hφ2 : ContDiff ℝ 1 (deriv (deriv φ)) := hφ1.deriv' (n := 1)
  have dφ (t : ℝ) : HasDerivAt φ (deriv φ t) t := (hφ.differentiable (by simp) t).hasDerivAt
  have dφ1 (t : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
    (hφ1.differentiable (by simp) t).hasDerivAt
  have dφ2 (t : ℝ) : HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) t) t :=
    (hφ2.differentiable (by simp) t).hasDerivAt
  have pa1 := deriv_add_one_eq (f := a) (k := 0) (by simpa using pa)
  have pφ1 := deriv_add_one_eq pφ
  have pφ2 := deriv_add_one_eq (f := deriv φ) (k := 0) (by simpa using pφ1)
  have bd {x : ℝ} (hx : |x| ≤ B) : |2 * Real.pi * (q * x)| ≤ N * β := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_mul, abs_of_nonneg hq]
    calc 2 * Real.pi * (q * |x|) ≤ 2 * Real.pi * (N * B) := by gcongr
      _ = N * β := by ring
  have main := intervalIntegral.norm_integral_mul_cexp_le_of_periodic (A := A) (M := N * μ)
    (K := N * β) (θ := fun t ↦ 2 * Real.pi * (r * t + q * φ t))
    (p := fun t ↦ 2 * Real.pi * (r + q * deriv φ t))
    (p' := fun t ↦ 2 * Real.pi * (q * deriv (deriv φ) t))
    (p'' := fun t ↦ 2 * Real.pi * (q * deriv (deriv (deriv φ)) t))
    (fun t ↦ (ha.differentiable (by simp) t).hasDerivAt)
    (fun t ↦ (ha1.differentiable (by simp) t).hasDerivAt) (ha1.continuous_deriv le_rfl)
    (fun t ↦ by
      simpa using (((hasDerivAt_id t).const_mul r).add ((dφ t).const_mul q)).const_mul
        (2 * Real.pi))
    (fun t ↦ (((dφ1 t).const_mul q).const_add r).const_mul (2 * Real.pi))
    (fun t ↦ ((dφ2 t).const_mul q).const_mul (2 * Real.pi))
    (continuous_const.mul (continuous_const.mul (hφ2.continuous_deriv le_rfl)))
    (by simpa using pa 0) (by simpa using pa1 0)
    (by have := pφ1 0; rw [zero_add] at this; simp only [this])
    (by have := pφ2 0; rw [zero_add] at this; simp only [this])
    (by
      have h1 : φ 1 = φ 0 + 1 := by simpa using pφ 0
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨N, ?_⟩
      have h2 : (r : ℂ) + q = N := by exact_mod_cast hrq
      simp only [h1]
      push_cast
      linear_combination 2 * Real.pi * Complex.I * h2)
    (by positivity)
    (fun t ↦ by
      have h1 : min 1 c ≤ deriv φ t := (min_le_right _ _).trans (hB t).1
      have h2 : r * min 1 c ≤ r * 1 := by gcongr; exact min_le_left _ _
      calc N * μ = 2 * Real.pi * (r * min 1 c + q * min 1 c) := by rw [← hrq]; ring
        _ ≤ 2 * Real.pi * (r + q * deriv φ t) := by rw [mul_one] at h2; gcongr)
    (fun t ↦ (hA t).1) (fun t ↦ (hA t).2.1) (fun t ↦ (hA t).2.2)
    (fun t ↦ bd (hB t).2.1) (fun t ↦ bd (hB t).2.2)
  convert main using 1
  · congr 2 with t
    push_cast
    ring_nf
  · field_simp

/-- The family `(m + n + 1)⁻⁴` over pairs of natural numbers is summable.
`module: oscillatory-fourier.summable` -/
theorem summable_one_div_add_add_one_pow_four :
    Summable fun p : ℕ × ℕ ↦ 1 / ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 4 := by
  have h : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine (h.mul_of_nonneg h (fun _ ↦ by positivity) fun _ ↦ by positivity).of_nonneg_of_le
    (fun _ ↦ by positivity) fun ⟨m, n⟩ ↦ ?_
  rw [one_div_mul_one_div]
  have : ((m + 1 : ℕ) : ℝ) * (n + 1 : ℕ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (by nlinarith [Nat.zero_le (m * n)] : (m + 1) * (n + 1) ≤ (m + n + 1) ^ 2)
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc _ = (((m + 1 : ℕ) : ℝ) * (n + 1 : ℕ)) ^ 2 := by ring
    _ ≤ (((m + n + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

end CftAnyons
