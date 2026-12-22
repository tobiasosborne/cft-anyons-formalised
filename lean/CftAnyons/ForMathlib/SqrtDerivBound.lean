/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Derivative bounds for the square root of a positive function -/

@[expose] public section

open Real

/-- The square root of a function with values in `[c, M]`, `c > 0`, whose first and second
derivatives are at most `M`, has a common bound for its values and its first and second derivatives.
The bound depends only on `c` and `M`. The square root is read as a complex function. -/
theorem exists_norm_deriv_sqrt_le {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ A : ℝ, ∀ u : ℝ → ℝ, ContDiff ℝ 2 u →
      (∀ t, c ≤ u t ∧ u t ≤ M ∧ |deriv u t| ≤ M ∧ |deriv (deriv u) t| ≤ M) →
      ContDiff ℝ 2 (fun t ↦ (√(u t) : ℂ)) ∧
      ∀ t, ‖(√(u t) : ℂ)‖ ≤ A ∧ ‖deriv (fun t ↦ (√(u t) : ℂ)) t‖ ≤ A ∧
        ‖deriv (deriv fun t ↦ (√(u t) : ℂ)) t‖ ≤ A := by
  have hs : 0 < √c := sqrt_pos.mpr hc
  let B := M / (2 * √c)
  refine ⟨max √M (max B ((M + 2 * B ^ 2) / (2 * √c))), fun u hu h ↦ ?_⟩
  have hpos (t : ℝ) : u t ≠ 0 := (hc.trans_le (h t).1).ne'
  have hroot (t : ℝ) : √c ≤ √(u t) := sqrt_le_sqrt (h t).1
  have hu' : ContDiff ℝ 1 (deriv u) := hu.deriv' (n := 1)
  -- the real function and its two derivatives
  have h₁ (t : ℝ) : HasDerivAt (fun t ↦ √(u t)) (deriv u t / (2 * √(u t))) t :=
    ((hu.differentiable (by simp) t).hasDerivAt).sqrt (hpos t)
  have h₂ (t : ℝ) : HasDerivAt (fun t ↦ deriv u t / (2 * √(u t)))
      ((deriv (deriv u) t - 2 * (deriv u t / (2 * √(u t))) ^ 2) / (2 * √(u t))) t := by
    have hne : √(u t) ≠ 0 := (hs.trans_le (hroot t)).ne'
    convert ((hu'.differentiable (by simp) t).hasDerivAt).fun_div ((h₁ t).const_mul 2)
      (mul_ne_zero two_ne_zero hne) using 1
    field_simp
  have hd₁ : deriv (fun t ↦ (√(u t) : ℂ)) = fun t ↦ ((deriv u t / (2 * √(u t)) : ℝ) : ℂ) :=
    funext fun t ↦ (h₁ t).ofReal_comp.deriv
  have hB (t : ℝ) : |deriv u t / (2 * √(u t))| ≤ B := by
    have hM : 0 ≤ M := (abs_nonneg _).trans (h t).2.2.1
    rw [abs_div, abs_of_pos (mul_pos two_pos (hs.trans_le (hroot t)))]
    exact div_le_div₀ hM (h t).2.2.1 (by positivity) (by linarith [hroot t])
  refine ⟨Complex.ofRealCLM.contDiff.comp (hu.sqrt hpos), fun t ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [Complex.norm_real, norm_of_nonneg (sqrt_nonneg _)]
    exact le_max_of_le_left (sqrt_le_sqrt (h t).2.1)
  · rw [hd₁, Complex.norm_real]
    exact le_max_of_le_right (le_max_of_le_left (hB t))
  · rw [hd₁, (h₂ t).ofReal_comp.deriv, Complex.norm_real, norm_eq_abs, abs_div,
      abs_of_pos (mul_pos two_pos (hs.trans_le (hroot t)))]
    have hM : 0 ≤ M := (abs_nonneg _).trans (h t).2.2.1
    refine le_max_of_le_right (le_max_of_le_right (div_le_div₀ (by positivity) ?_ (by positivity)
      (by linarith [hroot t])))
    refine (abs_sub _ _).trans (add_le_add (h t).2.2.2 ?_)
    rw [abs_mul, abs_two, abs_pow]
    gcongr
    exact hB t
