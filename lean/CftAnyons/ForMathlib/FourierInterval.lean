/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Fourier characters integrated on symmetric intervals -/

@[expose] public section

open scoped Real

/-- At period one, the integral of a Fourier character over the symmetric interval of
length `c` is the sinc kernel, with value `c` at frequency zero. -/
theorem integral_fourier_symmetric (c : ℝ) (n : ℤ) :
    (∫ x in -(c / 2)..(c / 2), fourier (T := 1) n (x : AddCircle (1 : ℝ))) =
      if n = 0 then (c : ℂ) else
        (↑(Real.sin (π * c * n) / (π * n)) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [ite_eq_right hn]
    let k : ℂ := 2 * π * Complex.I * n
    have hk : k ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hn)
    simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one]
    rw [integral_exp_mul_complex hk]
    have hpos : k * (↑(c / 2) : ℂ) = (↑(π * c * n) : ℂ) * Complex.I := by
      dsimp [k]
      push_cast
      ring
    have hneg : k * (↑(-(c / 2)) : ℂ) = (↑(-(π * c * n)) : ℂ) * Complex.I := by
      rw [Complex.ofReal_neg, mul_neg, hpos, Complex.ofReal_neg, neg_mul]
    rw [hpos, hneg]
    simp only [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      add_sub_add_left_eq_sub, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_sin]
    apply (div_eq_div_iff hk (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (Int.cast_ne_zero.mpr hn))).2
    dsimp [k]
    ring
