/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The imaginary parts of the complex sine and tangent

The sine maps the half strip `|Re z| < π / 2`, `0 < Im z` into the upper half-plane, and
`z ↦ tan (z / 2)` maps the half strip `|Re z| < π`, `0 < Im z` into it.

## Main results

* `Complex.im_sin`: the imaginary part of the sine.
* `Complex.im_sin_pos`, `Complex.im_tan_half_pos`: the positivity.
* `Complex.cos_half_ne_zero`: `tan (z / 2)` has no pole for `|Re z| < π`.
-/

public section

namespace Complex

/-- The imaginary part of the sine. -/
theorem im_sin (z : ℂ) : (sin z).im = Real.cos z.re * Real.sinh z.im := by
  rw [sin_eq z]
  simp [← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh]

/-- The sine maps the half strip `|Re z| < π / 2`, `0 < Im z` into the upper half-plane. -/
theorem im_sin_pos {z : ℂ} (hz : |z.re| < Real.pi / 2) (hz' : 0 < z.im) : 0 < (sin z).im := by
  rw [im_sin]
  exact mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.1 hz)) (Real.sinh_pos_iff.2 hz')

/-- The function `cos (z / 2)` has no zero in the strip `|Re z| < π`. -/
theorem cos_half_ne_zero {z : ℂ} (hz : |z.re| < Real.pi) : cos (z / 2) ≠ 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  have hre : (z / 2).re = z.re / 2 := by simp
  have hcos : 0 < Real.cos (z / 2).re :=
    Real.cos_pos_of_mem_Ioo ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
  have e : (cos (z / 2)).re = Real.cos (z / 2).re * Real.cosh (z / 2).im := by
    rw [cos_eq (z / 2)]
    simp only [← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh, sub_re, mul_re, mul_im,
      ofReal_re, ofReal_im, I_re, I_im]
    ring
  intro h
  rw [h, zero_re] at e
  exact (mul_pos hcos (Real.cosh_pos _)).ne e

/-- The function `tan (z / 2)` maps the half strip `|Re z| < π`, `0 < Im z` into the upper
half-plane. -/
theorem im_tan_half_pos {z : ℂ} (hz : |z.re| < Real.pi) (hz' : 0 < z.im) :
    0 < (tan (z / 2)).im := by
  have him : (z / 2).im = z.im / 2 := by simp
  have e : (sin (z / 2)).im * (cos (z / 2)).re - (sin (z / 2)).re * (cos (z / 2)).im =
      Real.sinh (z / 2).im * Real.cosh (z / 2).im := by
    rw [cos_eq (z / 2), sin_eq (z / 2)]
    simp only [← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh, add_re, sub_re, add_im,
      sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination (Real.sinh (z / 2).im * Real.cosh (z / 2).im) *
      Real.sin_sq_add_cos_sq (z / 2).re
  rw [tan_eq_sin_div_cos, div_im, ← sub_div, e]
  exact div_pos (mul_pos (Real.sinh_pos_iff.2 (by rw [him]; linarith)) (Real.cosh_pos _))
    (normSq_pos.2 (cos_half_ne_zero hz))

end Complex
