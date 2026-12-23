/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Two bounded holomorphic functions that agree on the real line

Functions on the strips above and below the real line with the same boundary values there are one
holomorphic function. Its value at `0` is an average over the two outer lines. -/

@[expose] public section

namespace CftAnyons

/-- If a bounded holomorphic function on the strip `0 < Im z < π / 2` and one on the strip
`-π / 2 < Im z < 0` have the same boundary values on the real line, then the common value at `0` is
the average of the values on the two outer lines with the weight `1 / (2 π cosh t)`.
`module: two-sided-strip.average` -/
theorem eq_integral_of_eq_on_real {F G : ℂ → ℂ} {C : ℝ}
    (hF : DiffContOnCl ℂ F {z | 0 < z.im ∧ z.im < Real.pi / 2})
    (hG : DiffContOnCl ℂ G {z | -(Real.pi / 2) < z.im ∧ z.im < 0})
    (hFC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ Real.pi / 2 → ‖F z‖ ≤ C)
    (hGC : ∀ z : ℂ, -(Real.pi / 2) ≤ z.im → z.im ≤ 0 → ‖G z‖ ≤ C)
    (h : ∀ t : ℝ, F t = G t) :
    F 0 = ∫ t : ℝ, ((2 * Real.pi * Real.cosh t)⁻¹ : ℝ) •
      (F (t + (Real.pi / 2 : ℝ) * Complex.I) + G (t - (Real.pi / 2 : ℝ) * Complex.I)) := by
  sorry

/-- A bounded holomorphic function on the upper half-plane with real boundary values is constant.
`module: two-sided-strip.constant` -/
theorem eq_of_im_eq_zero_on_real {f : ℂ → ℂ} {C : ℝ}
    (hf : DiffContOnCl ℂ f {z | 0 < z.im}) (hC : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C)
    (h : ∀ t : ℝ, (f t).im = 0) (z : ℂ) (hz : 0 ≤ z.im) : f z = f 0 := by
  sorry

end CftAnyons
