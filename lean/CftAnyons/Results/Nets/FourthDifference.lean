/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fourier coefficients of a kernel that vanishes off the diagonal

Module `fourth-difference`. Let `s k` grow at most like `|k| ^ 3`, and let the bilinear form
`∑ₖ s k f̂(k) ĝ(a - k)` vanish for all real smooth periodic `f` and `g` with disjoint supports, `f`
near `0`. Then `s` is a polynomial of degree at most three, so its fourth differences vanish.
-/

public section

open scoped ContDiff

namespace CftAnyons

/-- A sequence of cubic growth whose bilinear form vanishes on functions with disjoint supports has
vanishing fourth differences. `module: fourth-difference.main` -/
theorem fourth_difference_eq_zero {s : ℤ → ℂ} {C : ℝ} (hs : ∀ k, ‖s k‖ ≤ C * (1 + |(k : ℝ)|) ^ 3)
    (a : ℤ)
    (h : ∀ (f g : ℝ → ℝ) (δ ε : ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ x, f (x + 1) = f x) → (∀ x, g (x + 1) = g x) → 0 < δ → δ < ε → ε < 1 / 2 →
      (∀ x, δ ≤ |x| → |x| ≤ 1 / 2 → f x = 0) → (∀ x, |x| ≤ ε → g x = 0) →
      ∑' k : ℤ, s k * (∫ x in (0 : ℝ)..1, (f x : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * k * x))) *
        (∫ x in (0 : ℝ)..1, (g x : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (a - k : ℤ) * x))) = 0) (m : ℤ) :
    s (m + 4) - 4 * s (m + 3) + 6 * s (m + 2) - 4 * s (m + 1) + s m = 0 := by
  sorry

end CftAnyons
