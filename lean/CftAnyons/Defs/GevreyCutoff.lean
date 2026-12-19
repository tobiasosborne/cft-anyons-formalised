/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GevreyBump
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The Gevrey cutoff -/

@[expose] public section

namespace CftAnyons

/-- The Gevrey cutoff with exponent `s₀ > 1`. Its value at `x` is the oriented
integral of `t ↦ gevreyBump s₀ (1 + t) * gevreyBump s₀ (1 - t)` from `-1` to
`x`, divided by its integral from `-1` to `1`. The junk value for `s₀ ≤ 1`
is `0`; division also evaluates to `0` if its denominator vanishes.
`db: gevrey-cutoff` -/
noncomputable def gevreyCutoff (s₀ x : ℝ) : ℝ :=
  if 1 < s₀ then
    (∫ t in (-1 : ℝ)..x, gevreyBump s₀ (1 + t) * gevreyBump s₀ (1 - t)) /
      (∫ t in (-1 : ℝ)..1, gevreyBump s₀ (1 + t) * gevreyBump s₀ (1 - t))
  else 0

/-- The normalised integral defining the cutoff for `s₀ > 1`. -/
theorem gevreyCutoff_of_one_lt {s₀ : ℝ} (hs : 1 < s₀) (x : ℝ) :
    gevreyCutoff s₀ x =
      (∫ t in (-1 : ℝ)..x, gevreyBump s₀ (1 + t) * gevreyBump s₀ (1 - t)) /
        (∫ t in (-1 : ℝ)..1, gevreyBump s₀ (1 + t) * gevreyBump s₀ (1 - t)) := by
  simp [gevreyCutoff, hs]

/-- The cutoff takes its junk value for `s₀ ≤ 1`. -/
@[simp]
theorem gevreyCutoff_of_le_one {s₀ : ℝ} (hs : s₀ ≤ 1) (x : ℝ) : gevreyCutoff s₀ x = 0 := by
  simp [gevreyCutoff, not_lt.mpr hs]

end CftAnyons
