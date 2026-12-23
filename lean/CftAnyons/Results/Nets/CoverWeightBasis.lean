/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusCover
public import CftAnyons.Defs.MobiusSector
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Weight spaces of rotations that are diagonal in a Hilbert basis

Skeleton: the statements of `cover-weight-basis` with `sorry`, on a branch only.
-/

@[expose] public section

open ContinuousLinearMap

universe u v w

namespace CftAnyons

open mobiusCover

/-- `cover-weight-basis.heat`. -/
theorem hasTraceClassHeat_of_basis {κ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : mobiusCover →* unitary (K →L[ℂ] K)} (b : HilbertBasis κ ℂ K) (E : κ → ℝ)
    (hV : ∀ x k, (V (rot x) : K →L[ℂ] K) (b k) = Complex.exp (2 * Real.pi * E k * x * Complex.I) • b k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k ↦ Real.exp (-(t * E k))) : HasTraceClassHeat V := by
  sorry

/-- `cover-weight-basis.weights`. -/
theorem coverWeightSpace_ne_bot_iff_of_basis {κ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : mobiusCover →* unitary (K →L[ℂ] K)} (b : HilbertBasis κ ℂ K) (E : κ → ℝ)
    (hV : ∀ x k, (V (rot x) : K →L[ℂ] K) (b k) = Complex.exp (2 * Real.pi * E k * x * Complex.I) • b k)
    (a : ℝ) : coverWeightSpace V a ≠ ⊥ ↔ ∃ k, E k = a := by
  sorry

end CftAnyons
