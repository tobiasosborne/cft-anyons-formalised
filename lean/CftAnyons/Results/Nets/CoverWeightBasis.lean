/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusSector
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.Defs.CoverWeightBasis

/-!
# Weight spaces of rotations that are diagonal in a Hilbert basis

Let the rotations of a representation of the covering group of the Möbius group be diagonal in a
Hilbert basis with real energies. If the partition function of the energies is finite at every
positive parameter, then the representation has trace-class heat. The weight space of a real number
is not zero if and only if the number is one of the energies.

The two results are those of `CftAnyons.Defs.CoverWeightBasis`, with the basis and the energies as
explicit arguments.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

open mobiusCover

variable {κ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {V : mobiusCover →* unitary (K →L[ℂ] K)} (b : HilbertBasis κ ℂ K) (E : κ → ℝ)

/-- If the rotations are diagonal in a Hilbert basis and the partition function of the energies is
finite, then the representation has trace-class heat. -/
theorem hasTraceClassHeat_of_basis
    (hV : ∀ x k, (V (rot x) : K →L[ℂ] K) (b k) =
      Complex.exp (2 * Real.pi * E k * x * Complex.I) • b k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k ↦ Real.exp (-(t * E k))) : HasTraceClassHeat V :=
  hasTraceClassHeat_of_hilbertBasis hV hs

/-- If the rotations are diagonal in a Hilbert basis, then the weight space of `a` is not zero if
and only if `a` is one of the energies. -/
theorem coverWeightSpace_ne_bot_iff_of_basis
    (hV : ∀ x k, (V (rot x) : K →L[ℂ] K) (b k) =
      Complex.exp (2 * Real.pi * E k * x * Complex.I) • b k)
    (a : ℝ) : coverWeightSpace V a ≠ ⊥ ↔ ∃ k, E k = a :=
  coverWeightSpace_ne_bot_iff hV

end CftAnyons
