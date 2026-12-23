/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoCopyTransition

/-! # The split property from trace-class heat

For a local Möbius covariant net whose vacuum is the only invariant vector up to scalars, trace-class
heat of the rotations gives the split property. The proof uses neither modular theory nor Haag
duality. -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A local Möbius covariant net with a unique vacuum and trace-class rotation heat has the split
property. `module: split-from-trace-class.main` -/
theorem LocalMobiusNet.hasSplitProperty_of_heat (A : LocalMobiusNet H) (hA : A.HasUniqueVacuum)
    (hh : HasTraceClassRotationHeat A.U) : A.toCircleNet.HasSplitProperty := by
  sorry

/-- A local Möbius covariant net with a unique vacuum and trace-class rotation heat is spatially
split. Strong additivity and Haag duality are not assumed. `module: split-from-trace-class.spatial` -/
theorem LocalMobiusNet.hasSpatialSplit_of_heat (A : LocalMobiusNet H) (hA : A.HasUniqueVacuum)
    (hh : HasTraceClassRotationHeat A.U) : A.toCircleNet.HasSpatialSplit := by
  sorry

end CftAnyons
