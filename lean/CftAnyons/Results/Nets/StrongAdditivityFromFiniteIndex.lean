/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.TwoCopyTransition

/-! # Strong additivity from finite two-interval index -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A diffeomorphism covariant net with unique vacuum, Haag duality, the spatial split property and
finite index for one pair of arcs is strongly additive.
`module: strong-additivity-from-finite-index.main` -/
theorem LocalMobiusNet.IsDiffeomorphismCovariant.isStronglyAdditive
    [TopologicalSpace.SeparableSpace H] {A : LocalMobiusNet H}
    (hA : A.IsDiffeomorphismCovariant) (hv : A.HasUniqueVacuum)
    (hHaag : A.toCircleNet.IsHaagDual) (hs : A.toCircleNet.HasSpatialSplit)
    (hi : A.toCircleNet.HasFiniteIndexPair) : A.toCircleNet.IsStronglyAdditive := by
  sorry

end CftAnyons
