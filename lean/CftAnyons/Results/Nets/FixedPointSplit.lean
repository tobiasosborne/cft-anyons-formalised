/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.SplitProperty
import CftAnyons.Results.Nets.ChargedIsometries
import CftAnyons.Results.Nets.FixedPointNetExists
import CftAnyons.Results.Nets.IntertwinerBernstein
import CftAnyons.Results.Nets.SpatialSplit

/-!
# The split property of the net of fixed points

Skeleton: statements only.
-/

@[expose] public section

open Set

universe w

namespace CftAnyons

/-- Open. `module: fixed-point-split.main` -/
theorem IsFixedPointNet.hasSplitProperty {H K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty) :
    B.toCircleNet.HasSplitProperty := by
  sorry

end CftAnyons
