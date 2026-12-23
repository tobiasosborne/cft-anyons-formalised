/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.Results.Nets.ChargedIsometries
import CftAnyons.Results.Nets.DualExpectation
import CftAnyons.Results.Nets.FixedPointCommutant
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.SpatialSplit
import CftAnyons.Results.Nets.TwoArcDualCircle

/-!
# Finite two-interval index of the net of fixed points

Skeleton: statements only.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- Open. `module: fixed-point-index.main` -/
theorem IsFixedPointNet.hasFiniteIndex {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty)
    (hB : B.toCircleNet.IsStronglyAdditive) {I₁ I₂ : ProperArc}
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (hi : HasFiniteIndex (A.toCircleNet.twoArcAlgebra I₁ I₂) (A.toCircleNet.twoArcDual I₁ I₂)) :
    HasFiniteIndex (B.toCircleNet.twoArcAlgebra I₁ I₂) (B.toCircleNet.twoArcDual I₁ I₂) := by
  sorry

end CftAnyons
