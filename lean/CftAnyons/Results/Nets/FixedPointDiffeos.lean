/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
import CftAnyons.Results.Nets.FixedArcImplementers

/-!
# Diffeomorphism covariance of the net of fixed points

Skeleton: statements only.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- Open. `module: fixed-point-diffeos.phase` -/
theorem LocalMobiusNet.IsSymmetryGroup.commute_implementer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))}
    [Finite G] (hG : A.IsSymmetryGroup G)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A.toCircleNet circleDiffeoGroup U) (hc : IsProjectivelyContinuous U)
    (hz : ∀ u ∈ G, ∀ g, ∃ z : ℂ, ‖z‖ = 1 ∧
      (u : H →L[ℂ] H) * (U g : H →L[ℂ] H) = z • ((U g : H →L[ℂ] H) * (u : H →L[ℂ] H)))
    {u : unitary (H →L[ℂ] H)} (hu : u ∈ G) (g : circleDiffeoGroup) :
    Commute (u : H →L[ℂ] H) (U g : H →L[ℂ] H) := by
  sorry

/-- Open. `module: fixed-point-diffeos.covariant` -/
theorem IsFixedPointNet.isDiffeomorphismCovariant {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [Finite G] (hG : A.IsSymmetryGroup G)
    (h : IsFixedPointNet A G j B) (hA : A.IsDiffeomorphismCovariantWith G) :
    B.IsDiffeomorphismCovariant := by
  sorry

end CftAnyons
