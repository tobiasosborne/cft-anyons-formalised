/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.SplitProperty
import CftAnyons.Results.Nets.OrthogonalTranslates
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.SplitArcAlgebras

/-!
# Isometries with orthogonal translates in every arc algebra

Skeleton: statements only.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- Open. `module: charged-isometries.exists` -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_charged_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))}
    [TopologicalSpace.SeparableSpace H]
    [Finite G] (hG : A.IsSymmetryGroup G) (hs : A.toCircleNet.HasSplitProperty) (I : ProperArc) :
    ∃ ψ ∈ A.algebras I, star ψ * ψ = 1 ∧ ∀ u ∈ G, u ≠ 1 →
      star ψ * ((u : H →L[ℂ] H) * ψ * star (u : H →L[ℂ] H)) = 0 := by
  sorry

/-- Open. `module: charged-isometries.absorb` -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_isometry_to_fixed {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    [TopologicalSpace.SeparableSpace H] [Finite G] (hG : A.IsSymmetryGroup G)
    (hs : A.toCircleNet.HasSplitProperty)
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) (I : ProperArc) :
    ∃ S : H →ₗᵢ[ℂ] K, ∀ b ∈ (A.algebras I).commutant, (∀ u ∈ G, Commute b (u : H →L[ℂ] H)) →
      ∀ ξ, j (S (b ξ)) = b (j (S ξ)) := by
  sorry

/-- Open. `module: charged-isometries.independent` -/
theorem LocalMobiusNet.IsSymmetryGroup.linearIndependent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))}
    [TopologicalSpace.SeparableSpace H]
    [Finite G] (hG : A.IsSymmetryGroup G) (hs : A.toCircleNet.HasSplitProperty) :
    LinearIndependent ℂ fun u : G ↦ ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  sorry

end CftAnyons
