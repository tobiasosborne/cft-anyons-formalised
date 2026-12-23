/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The commutant of the fixed points on the invariant vectors

Skeleton: statements only.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- Open. `module: fixed-point-commutant.main` -/
theorem commute_fixedPoints_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M : Set (H →L[ℂ] H))))
    (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G]
    (hG : ∀ u ∈ G, ∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ M)
    (hGΩ : ∀ u ∈ G, (u : H →L[ℂ] H) Ω = Ω)
    (j : K →ₗᵢ[ℂ] H) (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) (T : K →L[ℂ] K) :
    (∀ (S : K →L[ℂ] K), ∀ a ∈ M, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) →
      (∀ ξ, j (S ξ) = a (j ξ)) → Commute S T) ↔
    ∃ b ∈ M.commutant, (∀ u ∈ G, Commute b (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = b (j ξ) := by
  sorry

end CftAnyons
