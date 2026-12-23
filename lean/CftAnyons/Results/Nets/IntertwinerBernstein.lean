/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Cantor–Bernstein for isometries that intertwine operators

Skeleton: statements only.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- Open. `module: intertwiner-bernstein.main` -/
theorem exists_linearIsometryEquiv_of_isometries {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H →ₗᵢ[ℂ] K) (W : K →ₗᵢ[ℂ] H) :
    ∃ T : H ≃ₗᵢ[ℂ] K, ∀ (a : H →L[ℂ] H) (b : K →L[ℂ] K),
      (∀ ξ, V (a ξ) = b (V ξ)) → (∀ ξ, V (star a ξ) = star b (V ξ)) →
      (∀ η, W (b η) = a (W η)) → (∀ η, W (star b η) = star a (W η)) →
      ∀ ξ, T (a ξ) = b (T ξ) := by
  sorry

end CftAnyons
