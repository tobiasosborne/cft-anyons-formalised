/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Vector states in two representations of a monoid with involution

If a vector `χ` of a second representation is a limit of images of `η` under intertwiners, then the
function `s ↦ ⟪χ, σ s χ⟫` also comes from a vector of the first representation. Two representations
that embed isometrically into each other are unitarily equivalent. -/

@[expose] public section

namespace CftAnyons

variable {S K L : Type*} [Monoid S] [StarMul S]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- A vector state of one representation is a vector state of another one if its vector is a limit
of images of one vector under bounded intertwiners. `module: vector-state-transport.vector` -/
theorem exists_inner_apply_eq_of_mem_closure (ρ : S →⋆* (K →L[ℂ] K)) (σ : S →⋆* (L →L[ℂ] L))
    {η : K} {χ : L}
    (h : χ ∈ closure {y | ∃ C : K →L[ℂ] L, (∀ s, C ∘L ρ s = σ s ∘L C) ∧ C η = y}) :
    ∃ ξ : K, ∀ s, inner ℂ ξ (ρ s ξ) = inner ℂ χ (σ s χ) := by
  sorry

/-- Two representations that embed isometrically into each other are unitarily equivalent.
`module: vector-state-transport.equivalence` -/
theorem exists_equiv_of_isometries (ρ : S →⋆* (K →L[ℂ] K)) (σ : S →⋆* (L →L[ℂ] L))
    (V : K →ₗᵢ[ℂ] L) (hV : ∀ s x, V (ρ s x) = σ s (V x))
    (V' : L →ₗᵢ[ℂ] K) (hV' : ∀ s y, V' (σ s y) = ρ s (V' y)) :
    ∃ W : K ≃ₗᵢ[ℂ] L, ∀ s x, W (ρ s x) = σ s (W x) := by
  sorry

end CftAnyons
