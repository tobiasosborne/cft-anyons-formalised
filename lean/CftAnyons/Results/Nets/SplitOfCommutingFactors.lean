/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Two commuting factors with a normal product functional are spatially split -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `M` and `N` be commuting factors and `Ω` a vector that is cyclic for both, for both commutants
and for the common commutant. If `⟪Ω, a b Ω⟫` is given by two square-integrable functions with values
in `H ⊗̂ H`, on which `a ⊗ b` acts pointwise, then a unitary carries all `a b` to `a ⊗ b`.
`module: split-of-commuting-factors.main` -/
theorem exists_equiv_tensor_of_factors {M N : VonNeumannAlgebra H} {Ω : H}
    (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • 1)
    (hN : ∀ z ∈ N, z ∈ N.commutant → ∃ c : ℂ, z = c • 1)
    (hΩM : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M : Set (H →L[ℂ] H))))
    (hΩN : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (N : Set (H →L[ℂ] H))))
    (hΩM' : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M.commutant : Set (H →L[ℂ] H))))
    (hΩN' : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (N.commutant : Set (H →L[ℂ] H))))
    (hΩMN : Dense ((fun T : H →L[ℂ] H ↦ T Ω) ''
      ((M.commutant : Set (H →L[ℂ] H)) ∩ (N.commutant : Set (H →L[ℂ] H)))))
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (χ₁ χ₂ : Lp (H ⊗̂ H) 2 μ)
    (hχ : ∀ a ∈ M, ∀ b ∈ N, inner ℂ Ω (a (b Ω)) =
      inner ℂ χ₁ ((HilbertTensor.map a b).compLpL 2 μ χ₂) +
        inner ℂ χ₂ ((HilbertTensor.map a b).compLpL 2 μ χ₁)) :
    ∃ W : H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ a ∈ M, ∀ b ∈ N,
      W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b := by
  sorry

end CftAnyons
