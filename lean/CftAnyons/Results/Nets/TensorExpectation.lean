/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex
public import CftAnyons.Defs.VonNeumannTensor
import CftAnyons.Results.Fermion.EvenExpectations
import CftAnyons.Results.Nets.TensorCommutation

/-! # Conditional expectations of tensor products

Isometries in the smaller algebra with orthogonal ranges that sum to one turn the expectation of `M`
into one of `M ⊗ B(K)`, which restricts to `M ⊗ P`. No slice maps are used.
-/

@[expose] public section

open scoped CftAnyons

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


/-- Let `E` be a normal conditional expectation of `M` onto `N`, and let `N` contain isometries with
orthogonal ranges that sum to `1`, indexed by a Hilbert basis of `K`. Then `E ⊗ id` is a normal
conditional expectation of `M ⊗ P` onto `N ⊗ P` for every von Neumann algebra `P` on `K`, and every
Pimsner-Popa constant of `E` is one of `E ⊗ id`. `module: tensor-expectation.right` -/
theorem IsNormalExpectation.exists_tensor_right {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {κ : Type*}
    (e : HilbertBasis κ ℂ K) (s : κ → H →L[ℂ] H) (hsN : ∀ k, s k ∈ N)
    (hs : Pairwise fun k l ↦ star (s k) * s l = 0) (hs₁ : ∀ k, star (s k) * s k = 1)
    (hsum : ∀ ξ, HasSum (fun k ↦ s k (star (s k) ξ)) ξ) (P : VonNeumannAlgebra K) :
    ∃ G : (H ⊗̂ K →L[ℂ] H ⊗̂ K) → (H ⊗̂ K →L[ℂ] H ⊗̂ K),
      IsNormalExpectation (vonNeumannTensor N P) (vonNeumannTensor M P) G ∧
      (∀ a ∈ M, ∀ b ∈ P, G (HilbertTensor.map a b) = HilbertTensor.map (E a) b) ∧
      ∀ c : ℝ, (∀ x ∈ M, 0 ≤ x → c • x ≤ E x) →
        ∀ x ∈ vonNeumannTensor M P, 0 ≤ x → c • x ≤ G x := by
  sorry

/-- The same with the expectation in the second factor. `module: tensor-expectation.left` -/
theorem IsNormalExpectation.exists_tensor_left {N M : VonNeumannAlgebra K}
    {E : (K →L[ℂ] K) → (K →L[ℂ] K)} (hE : IsNormalExpectation N M E) {ι : Type*}
    (e : HilbertBasis ι ℂ H) (s : ι → K →L[ℂ] K) (hsN : ∀ i, s i ∈ N)
    (hs : Pairwise fun i j ↦ star (s i) * s j = 0) (hs₁ : ∀ i, star (s i) * s i = 1)
    (hsum : ∀ ξ, HasSum (fun i ↦ s i (star (s i) ξ)) ξ) (P : VonNeumannAlgebra H) :
    ∃ G : (H ⊗̂ K →L[ℂ] H ⊗̂ K) → (H ⊗̂ K →L[ℂ] H ⊗̂ K),
      IsNormalExpectation (vonNeumannTensor P N) (vonNeumannTensor P M) G ∧
      (∀ a ∈ P, ∀ b ∈ M, G (HilbertTensor.map a b) = HilbertTensor.map a (E b)) ∧
      ∀ c : ℝ, (∀ x ∈ M, 0 ≤ x → c • x ≤ E x) →
        ∀ x ∈ vonNeumannTensor P M, 0 ≤ x → c • x ≤ G x := by
  sorry

/-- The tensor product of two normal conditional expectations is a normal conditional expectation,
and the Pimsner-Popa constants multiply, if each of the smaller algebras contains isometries with
orthogonal ranges that sum to `1`, indexed by a Hilbert basis of the other space.
`module: tensor-expectation.both` -/
theorem IsNormalExpectation.exists_tensor {N₁ M₁ : VonNeumannAlgebra H}
    {N₂ M₂ : VonNeumannAlgebra K} {E₁ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    {E₂ : (K →L[ℂ] K) → (K →L[ℂ] K)} (h₁ : IsNormalExpectation N₁ M₁ E₁)
    (h₂ : IsNormalExpectation N₂ M₂ E₂) {ι κ : Type*} (d : HilbertBasis ι ℂ H)
    (e : HilbertBasis κ ℂ K) (s : κ → H →L[ℂ] H) (t : ι → K →L[ℂ] K) (hsN : ∀ k, s k ∈ N₁)
    (htN : ∀ i, t i ∈ N₂) (hs : Pairwise fun k l ↦ star (s k) * s l = 0)
    (ht : Pairwise fun i j ↦ star (t i) * t j = 0) (hs₁ : ∀ k, star (s k) * s k = 1)
    (ht₁ : ∀ i, star (t i) * t i = 1) (hssum : ∀ ξ, HasSum (fun k ↦ s k (star (s k) ξ)) ξ)
    (htsum : ∀ η, HasSum (fun i ↦ t i (star (t i) η)) η) :
    ∃ G : (H ⊗̂ K →L[ℂ] H ⊗̂ K) → (H ⊗̂ K →L[ℂ] H ⊗̂ K),
      IsNormalExpectation (vonNeumannTensor N₁ N₂) (vonNeumannTensor M₁ M₂) G ∧
      (∀ a ∈ M₁, ∀ b ∈ M₂, G (HilbertTensor.map a b) = HilbertTensor.map (E₁ a) (E₂ b)) ∧
      ∀ c₁ c₂ : ℝ, 0 ≤ c₂ → (∀ x ∈ M₁, 0 ≤ x → c₁ • x ≤ E₁ x) →
        (∀ x ∈ M₂, 0 ≤ x → c₂ • x ≤ E₂ x) →
          ∀ x ∈ vonNeumannTensor M₁ M₂, 0 ≤ x → (c₁ * c₂) • x ≤ G x := by
  sorry

end CftAnyons
