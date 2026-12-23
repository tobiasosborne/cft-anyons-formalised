/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DisjointRepresentations
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoIntervalIndex

/-! # Finite two-interval index bounds the number of disjoint transportable endomorphisms -/

@[expose] public section

open Set

namespace CftAnyons
namespace CircleNet

/-- Irreducible representations of the line restriction that are not unitarily equivalent are
disjoint. `module: disjoint-endomorphism-bound.of_irreducible` -/
theorem areDisjoint_of_irreducible {H K₁ K₂ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {A : CircleNet H} {π₁ : (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)} {π₂ : (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)}
    (h₁ : A.IsLocallyNormalRep {J | J.IsBounded} π₁)
    (h₂ : A.IsLocallyNormalRep {J | J.IsBounded} π₂)
    (hirr₁ : ∀ T : K₁ →L[ℂ] K₁, (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J,
      Commute T (π₁ a)) → ∃ z : ℂ, T = z • 1)
    (hirr₂ : ∀ T : K₂ →L[ℂ] K₂, (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J,
      Commute T (π₂ a)) → ∃ z : ℂ, T = z • 1)
    (hne : ¬∃ V : K₁ ≃ₗᵢ[ℂ] K₂, ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ∀ ξ,
      V (π₁ a ξ) = π₂ a (V ξ)) : A.AreDisjoint π₁ π₂ := by
  sorry

/-- **One pair of arcs bounds the number of disjoint transportable endomorphisms.** Let the net be
rotation covariant, Haag dual, strongly additive and split on a separable space. If for one pair of
bounded arcs with disjoint closures a normal conditional expectation `E` of the dual algebra onto
the algebra of the two arcs satisfies `c x ≤ E x` for `x ≥ 0`, with `c > 0`, then a family of
pairwise disjoint transportable endomorphisms is finite and has at most `1 / c` members. They may be
reducible, with infinite multiplicity. `module: disjoint-endomorphism-bound.main` -/
theorem finite_and_card_mul_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty) {I₁ I₂ : ProperArc}
    (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → c • x ≤ E x) {ι : Type*}
    {ρ : ι → (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : ∀ i, A.IsTransportable (ρ i))
    (hd : Pairwise fun i j ↦ A.AreDisjoint (ρ i) (ρ j)) : Finite ι ∧ Nat.card ι * c ≤ 1 := by
  sorry

end CircleNet
end CftAnyons
