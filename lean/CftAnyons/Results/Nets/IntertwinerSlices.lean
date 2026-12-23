/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DisjointRepresentations
public import CftAnyons.Defs.TwoCopyTransition
public import CftAnyons.Defs.TwoIntervalIndex

/-! # Intertwiners in the algebra of two arcs -/

@[expose] public section

open Set

namespace CftAnyons
namespace CircleNet

/-- An operator that intertwines two locally normal representations of the algebra of an arc `J` on
smaller arcs whose algebras generate it intertwines them on `J`.
`module: intertwiner-slices.extend` -/
theorem IsLocallyNormalRep.intertwines_of_generating {H K₁ K₂ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {A : CircleNet H} {J : ProperArc} {π₁ : (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)}
    {π₂ : (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)} (h₁ : A.IsLocallyNormalRep {J} π₁)
    (h₂ : A.IsLocallyNormalRep {J} π₂) {G : Set ProperArc} (hG : ∀ K ∈ G, K ≤ J)
    (hgen : (A.algebras J : Set (H →L[ℂ] H)) =
      centralizer (centralizer (⋃ K ∈ G, (A.algebras K : Set (H →L[ℂ] H)))))
    {T : K₁ →L[ℂ] K₂} (hT : ∀ K ∈ G, ∀ a ∈ A.algebras K, T ∘L π₁ a = π₂ a ∘L T) :
    ∀ a ∈ A.algebras J, T ∘L π₁ a = π₂ a ∘L T := by
  sorry

/-- Let `ρ` and `σ` be disjoint and localised in `I₁`. An operator in the algebra of `I₁` and `I₂`
that intertwines `ρ` and `σ` on the algebra of `I₁` is zero.
`module: intertwiner-slices.vanish` -/
theorem AreDisjoint.eq_zero_of_mem_twoArcAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} (hadd : A.IsStronglyAdditive)
    (hs : A.HasSpatialSplit) {I₁ I₂ : ProperArc}
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : A.IsLocalisedIn ρ I₁) (hσ : A.IsLocalisedIn σ I₁)
    (hd : A.AreDisjoint ρ σ) {T : H →L[ℂ] H} (hT : T ∈ A.twoArcAlgebra I₁ I₂)
    (hTi : ∀ a ∈ A.algebras I₁, T * ρ a = σ a * T) : T = 0 := by
  sorry

end CircleNet
end CftAnyons
