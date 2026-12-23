/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet

/-!
# Unitarily equivalent representations of a net on the circle

One unitary has to intertwine the representations of the algebras of all proper arcs.
-/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons.CircleNet

variable {H K₁ K₂ K₃ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
  [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃]
  {A : CircleNet H} {π₁ : ProperArc → (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)}
  {π₂ : ProperArc → (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)} {π₃ : ProperArc → (H →L[ℂ] H) → (K₃ →L[ℂ] K₃)}

/-- Two families of maps, one for every proper arc, are unitarily equivalent as representations of
the net `A`: one unitary intertwines them on the algebras of all proper arcs.
`db: equivalent-net-representations` -/
def AreEquivalent (A : CircleNet H) (π₁ : ProperArc → (H →L[ℂ] H) → (K₁ →L[ℂ] K₁))
    (π₂ : ProperArc → (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)) : Prop :=
  ∃ V : K₁ ≃ₗᵢ[ℂ] K₂, ∀ I : ProperArc, ∀ a ∈ A.algebras I, ∀ ξ, V (π₁ I a ξ) = π₂ I a (V ξ)

/-- A family is equivalent to itself. `db: equivalent-net-representations` -/
theorem AreEquivalent.refl (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)) :
    A.AreEquivalent π π :=
  ⟨.refl ℂ K₁, fun _ _ _ _ ↦ rfl⟩

/-- Equivalence is symmetric. `db: equivalent-net-representations` -/
theorem AreEquivalent.symm (h : A.AreEquivalent π₁ π₂) : A.AreEquivalent π₂ π₁ := by
  obtain ⟨V, hV⟩ := h
  exact ⟨V.symm, fun I a ha ξ ↦ by rw [V.symm_apply_eq, hV I a ha, V.apply_symm_apply]⟩

/-- Equivalence is transitive. `db: equivalent-net-representations` -/
theorem AreEquivalent.trans (h : A.AreEquivalent π₁ π₂) (h' : A.AreEquivalent π₂ π₃) :
    A.AreEquivalent π₁ π₃ := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨W, hW⟩ := h'
  exact ⟨V.trans W, fun I a ha ξ ↦ by
    rw [LinearIsometryEquiv.trans_apply, hV I a ha, hW I a ha, LinearIsometryEquiv.trans_apply]⟩

end CftAnyons.CircleNet
