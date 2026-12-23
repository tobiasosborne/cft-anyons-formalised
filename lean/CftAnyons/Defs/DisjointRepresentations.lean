/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalisedEndomorphism

/-! # Disjoint representations of the line restriction of a circle net

Two maps of the observables on the bounded arcs are disjoint if no bounded operator except zero
intertwines them. For irreducible representations on nonzero spaces this means that they are not unitarily equivalent.
For reducible ones it is stronger: no part of one is equivalent to a part of the other. -/

@[expose] public section

namespace CftAnyons
namespace CircleNet

variable {H K₁ K₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]

/-- `π₁` and `π₂` are disjoint on the line restriction of `A`: a bounded operator `T` with
`T π₁(a) = π₂(a) T` for every observable `a` of every bounded arc is zero. It is meant for locally
normal representations of the bounded arcs, in particular for localised endomorphisms.
`db: disjoint-representations` -/
def AreDisjoint (A : CircleNet H) (π₁ : (H →L[ℂ] H) → (K₁ →L[ℂ] K₁))
    (π₂ : (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)) : Prop :=
  ∀ T : K₁ →L[ℂ] K₂,
    (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, T ∘L π₁ a = π₂ a ∘L T) → T = 0

/-- On a nonzero space no map is disjoint from itself. `db: disjoint-representations` -/
theorem not_areDisjoint_self [Nontrivial K₁] (A : CircleNet H)
    (π : (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)) : ¬A.AreDisjoint π π := fun h ↦
  one_ne_zero (h 1 fun _ _ _ _ ↦ rfl)

/-- Disjointness of locally normal representations is symmetric.
`db: disjoint-representations` -/
theorem AreDisjoint.symm [CompleteSpace K₁] [CompleteSpace K₂] {A : CircleNet H}
    {π₁ : (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)} {π₂ : (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)}
    (h : A.AreDisjoint π₁ π₂) (h₁ : A.IsLocallyNormalRep {J | J.IsBounded} π₁)
    (h₂ : A.IsLocallyNormalRep {J | J.IsBounded} π₂) : A.AreDisjoint π₂ π₁ := by
  intro T hT
  have h₀ : ContinuousLinearMap.adjoint T = 0 := h _ fun J hJ a ha ↦ by
    have := congrArg ContinuousLinearMap.adjoint (hT J hJ _ (star_mem ha))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, h₁.map_star J hJ a ha,
      h₂.map_star J hJ a ha, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint] at this
    exact this.symm
  simpa using congrArg ContinuousLinearMap.adjoint h₀

end CircleNet
end CftAnyons
