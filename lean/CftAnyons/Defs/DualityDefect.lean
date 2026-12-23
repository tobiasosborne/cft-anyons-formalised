/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EquivalentNetRepresentations

/-!
# Violation of Haag duality by a representation

The represented algebra of an arc commutes with the represented algebra of the complementary arc. A
representation has a duality defect at the arc if some further operator commutes with the latter.
-/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons.CircleNet

variable {H K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {A : CircleNet H} {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
  {π' : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')} {I : ProperArc}

/-- The family `π` violates Haag duality at the arc `I`: some operator commutes with the represented
algebra of the complementary arc and does not lie in the represented algebra of `I`.
`db: duality-defect` -/
def HasDualityDefect (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (I : ProperArc) : Prop :=
  ∃ x : K →L[ℂ] K, (∀ a ∈ A.algebras I.compl, Commute x (π I.compl a)) ∧
    ∀ a ∈ A.algebras I, x ≠ π I a

/-- The vacuum representation of a Haag dual net has no duality defect. `db: duality-defect` -/
theorem IsHaagDual.not_hasDualityDefect (hA : A.IsHaagDual) (I : ProperArc) :
    ¬A.HasDualityDefect (fun _ a ↦ a) I := by
  rintro ⟨x, hx, hne⟩
  refine hne x ?_ rfl
  rw [← I.compl_compl, hA I.compl]
  exact VonNeumannAlgebra.mem_commutant_iff.2 fun a ha ↦ (hx a ha).symm

/-- A duality defect passes to an equivalent representation. `db: duality-defect` -/
theorem HasDualityDefect.congr (h : A.HasDualityDefect π I) (he : A.AreEquivalent π π') :
    A.HasDualityDefect π' I := by
  obtain ⟨x, hx, hne⟩ := h
  obtain ⟨V, hV⟩ := he
  have key (J : ProperArc) (a : H →L[ℂ] H) (ha : a ∈ A.algebras J) :
      V.conjStarAlgEquiv (π J a) = π' J a := by
    ext ξ
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hV J a ha, V.apply_symm_apply]
  refine ⟨V.conjStarAlgEquiv x, fun a ha ↦ ?_, fun a ha h ↦ hne a ha ?_⟩
  · rw [← key _ a ha]
    exact (hx a ha).map V.conjStarAlgEquiv
  · rw [← key _ a ha] at h
    exact V.conjStarAlgEquiv.injective h

end CftAnyons.CircleNet
