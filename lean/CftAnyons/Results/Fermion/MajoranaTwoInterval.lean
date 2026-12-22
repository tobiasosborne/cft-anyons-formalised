/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.Defs.UltralocalNet
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.StandardSubspaceNonzero
import CftAnyons.Results.Fermion.EvenExpectations
import CftAnyons.Results.Nets.MajoranaDuality
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SplitRotation

/-!
# The even part of the real free fermion has finite two-interval index

Let `I₁`, `I₂` be bounded arcs with disjoint closures, and let `I₃`, `I₄` be the two gaps between
them. The dual algebra of `I₁`, `I₂` is the commutant of the even algebras of the gaps. The
one-particle vectors of the union of the gaps form a standard subspace, and its real orthogonal
complement is the space of `I₁ ∪ I₂`, because only the end points are missing. So the expectation
of the abstract inclusion of even algebras applies, with the constant `1/4`. The constant is a
bound. No value of an index is claimed.

## Main results

- `CftAnyons.exists_isNormalExpectation_twoArcDual`: the expectation and its bound.
- `CftAnyons.hasFiniteTwoIntervalIndex_of_evenAlgebra_majoranaSpace`: the finite index.
-/

@[expose] public section

open ClosedSubmodule Set

namespace CftAnyons

/-- The closure of a bounded arc has at most two more points than the arc. -/
private theorem finite_closure_diff {I : ProperArc} (hI : I.IsBounded) :
    (closure (I : Set (OnePoint ℝ)) \ I).Finite := by
  obtain ⟨a, b, hab, rfl⟩ := hI.eq_ofIoo
  rw [ProperArc.coe_ofIoo, ProperArc.closure_image_coe_Ioo hab,
    ← image_sdiff OnePoint.coe_injective, Icc_sdiff_Ioo_same hab.le]
  exact (toFinite {a, b}).image _

/-- **The expectation of two arcs**: for a circle net whose arc algebras are the even algebras of
the localised one-particle vectors, the dual algebra of two bounded arcs with disjoint closures has
a normal conditional expectation onto the algebra of the two arcs, with the bound `1/4`.
`module: majorana-two-interval.bound` -/
theorem exists_isNormalExpectation_twoArcDual
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E ∧
        ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → (4⁻¹ : ℝ) • x ≤ E x := by
  obtain ⟨I₃, I₄, -, hG, h₃₄, hdual⟩ := exists_gaps_twoArcDual hc hj hA h₁ h₂ h₁₂
  have hne (K : ProperArc) : majoranaSpace (K : Set (OnePoint ℝ)) ≠ ⊥ := by
    have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := (ell2Basis ℕ).nontrivial
    obtain ⟨S, hS⟩ := exists_standardSubspace_majoranaSpace (S := (K : Set (OnePoint ℝ)))
      (K.isOpen.interior_eq.symm ▸ K.isConnected.nonempty) K.property.2.2
    exact hS ▸ S.toClosedSubmodule_ne_bot
  -- The complement of the two gaps is the closure of the two arcs.
  have hGc : ((I₃ : Set (OnePoint ℝ)) ∪ I₄)ᶜ = closure (I₁ : Set (OnePoint ℝ)) ∪ closure I₂ := by
    rw [← hG, compl_compl, closure_union]
  -- The space of the two gaps is standard.
  obtain ⟨S, hS⟩ := exists_standardSubspace_majoranaSpace
    (S := (I₃ : Set (OnePoint ℝ)) ∪ I₄)
    (I₃.isConnected.nonempty.mono (interior_maximal subset_union_left I₃.isOpen))
    (I₁.isConnected.nonempty.mono
      (interior_maximal (hGc ▸ subset_closure.trans subset_union_left) I₁.isOpen))
  -- Its orthogonal complement is the space of the two arcs, as only end points are missing.
  have hS' : (S.toClosedSubmoduleᗮ : ClosedSubmodule ℝ (lp (fun _ : ℕ ↦ ℂ) 2)) =
      majoranaSpace (I₁ : Set (OnePoint ℝ)) ⊔ majoranaSpace (I₂ : Set (OnePoint ℝ)) := by
    rw [hS, majoranaSpace_orthogonal (I₃.measurableSet_turns.union I₄.measurableSet_turns), hGc,
      ← majoranaSpace_union I₁.measurableSet_turns]
    refine le_antisymm (majoranaSpace_mono ?_) (majoranaSpace_mono ?_)
    · refine ((finite_closure_diff h₁).union (finite_closure_diff h₂)).subset ?_
      rintro x ⟨hx | hx, hx'⟩
      · exact .inl ⟨hx, fun h ↦ hx' (.inl h)⟩
      · exact .inr ⟨hx, fun h ↦ hx' (.inr h)⟩
    · rw [sdiff_eq_empty.mpr (union_subset_union subset_closure subset_closure)]
      exact finite_empty
  -- The spaces of the two gaps are orthogonal.
  have horth : ∀ f ∈ majoranaSpace (I₃ : Set (OnePoint ℝ)),
      ∀ g ∈ majoranaSpace (I₄ : Set (OnePoint ℝ)), (inner ℂ f g).re = 0 := by
    intro f hf g hg
    refine mem_orthogonal_iff_re.mp ?_ f hf
    rw [majoranaSpace_orthogonal I₃.measurableSet_turns]
    refine majoranaSpace_mono ?_ hg
    rw [sdiff_eq_empty.mpr (subset_compl_iff_disjoint_left.mpr
      (h₃₄.mono subset_closure subset_closure))]
    exact finite_empty
  -- The rotation that separates the two arcs.
  have hin : I₁.CompactlyInside I₂.compl := by
    change closure (I₁ : Set (OnePoint ℝ)) ⊆ (I₂.compl : Set (OnePoint ℝ))
    rw [ProperArc.coe_compl, interior_compl]
    exact subset_compl_iff_disjoint_right.mpr h₁₂
  obtain ⟨R, hR₂, hR₁, hR⟩ := exists_split_rotation hin
  rw [ProperArc.compl_compl] at hR₂
  refine exists_isNormalExpectation_evenAlgebra hc hj _ _ _ _ S
    (hS.trans (majoranaSpace_union I₃.measurableSet_turns)) hS' horth (hne I₁) (hne I₂) (hne I₃)
    (hne I₄) R (ell2Basis ℕ) (hR ℕ (ell2Basis ℕ)) hR₁ hR₂ ?_ ?_
  · rw [CircleNet.coe_twoArcAlgebra, hA, hA]
    rfl
  · ext x
    rw [SetLike.mem_coe, hdual, hA, hA, mem_centralizer_iff]
    exact ⟨fun h a ha ↦ ha.elim (fun ha ↦ (h.1 a ha).eq) fun ha ↦ (h.2 a ha).eq,
      fun h ↦ ⟨fun a ha ↦ h a (.inl ha), fun a ha ↦ h a (.inr ha)⟩⟩

/-- **Finite two-interval index**: a circle net whose arc algebras are the even algebras of the
localised one-particle vectors has finite two-interval index.
`module: majorana-two-interval.finite` -/
theorem hasFiniteTwoIntervalIndex_of_evenAlgebra_majoranaSpace
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    A.HasFiniteTwoIntervalIndex := by
  intro I₁ I₂ h₁ h₂ h₁₂
  obtain ⟨E, hE, hbound⟩ := exists_isNormalExpectation_twoArcDual hc hj hA h₁ h₂ h₁₂
  exact ⟨E, hE, 4⁻¹, by norm_num, hbound⟩

end CftAnyons
