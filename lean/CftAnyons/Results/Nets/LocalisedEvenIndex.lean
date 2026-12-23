/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FermionicLocalisation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.StandardSubspaceNonzero
import CftAnyons.Results.Fermion.EvenExpectations
import CftAnyons.Results.Fermion.EvenSplit
import CftAnyons.Results.Nets.LocalisedEvenDuality

/-!
# Split property and two-interval index of the even algebras of a fermionic standard localisation

Let `V` be a fermionic standard localisation of `h ≠ 0` on the circle, `(c, Ω)` a Fock
representation of `h`, `j` an even part and `A` a net on the circle whose algebra of an arc `I` is
the even algebra of `V I`. Suppose that for every arc `J` compactly inside an arc `I` there is a
real rotation of `h` onto `h ⊕ h` that separates `V J` from the space of the complementary arc of
`I` and has a finite Hilbert–Schmidt defect in one given Hilbert basis.

* `CftAnyons.IsFermionicLocalisation.hasSplitProperty`: `A` has the split property. The rotation
  gives a type I factor between the even algebra of `V J` and the commutant of the algebra of the
  complementary arc of `I`, which is the algebra of `I` by Haag duality.
* `CftAnyons.IsFermionicLocalisation.exists_isNormalExpectation_twoArcDual`: if Möbius maps act on
  `V` by unitaries, there is a normal conditional expectation of the dual algebra of two bounded
  arcs with disjoint closures onto the algebra of the two arcs, with the bound `1/4`. The two gaps
  and the two arcs have complementary spaces, since only end points are missing. The constant is a
  bound and no value of an index.
-/

@[expose] public section

open OnePoint Set
open scoped ClosedSubmodule

universe u

namespace CftAnyons

/-- The space of a proper arc is not zero. -/
private theorem arc_ne_bot {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] [Nontrivial h] {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}
    (hV : IsFermionicLocalisation V) (I : ProperArc) : V I ≠ ⊥ := by
  obtain ⟨S, hS⟩ := hV.exists_standardSubspace_arc I
  exact hS ▸ S.toClosedSubmodule_ne_bot

/-- The spaces of two disjoint arcs are orthogonal for the real part of the inner product. -/
private theorem re_inner_eq_zero_of_disjoint {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}
    (hV : IsFermionicLocalisation V) {I J : ProperArc}
    (hIJ : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ))) :
    ∀ f ∈ V I, ∀ g ∈ V J, (inner ℂ f g).re = 0 := by
  intro f hf g hg
  refine ClosedSubmodule.mem_orthogonal_iff_re.mp ?_ f hf
  rw [hV.orthogonal I.measurableSet_turns]
  exact hV.mono_of_subset hIJ.subset_compl_left hg

/-- **The split property** of the even algebras of a fermionic standard localisation with separating
rotations. `module: localised-even-index.split` -/
theorem IsFermionicLocalisation.hasSplitProperty
    {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}
    {F H : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    [Nontrivial h] (hV : IsFermionicLocalisation V) {κ : Type*} (e : HilbertBasis κ ℂ h)
    (hR : ∀ I J : ProperArc, J.CompactlyInside I → ∃ R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h),
      (∀ x ∈ V I.compl, R x = WithLp.toLp 2 (x, 0)) ∧ (∀ x ∈ V J, R x = WithLp.toLp 2 (0, x)) ∧
      Summable fun k ↦ ‖R (e k) + Complex.I • R (Complex.I • e k)‖ ^ 2)
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I)) : A.HasSplitProperty := by
  intro J I hJI
  -- A unit vector localised in the complement of `J`.
  obtain ⟨g₀, hg₀, hg₀J⟩ : ∃ g₀ : h, ‖g₀‖ = 1 ∧ g₀ ∈ V J.compl := by
    obtain ⟨x, hx, hx₀⟩ : ∃ x ∈ V J.compl, x ≠ 0 := by
      by_contra! hzero
      exact arc_ne_bot hV J.compl
        (eq_bot_iff.mpr fun x hx ↦ ClosedSubmodule.mem_bot.mpr (hzero x hx))
    refine ⟨‖x‖⁻¹ • x, ?_, (V J.compl).smul_mem _ hx⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  obtain ⟨R, hRI, hRJ, hRe⟩ := hR I J hJI
  obtain ⟨N, hN, hJN, hNI⟩ := exists_isTypeIFactor_evenAlgebra hc hj R e hRe hRJ hRI hg₀
    fun f hf ↦ re_inner_eq_zero_of_disjoint hV J.disjoint_compl f hf g₀ hg₀J
  -- By Haag duality the commutant of the algebra of the complement of `I` is the algebra of `I`.
  have hdual := hV.isHaagDual hc hj hA I.compl
  rw [ProperArc.compl_compl, hA I.compl] at hdual
  exact ⟨N, hN, (hA J).trans_le hJN, hNI.trans_eq hdual.symm⟩

/-- Let `I₃` and `I₄` be the gaps between the arcs `I₁` and `I₂`. The real orthogonal complement of
the space of the gaps is generated by the spaces of the two arcs, as only end points are missing. -/
private theorem orthogonal_gaps {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h} (hV : IsFermionicLocalisation V)
    {I₁ I₂ I₃ I₄ : ProperArc} (hG : ((I₃ : Set (OnePoint ℝ)) ∪ I₄)ᶜ =
      closure (I₁ : Set (OnePoint ℝ)) ∪ closure (I₂ : Set (OnePoint ℝ))) :
    (V ((I₃ : Set (OnePoint ℝ)) ∪ I₄))ᗮ = V I₁ ⊔ V I₂ := by
  rw [hV.orthogonal (I₃.measurableSet_turns.union I₄.measurableSet_turns), hG,
    ← hV.union I₁.measurableSet_turns]
  refine le_antisymm (hV.mono ?_)
    (hV.mono_of_subset (union_subset_union subset_closure subset_closure))
  refine (I₁.finite_closure_diff.union I₂.finite_closure_diff).subset ?_
  rintro x ⟨hx | hx, hx'⟩
  · exact .inl ⟨hx, fun hx₁ ↦ hx' (.inl hx₁)⟩
  · exact .inr ⟨hx, fun hx₂ ↦ hx' (.inr hx₂)⟩

/-- **The expectation of two arcs**: for the even algebras of a fermionic standard localisation with
separating rotations, the dual algebra of two bounded arcs with disjoint closures has a normal
conditional expectation onto the algebra of the two arcs, with the bound `1/4`.
`module: localised-even-index.bound` -/
theorem IsFermionicLocalisation.exists_isNormalExpectation_twoArcDual
    {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    [Nontrivial h]
    (hV : IsFermionicLocalisation V)
    (u : Matrix.SpecialLinearGroup (Fin 2) ℝ →* unitary (h →L[ℂ] h))
    (hu : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x : h),
      (u g : h →L[ℂ] h) x ∈
        V ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) ↔ x ∈ V S)
    {κ : Type*} (e : HilbertBasis κ ℂ h)
    (hR : ∀ I J : ProperArc, J.CompactlyInside I → ∃ R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h),
      (∀ x ∈ V I.compl, R x = WithLp.toLp 2 (x, 0)) ∧ (∀ x ∈ V J, R x = WithLp.toLp 2 (0, x)) ∧
      Summable fun k ↦ ‖R (e k) + Complex.I • R (Complex.I • e k)‖ ^ 2)
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I))
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E ∧
        ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → (4⁻¹ : ℝ) • x ≤ E x := by
  obtain ⟨I₃, I₄, -, hgap, h₃₄, hdual⟩ := hV.exists_gaps_twoArcDual u hu hc hj hA h₁ h₂ h₁₂
  -- The complement of the two gaps is the closure of the two arcs.
  have hG : ((I₃ : Set (OnePoint ℝ)) ∪ I₄)ᶜ =
      closure (I₁ : Set (OnePoint ℝ)) ∪ closure (I₂ : Set (OnePoint ℝ)) := by
    rw [← hgap, compl_compl, closure_union]
  -- The space of the two gaps is standard.
  obtain ⟨S, hS⟩ := hV.standard (S := (I₃ : Set (OnePoint ℝ)) ∪ I₄)
    (I₃.isConnected.nonempty.mono (interior_maximal subset_union_left I₃.isOpen))
    (I₁.isConnected.nonempty.mono
      (interior_maximal (hG ▸ subset_closure.trans subset_union_left) I₁.isOpen))
  -- The rotation that separates the two arcs.
  have hin : I₁.CompactlyInside I₂.compl := by
    rw [ProperArc.CompactlyInside, ProperArc.coe_compl, interior_compl]
    exact h₁₂.subset_compl_right
  obtain ⟨R, hR₂, hR₁, hRe⟩ := hR _ _ hin
  rw [ProperArc.compl_compl] at hR₂
  refine exists_isNormalExpectation_evenAlgebra hc hj _ _ _ _ S
    (hS.trans (hV.union I₃.measurableSet_turns)) (hS ▸ orthogonal_gaps hV hG)
    (re_inner_eq_zero_of_disjoint hV (h₃₄.mono subset_closure subset_closure))
    (arc_ne_bot hV I₁) (arc_ne_bot hV I₂) (arc_ne_bot hV I₃) (arc_ne_bot hV I₄) R e hRe hR₁ hR₂
    ?_ ?_
  · rw [CircleNet.coe_twoArcAlgebra, hA, hA]
  · ext x
    rw [SetLike.mem_coe, hdual, hA, hA, mem_centralizer_iff]
    exact ⟨fun hx a ha ↦ ha.elim (fun ha ↦ (hx.1 a ha).eq) fun ha ↦ (hx.2 a ha).eq,
      fun hx ↦ ⟨fun a ha ↦ hx a (.inl ha), fun a ha ↦ hx a (.inr ha)⟩⟩

end CftAnyons
