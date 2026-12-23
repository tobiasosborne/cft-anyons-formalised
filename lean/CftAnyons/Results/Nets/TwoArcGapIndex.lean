/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
import CftAnyons.ForMathlib.CentralizerImage
import CftAnyons.Results.Nets.IndexFromOnePair
import CftAnyons.Results.Nets.MobiusGenerators
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Finite index of two arcs in the commutant of the two gaps -/

@[expose] public section

open Set

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closure of the complementary arc is the complement. -/
private theorem ProperArc.closure_coe_compl (I : ProperArc) :
    closure (I.compl : Set (OnePoint ℝ)) = (I : Set (OnePoint ℝ))ᶜ := by
  rw [← compl_inj_iff, ← interior_compl, ← ProperArc.coe_compl, ProperArc.compl_compl,
    _root_.compl_compl]

section Gaps

variable {I₁ I₂ K₁ K₂ : ProperArc}

/-- The two gaps between two arcs are disjoint. -/
private theorem disjoint_gaps
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (hK : (K₁ ∪ K₂ : Set (OnePoint ℝ)) =
      (closure (I₁ : Set (OnePoint ℝ)) ∪ closure (I₂ : Set (OnePoint ℝ)))ᶜ) :
    Disjoint (K₁ : Set (OnePoint ℝ)) K₂ := by
  by_contra h
  rw [not_disjoint_iff_nonempty_inter] at h
  -- otherwise the union is an arc, and its complement is connected
  let K : ProperArc := ⟨K₁ ∪ K₂, K₁.isOpen.union K₂.isOpen,
    ⟨K₁.isConnected.nonempty.mono subset_union_left,
      K₁.isConnected.isPreconnected.union' h K₂.isConnected.isPreconnected⟩, by
      rw [hK, _root_.compl_compl]
      exact I₁.isConnected.nonempty.mono (interior_maximal
        (subset_closure.trans subset_union_left) I₁.isOpen)⟩
  have hc : closure (K.compl : Set (OnePoint ℝ)) =
      closure (I₁ : Set (OnePoint ℝ)) ∪ closure (I₂ : Set (OnePoint ℝ)) := by
    rw [K.closure_coe_compl]
    exact compl_eq_comm.mp hK.symm
  have hp := K.compl.isConnected.isPreconnected.closure
  rw [hc] at hp
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hp _ _ isClosed_closure isClosed_closure
    subset_rfl (by rw [hd.inter_eq, inter_empty]) with h' | h'
  · obtain ⟨p, hp⟩ := I₂.isConnected.nonempty
    exact disjoint_left.mp hd (h' (Or.inr (subset_closure hp))) (subset_closure hp)
  · obtain ⟨p, hp⟩ := I₁.isConnected.nonempty
    exact disjoint_left.mp hd (subset_closure hp) (h' (Or.inl (subset_closure hp)))

/-- An arc that misses two arcs lies in one of the gaps between them. -/
private theorem le_or_le_of_disjoint
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (hK : (K₁ ∪ K₂ : Set (OnePoint ℝ)) =
      (closure (I₁ : Set (OnePoint ℝ)) ∪ closure (I₂ : Set (OnePoint ℝ)))ᶜ) {J : ProperArc}
    (h₁ : Disjoint (J : Set (OnePoint ℝ)) I₁) (h₂ : Disjoint (J : Set (OnePoint ℝ)) I₂) :
    J ≤ K₁ ∨ J ≤ K₂ := by
  refine J.isConnected.isPreconnected.subset_or_subset K₁.isOpen K₂.isOpen (disjoint_gaps hd hK) ?_
  rw [hK, subset_compl_iff_disjoint_right, disjoint_union_right]
  exact ⟨h₁.closure_right J.isOpen, h₂.closure_right J.isOpen⟩

/-- Two arcs are disjoint from the gaps between them. -/
private theorem disjoint_gap_of_eq
    (hK : (K₁ ∪ K₂ : Set (OnePoint ℝ)) =
      (closure (I₁ : Set (OnePoint ℝ)) ∪ closure (I₂ : Set (OnePoint ℝ)))ᶜ) :
    (Disjoint (I₁ : Set (OnePoint ℝ)) K₁ ∧ Disjoint (I₁ : Set (OnePoint ℝ)) K₂) ∧
      Disjoint (I₂ : Set (OnePoint ℝ)) K₁ ∧ Disjoint (I₂ : Set (OnePoint ℝ)) K₂ := by
  have h : Disjoint (I₁ ∪ I₂ : Set (OnePoint ℝ)) (K₁ ∪ K₂) := by
    rw [hK]
    exact disjoint_compl_right.mono_left (union_subset_union subset_closure subset_closure)
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right] at h
  exact h

end Gaps

/-- A normal conditional expectation with a lower bound restricts to a smaller algebra. -/
private theorem HasFiniteIndex.mono {N D M : VonNeumannAlgebra H} (h : HasFiniteIndex N M)
    (hND : N ≤ D) (hDM : D ≤ M) : HasFiniteIndex N D := by
  obtain ⟨E, hE, c, hc, hb⟩ := h
  exact ⟨E,
    { le := hND
      mem := fun x hx ↦ hE.mem x (hDM hx)
      map_add := fun x hx y hy ↦ hE.map_add x (hDM hx) y (hDM hy)
      map_smul := fun z x hx ↦ hE.map_smul z x (hDM hx)
      map_star := fun x hx ↦ hE.map_star x (hDM hx)
      nonneg := fun x hx ↦ hE.nonneg x (hDM hx)
      of_mem := hE.of_mem
      bimodule := fun b hb x hx ↦ hE.bimodule b hb x (hDM hx)
      normal := fun r ↦ (hE.normal r).mono fun _ hX ↦ ⟨hDM hX.1, hX.2⟩ },
    c, hc, fun x hx ↦ hb x (hDM hx)⟩

/-- The commutant of the algebra of two arcs consists of the operators that commute with both arc
algebras. Auxiliary to `module: two-arc-gap-index.main`. -/
theorem CircleNet.mem_commutant_twoArcAlgebra {A : CircleNet H} {I₁ I₂ : ProperArc}
    {x : H →L[ℂ] H} : x ∈ (A.twoArcAlgebra I₁ I₂).commutant ↔
      (∀ a ∈ A.algebras I₁, Commute a x) ∧ ∀ a ∈ A.algebras I₂, Commute a x := by
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant, CircleNet.coe_twoArcAlgebra,
    centralizer_centralizer_centralizer, mem_centralizer_iff]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun h a ha ↦ ha.elim (h.1 a) (h.2 a)⟩

/-- The claim for bounded arcs. -/
private theorem hasFiniteIndex_gaps_of_isBounded {A : LocalMobiusNet H}
    (h : A.toCircleNet.HasFiniteTwoIntervalIndex) {I₁ I₂ K₁ K₂ : ProperArc}
    (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (hK : (K₁ ∪ K₂ : Set (OnePoint ℝ)) =
      (closure (I₁ : Set (OnePoint ℝ)) ∪ closure (I₂ : Set (OnePoint ℝ)))ᶜ) :
    HasFiniteIndex (A.toCircleNet.twoArcAlgebra I₁ I₂)
      (A.toCircleNet.twoArcAlgebra K₁ K₂).commutant := by
  obtain ⟨⟨h₁₁, h₁₂⟩, h₂₁, h₂₂⟩ := disjoint_gap_of_eq hK
  refine (h I₁ I₂ h₁ h₂ hd).mono (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [CircleNet.mem_commutant_twoArcAlgebra]
    rw [← SetLike.mem_coe, CircleNet.coe_twoArcAlgebra] at hx
    exact ⟨fun a ha ↦ hx a fun b hb ↦ hb.elim
        (fun hb ↦ A.locality h₁₁ b hb a ha) fun hb ↦ A.locality h₂₁ b hb a ha,
      fun a ha ↦ hx a fun b hb ↦ hb.elim
        (fun hb ↦ A.locality h₁₂ b hb a ha) fun hb ↦ A.locality h₂₂ b hb a ha⟩
  · rw [CircleNet.mem_commutant_twoArcAlgebra] at hx
    rw [CircleNet.mem_twoArcDual_iff]
    intro J _ hJ₁ hJ₂ a ha
    rcases le_or_le_of_disjoint hd hK hJ₁ hJ₂ with hJ | hJ
    · exact hx.1 a (A.toCircleNet.algebras.monotone hJ ha)
    · exact hx.2 a (A.toCircleNet.algebras.monotone hJ ha)

/-- Covariance for the bicommutant of two arc algebras. -/
private theorem LocalMobiusNet.image_twoArcAlgebra (A : LocalMobiusNet H)
    (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) (I J : ProperArc) :
    Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (A.U g) '' A.toCircleNet.twoArcAlgebra I J =
      A.toCircleNet.twoArcAlgebra (g • I) (g • J) := by
  have h (S : Set (H →L[ℂ] H)) := image_centralizer
    (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (A.U g)).toMulEquiv S
  have hA (K : ProperArc) : Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (A.U g) ''
      (A.toCircleNet.algebras K : Set (H →L[ℂ] H)) = A.toCircleNet.algebras (g • K) := by
    have := A.covariance g K
    rw [map_inv] at this
    exact this
  change ∀ S : Set (H →L[ℂ] H), Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (A.U g) '' _ =
    centralizer (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (A.U g) '' _) at h
  rw [CircleNet.coe_twoArcAlgebra, CircleNet.coe_twoArcAlgebra, h, h, image_union, hA, hA]

/-- In a diffeomorphism covariant net with finite index for one pair of arcs, the algebra of any two
arcs with disjoint closures has finite index in the commutant of the algebra of the two gaps between
them. The gaps `K₁` and `K₂` are full arcs of the circle. `module: two-arc-gap-index.main` -/
theorem LocalMobiusNet.IsDiffeomorphismCovariant.hasFiniteIndex_gaps {A : LocalMobiusNet H}
    (hA : A.IsDiffeomorphismCovariant) (hi : A.toCircleNet.HasFiniteIndexPair)
    {I₁ I₂ K₁ K₂ : ProperArc}
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (hK : (K₁ ∪ K₂ : Set (OnePoint ℝ)) =
      (closure (I₁ : Set (OnePoint ℝ)) ∪ closure (I₂ : Set (OnePoint ℝ)))ᶜ) :
    HasFiniteIndex (A.toCircleNet.twoArcAlgebra I₁ I₂)
      (A.toCircleNet.twoArcAlgebra K₁ K₂).commutant := by
  obtain ⟨U, hU, -⟩ := hA
  obtain ⟨L₁, L₂, hL₁, hL₂, hL, hLi⟩ := hi
  have hall := CircleNet.hasFiniteTwoIntervalIndex_of_pair hU hL₁ hL₂ hL hLi
  -- a Möbius map moves infinity into the first gap
  obtain ⟨g₁, hg₁⟩ := exists_mobius_smul_positiveHalfLine K₁
  obtain ⟨g₂, hg₂⟩ := exists_mobius_smul_positiveHalfLine (ProperArc.ofIoo 0 1 one_pos).compl
  obtain ⟨g, hg⟩ : ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ,
      g • K₁ = (ProperArc.ofIoo 0 1 one_pos).compl :=
    ⟨g₂ * g₁⁻¹, by rw [← hg₁, mul_smul, inv_smul_smul, hg₂]⟩
  have hinfty : OnePoint.infty ∈ ((g • K₁ : ProperArc) : Set (OnePoint ℝ)) := by
    rw [hg, ProperArc.coe_compl, interior_compl]
    exact ProperArc.isBounded_ofIoo 0 1 one_pos
  let e : OnePoint ℝ ≃ₜ OnePoint ℝ := Homeomorph.smul g
  have he (I : ProperArc) : ((g • I : ProperArc) : Set (OnePoint ℝ)) = e '' I :=
    coe_mobius_smul_arc g I
  have hd' : Disjoint (closure ((g • I₁ : ProperArc) : Set (OnePoint ℝ)))
      (closure ((g • I₂ : ProperArc) : Set (OnePoint ℝ))) := by
    rw [he, he, ← e.image_closure, ← e.image_closure]
    exact (disjoint_image_iff e.injective).mpr hd
  have hK' : ((g • K₁ : ProperArc) ∪ (g • K₂ : ProperArc) : Set (OnePoint ℝ)) =
      (closure ((g • I₁ : ProperArc) : Set (OnePoint ℝ)) ∪
        closure ((g • I₂ : ProperArc) : Set (OnePoint ℝ)))ᶜ := by
    rw [he, he, he, he, ← e.image_closure, ← e.image_closure, ← image_union, ← image_union, hK,
      e.image_compl]
  have hb : OnePoint.infty ∈ (closure ((g • I₁ : ProperArc) : Set (OnePoint ℝ)) ∪
      closure ((g • I₂ : ProperArc) : Set (OnePoint ℝ)))ᶜ := hK' ▸ Or.inl hinfty
  rw [compl_union] at hb
  have key := hasFiniteIndex_gaps_of_isBounded hall hb.1 hb.2 hd' hK'
  have h₁ := A.image_twoArcAlgebra g⁻¹ (g • I₁) (g • I₂)
  have h₂ := A.image_twoArcAlgebra g⁻¹ (g • K₁) (g • K₂)
  rw [inv_smul_smul, inv_smul_smul] at h₁ h₂
  refine key.of_conj (A.U g⁻¹) h₁ ?_
  rw [VonNeumannAlgebra.coe_commutant, VonNeumannAlgebra.coe_commutant, ← h₂]
  exact image_centralizer (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (A.U g⁻¹)).toMulEquiv _

end CftAnyons
