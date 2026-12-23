/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.Defs.ShortArc
import CftAnyons.Results.Nets.TwoArcDualCircle

/-!
# The gaps of two arcs

Two proper arcs with disjoint closures leave two proper arcs with disjoint closures, the gaps. An
arc that misses both arcs lies in one of the gaps. So for a strongly additive local
Möbius-covariant net the dual algebra of two arcs is the commutant of the algebra of the gaps.
-/

@[expose] public section

open Set OnePoint

namespace CftAnyons

/-- Two proper arcs with disjoint closures have two gaps, proper arcs with disjoint closures that
miss both arcs, and every proper arc that misses both arcs lies in a gap. The arcs may contain the
point at infinity. A step in the proof of `module: fixed-point-index.main`. -/
theorem ProperArc.exists_gaps {I₁ I₂ : ProperArc}
    (h : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ I₃ I₄ : ProperArc,
      Disjoint (closure (I₃ : Set (OnePoint ℝ))) (closure (I₄ : Set (OnePoint ℝ))) ∧
      (Disjoint (I₃ : Set (OnePoint ℝ)) I₁ ∧ Disjoint (I₃ : Set (OnePoint ℝ)) I₂) ∧
      (Disjoint (I₄ : Set (OnePoint ℝ)) I₁ ∧ Disjoint (I₄ : Set (OnePoint ℝ)) I₂) ∧
      ∀ J : ProperArc, Disjoint (J : Set (OnePoint ℝ)) I₁ → Disjoint (J : Set (OnePoint ℝ)) I₂ →
        J ≤ I₃ ∨ J ≤ I₄ := by
  obtain ⟨p, hp⟩ := I₁.property.2.2
  obtain ⟨c₀, rfl⟩ := circleTurnPoint_surjective p
  rw [interior_compl] at hp
  obtain ⟨a, b, hca, hab, hbc, hI₁⟩ := I₁.turnArc_of_cut hp
  have hb : b < a + 1 := by linarith
  obtain rfl : I₁ = .ofTurnIoo a b hab hb := ProperArc.ext hI₁
  rw [closure_ofTurnIoo] at h
  -- Cut the circle at `a`, which is not in the closure of `I₂`.
  obtain ⟨c, d, hac, hcd, hd, hI₂⟩ := I₂.turnArc_of_cut
    (disjoint_left.mp h (mem_image_of_mem _ (left_mem_Icc.mpr hab.le)))
  obtain rfl : I₂ = .ofTurnIoo c d hcd (by linarith) := ProperArc.ext hI₂
  rw [closure_ofTurnIoo] at h
  have hbc : b < c := by
    by_contra! hle
    exact disjoint_left.mp h (mem_image_of_mem _ ⟨hac.le, hle⟩)
      (mem_image_of_mem _ (left_mem_Icc.mpr hcd.le))
  refine ⟨.ofTurnIoo b c hbc (by linarith), .ofTurnIoo d (a + 1) hd (by linarith), ?_,
    ⟨(disjoint_ofTurnIoo _ _ _ _ le_rfl (by linarith)).symm,
      disjoint_ofTurnIoo _ _ _ _ le_rfl (by linarith)⟩,
    ⟨(disjoint_ofTurnIoo _ _ _ _ (by linarith) le_rfl).symm,
      (disjoint_ofTurnIoo _ _ _ _ le_rfl (by linarith)).symm⟩, fun J h₁ h₂ ↦ ?_⟩
  · rw [closure_ofTurnIoo, closure_ofTurnIoo, disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
    have := circleTurnPoint_injOn_Ico b ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨hs.1, by linarith [hs.2]⟩ he
    linarith [hs.2, ht.1]
  · -- `J` is open, so it misses the closures, and it is connected
    have h₁ := h₁.closure_right J.isOpen
    have h₂ := h₂.closure_right J.isOpen
    rw [closure_ofTurnIoo] at h₁ h₂
    refine J.isConnected.isPreconnected.subset_or_subset (ProperArc.isOpen _) (ProperArc.isOpen _)
      (disjoint_ofTurnIoo _ _ _ _ (by linarith) (by linarith)) fun q hq ↦ ?_
    obtain ⟨s, rfl⟩ := circleTurnPoint_surjective q
    obtain ⟨t, ht, hst⟩ := circleTurnPoint_periodic.exists_mem_Ico one_pos s a
    rw [hst] at hq ⊢
    have hbt : b < t := by
      by_contra! hle
      exact disjoint_left.mp h₁ hq (mem_image_of_mem _ ⟨ht.1, hle⟩)
    rcases lt_or_ge t c with htc | hct
    · exact .inl (mem_image_of_mem _ ⟨hbt, htc⟩)
    · refine .inr (mem_image_of_mem _ ⟨?_, ht.2⟩)
      by_contra! hle
      exact disjoint_left.mp h₂ hq (mem_image_of_mem _ ⟨hct, hle⟩)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a strongly additive local Möbius-covariant net the dual algebra of two arcs is the commutant
of the algebra of the two gaps. A step in the proof of `module: fixed-point-index.main`. -/
theorem LocalMobiusNet.twoArcDual_eq_commutant {A : LocalMobiusNet H}
    (hA : A.toCircleNet.IsStronglyAdditive) {I₁ I₂ I₃ I₄ : ProperArc}
    (h₃ : Disjoint (I₃ : Set (OnePoint ℝ)) I₁ ∧ Disjoint (I₃ : Set (OnePoint ℝ)) I₂)
    (h₄ : Disjoint (I₄ : Set (OnePoint ℝ)) I₁ ∧ Disjoint (I₄ : Set (OnePoint ℝ)) I₂)
    (h : ∀ J : ProperArc, Disjoint (J : Set (OnePoint ℝ)) I₁ → Disjoint (J : Set (OnePoint ℝ)) I₂ →
      J ≤ I₃ ∨ J ≤ I₄) :
    A.toCircleNet.twoArcDual I₁ I₂ = (A.toCircleNet.twoArcAlgebra I₃ I₄).commutant := by
  refine VonNeumannAlgebra.ext fun x ↦ ?_
  rw [mem_twoArcDual_iff_circle hA, ← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant,
    CircleNet.coe_twoArcAlgebra, centralizer_centralizer_centralizer, mem_centralizer_iff]
  constructor
  · rintro hx a (ha | ha)
    exacts [hx _ h₃.1 h₃.2 a ha, hx _ h₄.1 h₄.2 a ha]
  · intro hx J h₁ h₂ a ha
    exact (h J h₁ h₂).elim (fun hJ ↦ hx a (.inl (A.algebras.monotone hJ ha)))
      fun hJ ↦ hx a (.inr (A.algebras.monotone hJ ha))

end CftAnyons
