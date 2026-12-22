/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Nets.ShortArcExtension.Covariance
public import CftAnyons.Results.Nets.ShortArcExtension.Line
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.CircleFragmentation

/-! # Extension of a locally normal family from short arcs to all proper arcs

A diffeomorphism shrinks a proper arc to a short one. It is reached from the identity by moves in
short arcs, and the images of the implementers of the moves multiply to a unitary that brings the
map of the short arc back. Short arcs determine the result, so no choice matters.

The other outputs of the module are in the two imported parts. -/

@[expose] public section

open Set

namespace CftAnyons
namespace CircleNet

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}

/-- `circle-fragmentation.fragmentation` in terms of the lengths of arcs. -/
private theorem exists_path (g : circleDiffeoGroup) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (s : ℕ → circleDiffeoGroup) (η : ℝ), 0 < η ∧ s 0 = 1 ∧ s m = g ∧
      (∀ k < m, ∃ J : ProperArc, J.IsShorterThan ε ∧
        closure {p | (s (k + 1) * (s k)⁻¹).val p ≠ p} ⊆ (J : Set (OnePoint ℝ))) ∧
      ∀ k ≤ m, ∀ I : ProperArc, I.IsShorterThan η → (I.map (s k).val).IsShorterThan ε := by
  obtain ⟨m, s, η, hη, h0, hm, hsupp, hsmall⟩ := exists_circleDiffeo_fragmentation g hε
  refine ⟨m, s, η, hη, h0, hm, fun k hk ↦ ?_, ?_⟩
  · obtain ⟨a, b, hab, hb, hl, hJ⟩ := hsupp k hk
    exact ⟨_, ProperArc.isShorterThan_ofTurnIoo hab hb hl, hJ⟩
  · rintro k hk _ ⟨a, b, hab, hb, hl, rfl⟩
    obtain ⟨a', b', hab', hb', hl', hI⟩ := hsmall k hk a b hab hb hl
    exact ⟨a', b', hab', hb', hl', hI⟩

section
variable {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} {δ : ℝ}
  {π₀ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- Along a path of short moves there are unitaries that conjugate the family on sufficiently
short arcs as the implementers conjugate the net. -/
private theorem exists_unitary_along_path (hU : LocalImplementers A circleDiffeoGroup U)
    (h₀ : A.IsLocallyNormalFamily {I | I.IsShorterThan δ} π₀)
    (hloc : ∀ I J : ProperArc, I.IsShorterThan δ → J.IsShorterThan δ →
      Disjoint (I : Set (OnePoint ℝ)) J →
        ∀ a ∈ A.algebras I, ∀ b ∈ A.algebras J, Commute (π₀ I a) (π₀ J b))
    {ε η : ℝ} (hε : 0 < ε) (hε₁ : 2 * ε ≤ 1) (hεδ : 2 * ε ≤ δ) {m : ℕ}
    {s : ℕ → circleDiffeoGroup} (h0 : s 0 = 1)
    (hsupp : ∀ k < m, ∃ J : ProperArc, J.IsShorterThan ε ∧
      closure {p | (s (k + 1) * (s k)⁻¹).val p ≠ p} ⊆ (J : Set (OnePoint ℝ)))
    (hsmall : ∀ k ≤ m, ∀ I : ProperArc, I.IsShorterThan η → (I.map (s k).val).IsShorterThan ε) :
    ∀ k ≤ m, ∃ V : unitary (K →L[ℂ] K), ∀ I : ProperArc, I.IsShorterThan η → I.IsShorterThan δ →
      ∀ a ∈ A.algebras I, (V : K →L[ℂ] K) * π₀ I a * star (V : K →L[ℂ] K) =
        π₀ (I.map (s k).val) ((U (s k) : H →L[ℂ] H) * a * star (U (s k) : H →L[ℂ] H)) := by
  have hle : ε ≤ δ := by linarith
  intro k
  induction k with
  | zero =>
    refine fun _ ↦ ⟨1, fun I _ _ a _ ↦ ?_⟩
    rw [h0, hU.conj_one, ProperArc.map_one_circleDiffeo]
    simp
  | succ k ih =>
    intro hk
    obtain ⟨V, hV⟩ := ih (by omega)
    obtain ⟨J, hJε, hJ⟩ := hsupp k hk
    have hq : s (k + 1) * (s k)⁻¹ * s k = s (k + 1) := inv_mul_cancel_right _ _
    set q := s (k + 1) * (s k)⁻¹
    have hJδ : J.IsShorterThan δ := hJε.mono hle
    have hW := (h₀.rep J hJδ).map_mem_unitary (U q).2 (hU.local_mem q J hJ)
    refine ⟨⟨_, hW⟩ * V, fun I hI hIδ a ha ↦ ?_⟩
    have hIk := hsmall k (by omega) I hI
    have hIq : (I.map (s k).val).map q.val = I.map (s (k + 1)).val := by
      rw [ProperArc.map_map_circleDiffeo, hq]
    -- If the image of `I` meets `J`, the two arcs lie in one arc shorter than `2 * ε`.
    have hIJ : Disjoint (I.map (s k).val : Set (OnePoint ℝ)) J ∨
        ∃ L ∈ {L : ProperArc | L.IsShorterThan δ}, I.map (s k).val ≤ L ∧ J ≤ L := by
      refine or_iff_not_imp_left.2 fun hd ↦ ?_
      obtain ⟨a, b, hab, hb, hl, hIab⟩ := hIk
      obtain ⟨c, d, hcd, hd', hl', rfl⟩ := hJε
      rw [hIab] at hd ⊢
      obtain ⟨L, hL, h₁, h₂⟩ := ProperArc.exists_isShorterThan_superarc hab hb hcd hd'
        (by linarith) hε₁ hd
      exact ⟨L, hL.mono hεδ, h₁, h₂⟩
    have hstep := h₀.conj_implementer (fun I hI J hJ hd ↦ hloc I J hI hJ hd) hU
      (I := I.map (s k).val) (hIk.mono hle) hJδ
      (by rw [hIq]; exact (hsmall (k + 1) hk I hI).mono hle) hJ hIJ _ (hU.conj_mem (s k) ha)
    rw [hIq, hU.conj_mul, hq, ← hV I hI hIδ a ha] at hstep
    rw [← hstep]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]

/-- For one proper arc there is a locally normal representation that agrees with the family on
all sufficiently short arcs inside it. -/
private theorem exists_rep_of_short (hU : LocalImplementers A circleDiffeoGroup U) (hδ : 0 < δ)
    (h₀ : A.IsLocallyNormalFamily {I | I.IsShorterThan δ} π₀)
    (hloc : ∀ I J : ProperArc, I.IsShorterThan δ → J.IsShorterThan δ →
      Disjoint (I : Set (OnePoint ℝ)) J →
        ∀ a ∈ A.algebras I, ∀ b ∈ A.algebras J, Commute (π₀ I a) (π₀ J b)) (K' : ProperArc) :
    ∃ (φ : (H →L[ℂ] H) → (K →L[ℂ] K)) (η : ℝ), 0 < η ∧ A.IsLocallyNormalRep {K'} φ ∧
      ∀ I ≤ K', I.IsShorterThan η → EqOn φ (π₀ I) (A.algebras I) := by
  obtain ⟨ε, hε, hε₁, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ 1 ∧ 2 * ε ≤ δ :=
    ⟨min δ 1 / 2, by positivity, by linarith [min_le_right δ 1], by linarith [min_le_left δ 1]⟩
  have hle : ε ≤ δ := by linarith
  obtain ⟨g, c, d, hcd, hd, hl, hgK⟩ := exists_circleDiffeo_shrink K' hε
  obtain ⟨m, s, η, hη, h0, hm, hsupp, hsmall⟩ := exists_path g hε
  obtain ⟨V, hV⟩ := exists_unitary_along_path hU h₀ hloc hε hε₁ hεδ h0 hsupp hsmall m le_rfl
  rw [hm] at hV
  have hgδ : (K'.map g.val).IsShorterThan δ := ⟨c, d, hcd, hd, hl.trans_le hle, hgK⟩
  refine ⟨_, min η δ, lt_min hη hδ, ((h₀.rep _ hgδ).comp_conj (I := K') (U g)
    fun a ↦ hU.conj_mem g).conj (star V), fun I hI hIη a ha ↦ ?_⟩
  have hIg : (I.map g.val).IsShorterThan δ := by
    rw [← hm]
    exact (hsmall m le_rfl I (hIη.mono (min_le_left _ _))).mono hle
  rw [← h₀.compatible _ hIg _ hgδ (image_mono hI) _ (hU.conj_mem g ha),
    ← hV I (hIη.mono (min_le_left _ _)) (hIη.mono (min_le_right _ _)) a ha]
  rw [Unitary.coe_star, star_star]
  exact (Unitary.conjStarAlgAut ℂ (K →L[ℂ] K) V).symm_apply_apply (π₀ I a)

end

/-- **Extension from short arcs.** In a strongly additive net with projective local implementers a
locally normal family on the arcs shorter than `δ`, with commuting values on disjoint arcs, extends
to a locally normal family on all proper arcs. `module: short-arc-extension.extension` -/
theorem exists_extension_of_short (hA : A.IsStronglyAdditive)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    {δ : ℝ} (hδ : 0 < δ) {π₀ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (h₀ : A.IsLocallyNormalFamily {I | I.IsShorterThan δ} π₀)
    (hloc : ∀ I J : ProperArc, I.IsShorterThan δ → J.IsShorterThan δ →
      Disjoint (I : Set (OnePoint ℝ)) J →
        ∀ a ∈ A.algebras I, ∀ b ∈ A.algebras J, Commute (π₀ I a) (π₀ J b)) :
    ∃ π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K), A.IsLocallyNormalFamily univ π ∧
      ∀ I : ProperArc, I.IsShorterThan δ → EqOn (π I) (π₀ I) (A.algebras I) := by
  choose π η hη hπ hshort using exists_rep_of_short hU hδ h₀ hloc
  refine ⟨π, ⟨fun I _ ↦ hπ I, fun I _ J _ hIJ ↦ ?_⟩, fun I hI ↦ ?_⟩
  · refine hA.eqOn_of_short I (lt_min (hη I) (hη J)) (hπ I) ((hπ J).of_le hIJ)
      fun I' hI' hs a ha ↦ ?_
    rw [hshort I I' hI' (hs.mono (min_le_left _ _)) ha,
      hshort J I' (hI'.trans hIJ) (hs.mono (min_le_right _ _)) ha]
  · refine hA.eqOn_of_short I (lt_min (hη I) hδ) (hπ I) (h₀.rep I hI) fun I' hI' hs a ha ↦ ?_
    rw [hshort I I' hI' (hs.mono (min_le_left _ _)) ha,
      h₀.compatible I' (hs.mono (min_le_right _ _)) I hI hI' a ha]

end CircleNet
end CftAnyons
