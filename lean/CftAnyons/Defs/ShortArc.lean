/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Arcs shorter than a given length

The length of an arc is measured in turns. Rules for turn intervals that compare arcs by their
lengths come with the definition. -/

@[expose] public section

open Set OnePoint

namespace CftAnyons

/-- `I` is the arc over an interval of turns shorter than `δ`. `db: short-arc` -/
def ProperArc.IsShorterThan (I : ProperArc) (δ : ℝ) : Prop :=
  ∃ (a b : ℝ) (hab : a < b) (hb : b < a + 1), b - a < δ ∧ I = ProperArc.ofTurnIoo a b hab hb

namespace ProperArc

/-- An arc shorter than `δ` is shorter than every larger number. `db: short-arc` -/
theorem IsShorterThan.mono {I : ProperArc} {δ δ' : ℝ} (h : I.IsShorterThan δ) (hδ : δ ≤ δ') :
    I.IsShorterThan δ' := by
  obtain ⟨a, b, hab, hb, hl, hI⟩ := h
  exact ⟨a, b, hab, hb, hl.trans_le hδ, hI⟩

/-- No arc is shorter than a number `δ ≤ 0`. `db: short-arc` -/
theorem not_isShorterThan_of_nonpos (I : ProperArc) {δ : ℝ} (hδ : δ ≤ 0) :
    ¬I.IsShorterThan δ := by
  rintro ⟨a, b, hab, -, hl, -⟩
  linarith

/-- The arc over an interval of turns shorter than `δ` is shorter than `δ`. `db: short-arc` -/
theorem isShorterThan_ofTurnIoo {a b δ : ℝ} (hab : a < b) (hb : b < a + 1) (hδ : b - a < δ) :
    (ofTurnIoo a b hab hb).IsShorterThan δ :=
  ⟨a, b, hab, hb, hδ, rfl⟩

/-- An arc inside the arc over an interval of turns shorter than `δ` is shorter than `δ`.
`db: short-arc` -/
theorem isShorterThan_of_subset {I : ProperArc} {a b δ : ℝ} (hab : a < b) (hb : b < a + 1)
    (hδ : b - a < δ) (h : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo a b) :
    I.IsShorterThan δ := by
  -- Cut the circle at the middle `c` of the complement of `[a, b]`.
  obtain ⟨c, hca, hbc⟩ : ∃ c, c < a ∧ b < c + 1 := ⟨(b + a - 1) / 2, by linarith, by linarith⟩
  have hinj := circleTurnPoint_injOn_Ico c
  have hc : circleTurnPoint c ∉ closure (I : Set (OnePoint ℝ)) := fun hmem ↦ by
    have := closure_mono h hmem
    rw [closure_turnPoint_image_Ioo hab] at this
    obtain ⟨s, hs, he⟩ := this
    have := hinj ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨le_rfl, by linarith⟩ he
    linarith [hs.1]
  obtain ⟨a', b', hca', hab', hbc', hI⟩ := I.turnArc_of_cut hc
  have hsub : Ioo a' b' ⊆ Ioo a b := fun t ht ↦ by
    obtain ⟨s, hs, he⟩ := h (hI.symm.subset ⟨t, ht, rfl⟩)
    rwa [← hinj ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ he]
  obtain ⟨h₁, h₂⟩ := (Ioo_subset_Ioo_iff hab').1 hsub
  exact ⟨a', b', hab', by linarith, by linarith, ProperArc.ext hI⟩

/-- Two arcs that meet lie in one arc shorter than the bound `ρ ≤ 1` on their total length. The
ends of the two intervals need not belong to the same turn. `db: short-arc` -/
theorem exists_isShorterThan_superarc {a b c d ρ : ℝ} (hab : a < b) (hb : b < a + 1)
    (hcd : c < d) (hd : d < c + 1) (hl : (b - a) + (d - c) < ρ) (hρ : ρ ≤ 1)
    (hm : ¬Disjoint (ofTurnIoo a b hab hb : Set (OnePoint ℝ)) (ofTurnIoo c d hcd hd)) :
    ∃ L : ProperArc, L.IsShorterThan ρ ∧ ofTurnIoo a b hab hb ≤ L ∧ ofTurnIoo c d hcd hd ≤ L := by
  obtain ⟨p, ⟨s, hs, rfl⟩, ⟨t, ht, he⟩⟩ := not_disjoint_iff.1 hm
  obtain ⟨k, hk⟩ : ∃ k : ℤ, s = t + k := by
    -- Move `t` into the turn that starts at `s`.
    refine ⟨-⌊t - s⌋, ?_⟩
    have hper := circleTurnPoint_periodic.int_mul (-⌊t - s⌋) t
    have h₀ := Int.floor_le (t - s)
    have h₁ := Int.lt_floor_add_one (t - s)
    have := circleTurnPoint_injOn_Ico s ⟨le_rfl, by linarith⟩
      (x₂ := t + (-⌊t - s⌋ : ℤ) * 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
      (by rw [hper, he])
    simpa using this
  obtain ⟨hs₁, hs₂⟩ := hs
  obtain ⟨ht₁, ht₂⟩ := ht
  have hlt : min a (c + k) < max b (d + k) :=
    (min_le_left _ _).trans_lt (hab.trans_le (le_max_left _ _))
  have hlen : max b (d + k) - min a (c + k) < ρ := by
    rcases min_choice a (c + k) with e | e <;> rcases max_choice b (d + k) with e' | e' <;>
      rw [e, e'] <;> linarith
  refine ⟨ofTurnIoo _ _ hlt (by linarith), isShorterThan_ofTurnIoo _ _ hlen,
    image_mono (Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _)), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨u + k, ⟨(min_le_right _ _).trans_lt (by linarith [hu.1]),
    lt_of_lt_of_le (by linarith [hu.2]) (le_max_right _ _)⟩, ?_⟩
  simpa using circleTurnPoint_periodic.int_mul k u

/-- The arcs over two disjoint intervals in one turn are disjoint. `db: turn-arc` -/
theorem disjoint_ofTurnIoo {a b c d : ℝ} (hab : a < b) (hb : b < a + 1) (hcd : c < d)
    (hd : d < c + 1) (hbc : b ≤ c) (hda : d ≤ a + 1) :
    Disjoint (ofTurnIoo a b hab hb : Set (OnePoint ℝ)) (ofTurnIoo c d hcd hd) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  have := circleTurnPoint_injOn_Ico a ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ⟨hs.1.le, by linarith [hs.2]⟩ he
  linarith [hs.2, ht.1]

/-- Removing one point from an arc leaves the two arcs on its sides. `db: turn-arc` -/
theorem ofTurnIoo_sdiff_singleton {a b t : ℝ} (hab : a < b) (hb : b < a + 1) (hat : a < t)
    (htb : t < b) :
    (ofTurnIoo a b hab hb : Set (OnePoint ℝ)) \ {circleTurnPoint t} =
      (ofTurnIoo a t hat (htb.trans hb) : Set (OnePoint ℝ)) ∪
        ofTurnIoo t b htb (hb.trans (by linarith)) := by
  have hinj : InjOn circleTurnPoint (Ioo a b) :=
    (circleTurnPoint_injOn_Ico a).mono
      (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right hb.le))
  have hsub : ({t} : Set ℝ) ⊆ Ioo a b := singleton_subset_iff.2 ⟨hat, htb⟩
  simp only [coe_ofTurnIoo]
  rw [← image_singleton, ← hinj.image_sdiff_subset hsub, ← image_union]
  congr 1
  ext x
  simp only [Set.mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hne⟩
    exact (lt_or_gt_of_ne hne).imp (⟨h₁, ·⟩) (⟨·, h₂⟩)
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨⟨h₁, h₂.trans htb⟩, h₂.ne⟩
    · exact ⟨⟨hat.trans h₁, h₂⟩, h₁.ne'⟩

/-- An arc that meets the arc over a turn interval and misses the two ends of the interval lies in
that arc. `db: turn-arc` -/
theorem le_ofTurnIoo_of_mem {I : ProperArc} {a b t : ℝ} (hab : a < b) (hb : b < a + 1)
    (ha' : circleTurnPoint a ∉ I) (hb' : circleTurnPoint b ∉ I) (ht : t ∈ Ioo a b)
    (htI : circleTurnPoint t ∈ I) : I ≤ ofTurnIoo a b hab hb := by
  have hcov : (I : Set (OnePoint ℝ)) ⊆ (ofTurnIoo a b hab hb : Set (OnePoint ℝ)) ∪
      (closure (ofTurnIoo a b hab hb : Set (OnePoint ℝ)))ᶜ := fun p hp ↦ by
    by_cases h : p ∈ closure (ofTurnIoo a b hab hb : Set (OnePoint ℝ))
    · rw [closure_ofTurnIoo] at h
      obtain ⟨s, hs, rfl⟩ := h
      refine Or.inl ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, rfl⟩
      · rintro rfl
        exact ha' hp
      · rintro rfl
        exact hb' hp
    · exact Or.inr h
  rcases I.isConnected.isPreconnected.subset_or_subset (ofTurnIoo a b hab hb).isOpen
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcov with h | h
  · exact h
  · exact absurd (subset_closure (mem_image_of_mem circleTurnPoint ht)) (h htI)

end ProperArc
end CftAnyons
