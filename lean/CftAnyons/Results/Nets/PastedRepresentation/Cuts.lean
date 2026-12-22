/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PastedRepresentation
public import CftAnyons.Defs.ShortArc
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Lattice

/-! # Cores and middles of circle cuts

The ends `x i - r i` and `x i + r i` of the middles divide one turn into the cores of the cells and
the middles of the cuts. These sets are disjoint, and an arc that misses the ends lies in one of
them. An arc shorter than a suitable `δ` lies in a core or in a middle enlarged by `δ`. -/

@[expose] public section

open Set

namespace CftAnyons

variable {n : ℕ} [NeZero n] {x r : Fin n → ℝ}

namespace IsCircleCuts

/-! ### Cores and middles are disjoint -/

/-- Disjoint sets of turns in one turn have disjoint images. -/
private theorem disjoint_image {c : ℝ} {s t : Set ℝ} (hs : s ⊆ Ico c (c + 1))
    (ht : t ⊆ Ico c (c + 1)) (h : ∀ u ∈ s, u ∉ t) :
    Disjoint (circleTurnPoint '' s) (circleTurnPoint '' t) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  exact h u hu (circleTurnPoint_injOn_Ico c (ht hv) (hs hu) he ▸ hv)

private theorem core_subset (hx : IsCircleCuts x r) (i : Fin n) :
    Ioo (x i + r i) (nextCut x i - r (i + 1)) ⊆ Ico (x 0 - r 0) (x 0 - r 0 + 1) := fun t ht ↦
  ⟨by linarith [ht.1, hx.zero_le i, hx.pos i], ht.2.trans_le (hx.core_le_turn i)⟩

private theorem middle_subset (hx : IsCircleCuts x r) (i : Fin n) :
    Ioo (x i - r i) (x i + r i) ⊆ Ico (x 0 - r 0) (x 0 - r 0 + 1) := fun t ht ↦
  ⟨by linarith [ht.1, hx.zero_le i], by linarith [ht.2, hx.gap i, hx.core_le_turn i]⟩

/-- The cores of two cells are disjoint. `db: circle-cuts` -/
theorem disjoint_core (hx : IsCircleCuts x r) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (circleTurnPoint '' Ioo (x i + r i) (nextCut x i - r (i + 1)))
      (circleTurnPoint '' Ioo (x j + r j) (nextCut x j - r (j + 1))) := by
  refine disjoint_image (hx.core_subset i) (hx.core_subset j) fun t hi hj ↦ ?_
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [hx.core_le h, hi.2, hj.1, hx.pos j]
  · linarith [hx.core_le h, hj.2, hi.1, hx.pos i]

/-- The middles of two cuts are disjoint. `db: circle-cuts` -/
theorem disjoint_middle (hx : IsCircleCuts x r) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (circleTurnPoint '' Ioo (x i - r i) (x i + r i))
      (circleTurnPoint '' Ioo (x j - r j) (x j + r j)) := by
  refine disjoint_image (hx.middle_subset i) (hx.middle_subset j) fun t hi hj ↦ ?_
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [hx.core_le h, hx.gap i, hi.2, hj.1]
  · linarith [hx.core_le h, hx.gap j, hj.2, hi.1]

/-- A core and a middle are disjoint. `db: circle-cuts` -/
theorem disjoint_core_middle (hx : IsCircleCuts x r) (i j : Fin n) :
    Disjoint (circleTurnPoint '' Ioo (x i + r i) (nextCut x i - r (i + 1)))
      (circleTurnPoint '' Ioo (x j - r j) (x j + r j)) := by
  refine disjoint_image (hx.core_subset i) (hx.middle_subset j) fun t hi hj ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · linarith [hx.core_le h, hi.2, hj.1]
  · linarith [hi.1, hj.2]
  · linarith [hx.core_le h, hx.gap j, hj.2, hi.1, hx.pos i]

/-! ### Arcs that miss the ends of the middles -/

/-- An arc around the cut `i` that misses the ends of its middle lies in the middle or in a
shoulder, and the shoulders lie in the two cores next to the cut.
`module: pasted-representation.cut_chart` -/
theorem middle_or_shoulder (hx : IsCircleCuts x r) {i : Fin n} {l : ℝ} (hl : l ≤ 1 / 8)
    (hleft : x (i - 1) + r (i - 1) ≤ nextCut x (i - 1) - l)
    (hright : x i + l ≤ nextCut x i - r (i + 1)) {I : ProperArc}
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - l) (x i + l))
    (hm : circleTurnPoint (x i - r i) ∉ I) (hp : circleTurnPoint (x i + r i) ∉ I) :
    (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - r i) (x i + r i) ∨
      ((I : Set (OnePoint ℝ)) ⊆ circleTurnPoint ''
          Ioo (x (i - 1) + r (i - 1)) (nextCut x (i - 1) - r (i - 1 + 1)) ∧
        (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - 1 / 8) (x i - r i)) ∨
      ((I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i + r i) (nextCut x i - r (i + 1)) ∧
        (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i + r i) (x i + 1 / 8)) := by
  have hr := hx.pos i
  have hs := hx.small i
  obtain ⟨p, hpI⟩ := I.isConnected.nonempty
  obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := hI hpI
  have hout {c : ℝ} (hc : c = x i - l ∨ c = x i + l) : circleTurnPoint c ∉ I := fun hc' ↦ by
    obtain ⟨s, ⟨hs₁, hs₂⟩, he⟩ := hI hc'
    have := circleTurnPoint_injOn_Ico (x i - l) ⟨hs₁.le, by linarith⟩
      (x₂ := c) (by rcases hc with rfl | rfl <;> constructor <;> linarith) he
    rcases hc with rfl | rfl <;> linarith
  rcases lt_trichotomy t (x i - r i) with h | rfl | h
  · have hsub : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - l) (x i - r i) :=
      ProperArc.le_ofTurnIoo_of_mem (by linarith) (by linarith) (hout (Or.inl rfl)) hm
        ⟨ht₁, h⟩ hpI
    refine Or.inr (Or.inl ⟨?_, hsub.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))⟩)
    rw [sub_add_cancel]
    refine hsub.trans ?_
    rintro _ ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
    rcases nextCut_sub_one x i with e | e <;> rw [e] at hleft ⊢
    · exact ⟨s, ⟨by linarith, hs₂⟩, rfl⟩
    · exact ⟨s + 1, ⟨by linarith, by linarith⟩, circleTurnPoint_periodic s⟩
  · exact absurd hpI hm
  · rcases lt_trichotomy t (x i + r i) with h' | rfl | h'
    · exact Or.inl (ProperArc.le_ofTurnIoo_of_mem (by linarith) (by linarith) hm hp ⟨h, h'⟩ hpI)
    · exact absurd hpI hp
    · have hsub : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i + r i) (x i + l) :=
        ProperArc.le_ofTurnIoo_of_mem (by linarith) (by linarith) hp (hout (Or.inr rfl))
          ⟨h', ht₂⟩ hpI
      exact Or.inr (Or.inr ⟨hsub.trans (image_mono (Ioo_subset_Ioo_right hright)),
        hsub.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))⟩)

/-! ### Short arcs -/

/-- There is a margin `δ` by which every middle can be enlarged inside the two shoulders of length
`1 / 8` and the two cores next to it. `module: pasted-representation.exists` -/
theorem exists_margin (hx : IsCircleCuts x r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, r i + δ ≤ 1 / 8 ∧ x i + (r i + δ) ≤ nextCut x i - r (i + 1) := by
  obtain ⟨i, hi⟩ := Finite.exists_min fun i ↦
    min (1 / 8 - r i) (nextCut x i - r (i + 1) - (x i + r i))
  refine ⟨_, lt_min (sub_pos.2 (hx.small i)) (sub_pos.2 (hx.gap i)), fun j ↦ ⟨?_, ?_⟩⟩
  · linarith [(hi j).trans (min_le_left _ _)]
  · linarith [(hi j).trans (min_le_right _ _)]

/-- An arc shorter than `δ` around the point at `c` lies over the turns closer to `c` than `δ`.
`db: short-arc` -/
theorem _root_.CftAnyons.ProperArc.IsShorterThan.subset_of_mem {I : ProperArc} {δ c : ℝ}
    (h : I.IsShorterThan δ) (hc : circleTurnPoint c ∈ I) :
    (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (c - δ) (c + δ) := by
  obtain ⟨a, b, hab, hb, hδ, rfl⟩ := h
  obtain ⟨s, ⟨hs₁, hs₂⟩, he⟩ := hc
  obtain ⟨k, rfl⟩ := exists_int_of_circleTurnPoint_eq he
  rintro _ ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
  refine ⟨u - k, ⟨by linarith, by linarith⟩, ?_⟩
  simpa using circleTurnPoint_periodic.sub_int_mul_eq k (x := u)

/-- An arc shorter than `δ` lies in a core or in a middle enlarged by `δ`.
`module: pasted-representation.exists` -/
theorem exists_core_or_wide_middle (hx : IsCircleCuts x r) {δ : ℝ} (hδ : 0 < δ) {I : ProperArc}
    (hI : I.IsShorterThan δ) :
    ∃ i, (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i + r i) (nextCut x i - r (i + 1)) ∨
      (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - (r i + δ)) (x i + (r i + δ)) := by
  by_cases hm : ∀ i, circleTurnPoint (x i - r i) ∉ I
  · by_cases hp : ∀ i, circleTurnPoint (x i + r i) ∉ I
    · obtain ⟨i, h | h⟩ := hx.exists_core_or_middle hm hp
      · exact ⟨i, Or.inl h⟩
      · exact ⟨i, Or.inr (h.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith))))⟩
    · obtain ⟨i, h⟩ := not_forall_not.1 hp
      refine ⟨i, Or.inr ((hI.subset_of_mem h).trans (image_mono (Ioo_subset_Ioo ?_ ?_)))⟩ <;>
        linarith [hx.pos i]
  · obtain ⟨i, h⟩ := not_forall_not.1 hm
    refine ⟨i, Or.inr ((hI.subset_of_mem h).trans (image_mono (Ioo_subset_Ioo ?_ ?_)))⟩ <;>
      linarith [hx.pos i]

end IsCircleCuts
end CftAnyons
