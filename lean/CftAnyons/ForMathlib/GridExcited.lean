/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

import CftAnyons.ForMathlib.GridInterval
import CftAnyons.ForMathlib.GridRouting

/-! # Excited occupation sets on a shifted integer grid

Counting and membership facts for an excited set `(F \ R) ∪ P`, where `F` is the grid of
labels of `ℤ + α` in `(-a, a]`, every changed label satisfies `w ≤ |j|`, and `P` lies in the
wider window `(-2a, 2a]`: every label has `|j| ≤ 2a - w`, the set of labels with
`|j| < w` is closed under negation and contains `0` exactly at `α = 1`, and its positive
labels are counted by the small labels of a second grid.
-/

@[expose] public section

/-- Every label of an excited set `(F \ R) ∪ P` satisfies `|j| ≤ 2a - w`. -/
theorem abs_le_of_mem_excited {a : ℕ} {α w : ℝ} (hα : 0 < α ∧ α ≤ 1) (hwa : w ≤ (a : ℝ))
    {R P : Finset ℝ} (hP : ∀ j ∈ P, |j| ≤ 2 * (a : ℝ) - w)
    {j : ℝ} (hj : j ∈ ((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P) :
    |j| ≤ 2 * (a : ℝ) - w := by
  rcases Finset.mem_union.mp hj with hj | hj
  · obtain ⟨-, h1, h2⟩ := (Finset.mem_image_gridLabel_iff hα).mp (Finset.mem_sdiff.mp hj).1
    have hle : |j| ≤ (a : ℝ) := abs_le.mpr ⟨by linarith, h2⟩
    linarith
  · exact hP j hj

/-- Negation preserves the underlying set `(F \ R) ∪ P` at labels with `|j| < w`. -/
theorem neg_mem_excited {a : ℕ} {α w : ℝ} (hα : 0 < α ∧ α ≤ 1) (hwa : w ≤ (a : ℝ))
    {R P : Finset ℝ} (hRw : ∀ j ∈ R, w ≤ |j|)
    {j : ℝ} (hg : ∃ t : ℤ, -j = t + α) (hj : |j| < w) :
    -j ∈ ((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P := by
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
  · rw [Finset.mem_image_gridLabel_iff hα]
    have hlt := abs_lt.mp hj
    exact ⟨hg, by linarith, by linarith⟩
  · intro hjR
    have hle := hRw _ hjR
    rw [abs_neg] at hle
    linarith

/-- At `α = 1`, the label `0` lies in `(F \ R) ∪ P`. -/
theorem zero_mem_excited {a : ℕ} {α w : ℝ} (hα : 0 < α ∧ α ≤ 1) (ha : (0 : ℝ) < a)
    (hw0 : 0 < w) {R P : Finset ℝ} (hRw : ∀ j ∈ R, w ≤ |j|) (hα1 : α = 1) :
    (0 : ℝ) ∈ ((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P := by
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
  · rw [Finset.mem_image_gridLabel_iff hα]
    exact ⟨⟨-1, by rw [hα1]; norm_num⟩, by linarith, by linarith⟩
  · intro hjR
    have hle := hRw _ hjR
    rw [abs_zero] at hle
    linarith

/-- The labels of an excited set with `|j| < w` are closed under negation. -/
theorem neg_mem_filter_abs_lt_excited {a : ℕ} {α w : ℝ} (hα : 0 < α ∧ α ≤ 1) (hwa : w ≤ (a : ℝ))
    {R P : Finset ℝ} (hRw : ∀ j ∈ R, w ≤ |j|)
    (hg : ∀ j ∈ ((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P,
      ∃ t : ℤ, -j = t + α) :
    ∀ j ∈ (((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P).filter
        (fun j ↦ |j| < w),
      -j ∈ (((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P).filter
        (fun j ↦ |j| < w) := by
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨neg_mem_excited hα hwa hRw (hg j hj.1) hj.2, abs_neg j ▸ hj.2⟩

/-- Zero lies among the labels of an excited set with `|j| < w` if and only if `α = 1`. -/
theorem zero_mem_filter_abs_lt_excited_iff {a : ℕ} {α w : ℝ} (hα : α = 1 / 2 ∨ α = 1)
    (ha : (0 : ℝ) < a) (hw0 : 0 < w) {R P : Finset ℝ} (hRw : ∀ j ∈ R, w ≤ |j|)
    (hg : ∀ j ∈ ((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P,
      ∃ t : ℤ, j = t + α) :
    ((0 : ℝ) ∈ (((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P).filter
        (fun j ↦ |j| < w)) ↔ α = 1 :=
  ⟨fun h0 ↦ eq_one_of_exists_int_add_zero hα (hg 0 (Finset.mem_filter.mp h0).1),
    fun hα1 ↦ Finset.mem_filter.mpr ⟨zero_mem_excited (alpha_facts hα) ha hw0 hRw hα1,
      by simpa using hw0⟩⟩

/-- Every label of an excited set `(F \ R) ∪ P` lies in `ℤ + α`. -/
theorem exists_int_add_of_mem_excited {a : ℕ} {α : ℝ} (hα : 0 < α ∧ α ≤ 1)
    {R P : Finset ℝ} (hP : ∀ j ∈ P, ∃ k : ℤ, j = k + α) {j : ℝ}
    (hj : j ∈ ((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P) :
    ∃ k : ℤ, j = k + α := by
  rcases Finset.mem_union.mp hj with hj | hj
  · exact ((Finset.mem_image_gridLabel_iff hα).mp (Finset.mem_sdiff.mp hj).1).1
  · exact hP j hj

/-- The sum of a transition function over a symmetric finset, with the zero term recorded
by a proposition. -/
theorem sum_transition_filter_eq {s : Finset ℝ} (hsymm : ∀ x ∈ s, -x ∈ s) {G : ℝ → ℝ}
    (hG : ∀ x, G (-x) = 1 - G x) {P : Prop} [Decidable P] (h0 : ((0 : ℝ) ∈ s) ↔ P) :
    ∑ j ∈ s, G j = ((s.filter (fun j ↦ 0 < j)).card : ℝ) + (if P then (1 : ℝ) else 0) / 2 := by
  have h := Finset.sum_eq_card_filter_pos s hsymm G hG
  rw [h]
  by_cases hP : P
  · rw [ite_eq_left (h0.mpr hP), ite_eq_left hP]
  · rw [ite_eq_right (fun hh ↦ hP (h0.mp hh)), ite_eq_right hP]
    norm_num

/-- The labels `α - n + k` below `-n + w` are counted by the positive labels of
`|j| < w` in an excited set, via `k ↦ (α - n + k) + n`. -/
theorem card_filter_gridLabel_sub_lt {a n : ℕ} {α w : ℝ} (hα : 0 < α ∧ α ≤ 1)
    (_hw0 : 0 < w) (hwa : w ≤ (a : ℝ)) (hwn : w ≤ (n : ℝ))
    {R P : Finset ℝ} (hRw : ∀ j ∈ R, w ≤ |j|)
    (hP : ∀ j ∈ P, ∃ k : ℤ, j = k + α) :
    (Finset.univ.filter (fun k : Fin (2 * n) ↦ α - (n : ℝ) + (k : ℕ) < -(n : ℝ) + w)).card =
      ((((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P).filter
        (fun j ↦ |j| < w) |>.filter (fun j ↦ 0 < j)).card := by
  set W : Finset ℝ := Finset.univ.image fun k : Fin (2 * n) ↦ α - (n : ℝ) + (k : ℕ) with hWdef
  have hWcard : W.card = 2 * n := Finset.card_image_gridLabel
  have memW : ∀ {j : ℝ}, j ∈ W ↔ (∃ t : ℤ, j = t + α) ∧ -(n : ℝ) < j ∧ j ≤ (n : ℝ) :=
    fun {j} ↦ Finset.mem_image_gridLabel_iff hα
  have hqk : ∀ {y : ℝ} (hy : y ∈ W),
      α - (n : ℝ) + (((W.orderIsoOfFin hWcard).symm ⟨y, hy⟩ : Fin (2 * n)) : ℕ) = y :=
    fun hy ↦ Finset.gridLabel_orderIsoOfFin_symm_apply hWcard hy
  have hqinj : Function.Injective (fun k : Fin (2 * n) ↦ α - (n : ℝ) + (k : ℕ)) :=
    Finset.strictMono_gridLabel.injective
  have hqbounds : ∀ k : Fin (2 * n), -(n : ℝ) < α - (n : ℝ) + (k : ℕ) ∧
      α - (n : ℝ) + (k : ℕ) ≤ (n : ℝ) := by
    intro k
    have hmem : α - (n : ℝ) + (k : ℕ) ∈ W :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    exact ⟨(memW.mp hmem).2.1, (memW.mp hmem).2.2⟩
  have hAgrid : ∀ j ∈ ((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P,
      ∃ k : ℤ, j = k + α := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact ((Finset.mem_image_gridLabel_iff hα).mp (Finset.mem_sdiff.mp hj).1).1
    · exact hP j hj
  have hna : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  refine Finset.card_bij (fun k _ ↦ α - (n : ℝ) + (k : ℕ) + (n : ℝ)) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨hq1, hq2⟩ := hqbounds k
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨?_, ?_⟩, by linarith⟩
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · rw [Finset.mem_image_gridLabel_iff hα]
        obtain ⟨t, ht⟩ := grid_add_int (exists_int_add_gridLabel k) (n : ℤ)
        exact ⟨⟨t, by push_cast at ht; linarith⟩, by linarith, by linarith [hk.2]⟩
      · intro hjR
        have hle := hRw _ hjR
        rw [abs_of_pos (by linarith : (0 : ℝ) < α - (n : ℝ) + (k : ℕ) + (n : ℝ))] at hle
        linarith [hk.2]
    · rw [abs_of_pos (by linarith : (0 : ℝ) < α - (n : ℝ) + (k : ℕ) + (n : ℝ))]
      linarith [hk.2]
  · intro a _ b _ h
    apply hqinj
    linarith
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_filter] at hj
    obtain ⟨⟨hjA, hjabs⟩, hjpos⟩ := hj
    have hmemW : j - (n : ℝ) ∈ W := by
      rw [memW]
      obtain ⟨t, ht⟩ := grid_add_int (hAgrid j hjA) (-(n : ℤ))
      have hlt := abs_lt.mp hjabs
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact ⟨⟨t, by push_cast at ht; linarith⟩, by linarith, by linarith⟩
    refine ⟨(W.orderIsoOfFin hWcard).symm ⟨j - (n : ℝ), hmemW⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hqk hmemW]
      have hlt := abs_lt.mp hjabs
      linarith
    · rw [hqk hmemW, sub_add_cancel]

/-- A rotated grid label past `n - w`, shifted back by `n`, lies in the `|j| < w` part of
an excited set. -/
theorem threshold_rotate_sub_mem_filter {a n : ℕ} {α w : ℝ} (hα : 0 < α ∧ α ≤ 1)
    (hw0 : 0 < w) (hwn : w ≤ 2 * (n : ℝ)) (hwa : w ≤ (a : ℝ))
    {g : ℝ → ℝ} (hg : ∀ x, g x = if x < -(n : ℝ) + w then x + 2 * (n : ℝ) else x)
    {R P : Finset ℝ} (hRw : ∀ j ∈ R, w ≤ |j|) {k : Fin (2 * n)}
    (h : (n : ℝ) - w < g (α - (n : ℝ) + (k : ℕ))) :
    g (α - (n : ℝ) + (k : ℕ)) - (n : ℝ) ∈
      (((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P).filter
        (fun j ↦ |j| < w) := by
  have hmem : α - (n : ℝ) + (k : ℕ) ∈
      Finset.univ.image (fun i : Fin (2 * n) ↦ α - (n : ℝ) + (i : ℕ)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  obtain ⟨-, hq1, hq2⟩ := (Finset.mem_image_gridLabel_iff hα).mp hmem
  obtain ⟨hr1, hr2⟩ := threshold_rotate_range hg hw0 hwn hq1 hq2
  have habsj : |g (α - (n : ℝ) + (k : ℕ)) - (n : ℝ)| < w :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩), habsj⟩
  · rw [Finset.mem_image_gridLabel_iff hα]
    obtain ⟨t, ht⟩ := grid_add_int
      (exists_int_add_threshold_rotate hg (exists_int_add_gridLabel k)) (-(n : ℤ))
    have hlt2 := abs_lt.mp habsj
    exact ⟨⟨t, by push_cast at ht; linarith⟩, by linarith, by linarith⟩
  · intro hjR
    have hle := hRw _ hjR
    linarith [habsj]
