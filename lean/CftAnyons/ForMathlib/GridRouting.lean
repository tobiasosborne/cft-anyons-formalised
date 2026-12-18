/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

import CftAnyons.ForMathlib.GridInterval

/-! # Routing real labels by a threshold shift

Two piecewise translations of real labels: the threshold shift `j ↦ j - D` for `j < w` and
`j + D` otherwise, and the rotation `x ↦ x + 2D` for `x < -D + w` and `x` otherwise. The
shift is strictly monotone and misses the interval `[-D + w, D + w)`, in which the rotation
is the identity on a second copy of the labels; the rotation of a strictly monotone family
in `(-D, D]` has `m * (2n - m)` inversions, where `m` counts the labels below `-D + w`.
-/

@[expose] public section

/-- The threshold shift `j ↦ j - D` for `j < w`, `j + D` otherwise, is strictly monotone
for `0 ≤ D`. -/
theorem strictMono_of_threshold_shift {f : ℝ → ℝ} {D w : ℝ}
    (hf : ∀ j, f j = if j < w then j - D else j + D) (hD : 0 ≤ D) : StrictMono f := by
  intro a b hab
  rw [hf, hf]
  split_ifs with h1 h2 h2 <;> linarith

/-- The threshold shift misses the interval `[-D + w, D + w)`. -/
theorem threshold_shift_ne {f : ℝ → ℝ} {D w : ℝ}
    (hf : ∀ j, f j = if j < w then j - D else j + D) {x y : ℝ}
    (hy1 : -D + w ≤ y) (hy2 : y < D + w) : f x ≠ y := by
  intro hcon
  rw [hf] at hcon
  split_ifs at hcon with h
  · linarith
  · have hge : w ≤ x := not_lt.mp h
    linarith

/-- The rotation `x ↦ x + 2D` for `x < -D + w`, `x` otherwise, sends `(-D, D]` into
`[-D + w, D + w)`. -/
theorem threshold_rotate_range {g : ℝ → ℝ} {D w : ℝ}
    (hg : ∀ x, g x = if x < -D + w then x + 2 * D else x)
    (hw0 : 0 < w) (hwD : w ≤ 2 * D) {x : ℝ} (h1 : -D < x) (h2 : x ≤ D) :
    -D + w ≤ g x ∧ g x < D + w := by
  rw [hg]
  split_ifs with h <;> constructor <;> linarith

/-- The rotation is injective on labels in `(-D, D]`. -/
theorem threshold_rotate_inj {g : ℝ → ℝ} {D w : ℝ}
    (hg : ∀ x, g x = if x < -D + w then x + 2 * D else x) {x y : ℝ}
    (hx1 : -D < x) (hx2 : x ≤ D) (hy1 : -D < y) (hy2 : y ≤ D) (h : g x = g y) :
    x = y := by
  rw [hg, hg] at h
  split_ifs at h <;> linarith

/-- Rotating the sign shift `j ↦ j - D` for `j > 0`, `j + D` otherwise, gives `j + D` for
`|j| < w ≤ D`. -/
theorem threshold_rotate_sign_shift {D w : ℝ} (hwD : w ≤ D) {g f : ℝ → ℝ}
    (hg : ∀ x, g x = if x < -D + w then x + 2 * D else x)
    (hf : ∀ j, f j = if 0 < j then j - D else j + D) {j : ℝ} (hj : |j| < w) :
    g (f j) = j + D := by
  have hlt := abs_lt.mp hj
  rw [hg, hf]
  by_cases hj0 : 0 < j
  · rw [ite_eq_left hj0, ite_eq_left (by linarith)]
    ring
  · rw [ite_eq_right hj0, ite_eq_right (not_lt.mpr (by linarith))]

/-- The sign shift is injective on `(-w, w)` for `w ≤ D`. -/
theorem sign_shift_injOn {D w : ℝ} (hwD : w ≤ D) {j j' : ℝ} (hj : |j| < w) (hj' : |j'| < w)
    (h : (if 0 < j then j - D else j + D) = if 0 < j' then j' - D else j' + D) :
    j = j' := by
  have hlt := abs_lt.mp hj
  have hlt' := abs_lt.mp hj'
  by_cases hj0 : 0 < j <;> by_cases hj'0 : 0 < j' <;> split_ifs at h <;> linarith

/-- The sign shift sends a label of `ℤ + α` with `|j| < w ≤ n` into the grid of labels of
`ℤ + α` in `(-n, n]`. -/
theorem sign_shift_mem_image_gridLabel {n : ℕ} {α w : ℝ} (hα : 0 < α ∧ α ≤ 1)
    (hwD : w ≤ (n : ℝ)) {f : ℝ → ℝ}
    (hf : ∀ j, f j = if 0 < j then j - (n : ℝ) else j + (n : ℝ))
    {j : ℝ} (hg : ∃ k : ℤ, j = k + α) (hj : |j| < w) :
    f j ∈ Finset.univ.image (fun k : Fin (2 * n) ↦ α - (n : ℝ) + (k : ℕ)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlt := abs_lt.mp hj
  rw [Finset.mem_image_gridLabel_iff hα, hf]
  by_cases hj0 : 0 < j
  · rw [ite_eq_left hj0]
    obtain ⟨k, hk⟩ := hg
    exact ⟨⟨k - n, by rw [hk]; push_cast; ring⟩, by linarith, by linarith⟩
  · rw [ite_eq_right hj0]
    obtain ⟨k, hk⟩ := hg
    exact ⟨⟨k + n, by rw [hk]; push_cast; ring⟩, by linarith, by linarith⟩

/-- Cross terms between a family in `[-D + w, D + w)` and a threshold-shifted family count
only the indices at or above the threshold. -/
theorem card_filter_cross_threshold {p m : ℕ} {u : Fin p → ℝ} {g : Fin m → ℝ} {f : ℝ → ℝ}
    {D w : ℝ} (hf : ∀ j, f j = if j < w then j - D else j + D)
    (hg : ∀ k, -D + w ≤ g k ∧ g k < D + w) :
    ((Finset.univ ×ˢ Finset.univ).filter
        fun ij : Fin p × Fin m ↦ g ij.2 < f (u ij.1)).card =
      (Finset.univ.filter (fun i ↦ w ≤ u i)).card * m := by
  have hset : (Finset.univ ×ˢ Finset.univ).filter
        (fun ij : Fin p × Fin m ↦ g ij.2 < f (u ij.1)) =
      (Finset.univ.filter (fun i ↦ w ≤ u i)) ×ˢ Finset.univ := by
    ext ⟨i, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true]
    obtain ⟨hr1, hr2⟩ := hg k
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      rw [hf, ite_eq_left hlt] at h
      linarith
    · intro h
      rw [hf, ite_eq_right (not_lt.mpr h)]
      linarith
  rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- The inversions of the rotation of a strictly monotone family in `(-n, n]`: if `m`
labels lie below `-n + w`, there are `m * (2n - m)`. -/
theorem card_inversions_threshold_rotate {n : ℕ} {w : ℝ} {q : Fin (2 * n) → ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, g x = if x < -(n : ℝ) + w then x + 2 * (n : ℝ) else x)
    (hqmono : StrictMono q) (hqbounds : ∀ k, -(n : ℝ) < q k ∧ q k ≤ (n : ℝ)) :
    ((Finset.univ.sigma fun b : Fin (2 * n) ↦ Finset.Iio b).filter
        fun ab ↦ g (q ab.1) < g (q ab.2)).card =
      (Finset.univ.filter (fun k ↦ q k < -(n : ℝ) + w)).card *
        (2 * n - (Finset.univ.filter (fun k ↦ q k < -(n : ℝ) + w)).card) := by
  have hbij : ((Finset.univ.sigma fun b : Fin (2 * n) ↦ Finset.Iio b).filter
        fun ab ↦ g (q ab.1) < g (q ab.2)).card =
      ((Finset.univ.filter (fun k ↦ q k < -(n : ℝ) + w)) ×ˢ
        (Finset.univ.filter (fun k ↦ ¬ q k < -(n : ℝ) + w))).card := by
    refine Finset.card_bij (fun ab _ ↦ (ab.2, ab.1)) ?_ ?_ ?_
    · intro ab hab
      obtain ⟨hmem, hineq⟩ := Finset.mem_filter.mp hab
      have hlt : ab.2 < ab.1 := Finset.mem_Iio.mp (Finset.mem_sigma.mp hmem).2
      have hmono : q ab.2 < q ab.1 := hqmono hlt
      obtain ⟨hq1a, hq2a⟩ := hqbounds ab.2
      obtain ⟨hq1b, hq2b⟩ := hqbounds ab.1
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _, ?_⟩
      · by_contra hna
        rw [hg, hg, ite_eq_right hna] at hineq
        split_ifs at hineq with hb
        · linarith
        · linarith
      · intro hbU
        rw [hg, hg, ite_eq_left hbU] at hineq
        split_ifs at hineq with ha
        · linarith
        · linarith
    · rintro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h
      have h1 : a₁ = a₂ := congrArg Prod.fst h
      have h2 : b₁ = b₂ := congrArg Prod.snd h
      cases h1
      cases h2
      rfl
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hab
      obtain ⟨⟨-, ha⟩, -, hb⟩ := hab
      have hlt : a < b := by
        by_contra hle
        push Not at hle
        have hle2 := hqmono.monotone hle
        linarith
      refine ⟨⟨b, a⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_Iio.mpr hlt⟩, ?_⟩, rfl⟩
      obtain ⟨hq1a, hq2a⟩ := hqbounds a
      obtain ⟨hq1b, hq2b⟩ := hqbounds b
      rw [hg, hg, ite_eq_left ha, ite_eq_right hb]
      linarith
  have hnot : (Finset.univ.filter (fun k ↦ ¬ q k < -(n : ℝ) + w)).card =
      2 * n - (Finset.univ.filter (fun k ↦ q k < -(n : ℝ) + w)).card := by
    have h := Finset.card_filter_add_card_filter_not
      (fun k : Fin (2 * n) ↦ q k < -(n : ℝ) + w) (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [hbij, Finset.card_product, hnot]

/-- The threshold shift sends `(FA \ R) ∪ P` into `(FB \ R.image r) ∪ P.image r` when it
sends `FA` into `FB` and agrees with `r` on `R ∪ P`. -/
theorem threshold_shift_mem {FA FB R P : Finset ℝ} {f r : ℝ → ℝ}
    (hfr : ∀ j ∈ R ∪ P, f j = r j) (hfmono : Function.Injective f)
    (hfB : ∀ {j : ℝ}, j ∈ FA → f j ∈ FB) {j : ℝ} (hj : j ∈ (FA \ R) ∪ P) :
    f j ∈ (FB \ R.image r) ∪ P.image r := by
  rcases Finset.mem_union.mp hj with hj | hj
  · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hfB (Finset.mem_sdiff.mp hj).1, ?_⟩)
    intro hcon
    obtain ⟨j', hj'R, hjj'⟩ := Finset.mem_image.mp hcon
    have hjj'2 : f j' = f j := by rw [hfr j' (Finset.mem_union_left _ hj'R), hjj']
    exact (Finset.mem_sdiff.mp hj).2 (hfmono hjj'2 ▸ hj'R)
  · refine Finset.mem_union_right _ ?_
    rw [hfr j (Finset.mem_union_right _ hj)]
    exact Finset.mem_image_of_mem r hj

/-- A label of `FB` in `[-D + w, D + w)` is not in the image under `r` of a set `R` of
labels with `|j| ≥ w`, when `r` agrees with the threshold shift on `R`. -/
theorem threshold_rotate_mem {FB R : Finset ℝ} {f r : ℝ → ℝ} {D w : ℝ} (hw0 : 0 < w)
    (hf : ∀ j, f j = if j < w then j - D else j + D)
    (hfr : ∀ j ∈ R, f j = r j) (habs : ∀ j ∈ R, w ≤ j ∨ j ≤ -w)
    {y : ℝ} (hy : y ∈ FB) (hr1 : -D + w ≤ y) (hr2 : y < D + w) :
    y ∈ FB \ R.image r := by
  refine Finset.mem_sdiff.mpr ⟨hy, ?_⟩
  intro hcon
  obtain ⟨j, hjR, hjj⟩ := Finset.mem_image.mp hcon
  have hfjy : f j = y := by rw [hfr j hjR, hjj]
  rcases habs j hjR with hj0 | hj0
  · rw [hf, ite_eq_right (not_lt.mpr hj0)] at hfjy
    linarith
  · have hjw : j < w := by linarith
    rw [hf, ite_eq_left hjw] at hfjy
    linarith

/-- A label with `w ≤ |j|` lies at or above `w`, or at or below `-w`. -/
theorem le_or_le_neg_of_le_abs {w j : ℝ} (h : w ≤ |j|) : w ≤ j ∨ j ≤ -w := by
  rcases abs_choice j with h' | h' <;> rw [h'] at h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Outside `(-w, w)`, the threshold shift agrees with the sign shift. -/
theorem threshold_shift_eq_sign_shift {f r : ℝ → ℝ} {D w : ℝ} (hw0 : 0 < w)
    (hf : ∀ j, f j = if j < w then j - D else j + D)
    (hr : ∀ j, r j = if 0 < j then j + D else j - D) {j : ℝ} (h : w ≤ j ∨ j ≤ -w) :
    f j = r j := by
  rcases h with hj0 | hj0
  · rw [hf, ite_eq_right (not_lt.mpr hj0), hr, ite_eq_left (by linarith)]
  · have hjw : j < w := by linarith
    rw [hf, ite_eq_left hjw, hr, ite_eq_right (by linarith)]

/-- The rotation by `2n` preserves the grid `ℤ + α`. -/
theorem exists_int_add_threshold_rotate {n : ℕ} {α w : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, g x = if x < -(n : ℝ) + w then x + 2 * (n : ℝ) else x) {x : ℝ}
    (hx : ∃ t : ℤ, x = t + α) : ∃ t : ℤ, g x = t + α := by
  rw [hg]
  split_ifs with h
  · obtain ⟨k, hk⟩ := grid_add_int hx (2 * (n : ℤ))
    refine ⟨k, ?_⟩
    push_cast at hk
    linarith
  · exact hx

/-- The sign shift `j ↦ j + D` for `j > 0`, `j - D` otherwise, is injective for `0 ≤ D`. -/
theorem sign_shift_injective {r : ℝ → ℝ} {D : ℝ}
    (hr : ∀ j, r j = if 0 < j then j + D else j - D) (hD : 0 ≤ D) :
    Function.Injective r := by
  intro x y hxy
  rw [hr, hr] at hxy
  split_ifs at hxy <;> linarith

/-- The threshold shift by `n` sends the grid labels in `(-a, a]` into those in `(-b, b]`,
for `a + n = b`. -/
theorem threshold_shift_mem_image_gridLabel {a b n : ℕ} {α w : ℝ} (hα : 0 < α ∧ α ≤ 1)
    (habD : (a : ℝ) + (n : ℝ) = (b : ℝ)) {f : ℝ → ℝ}
    (hf : ∀ j, f j = if j < w then j - (n : ℝ) else j + (n : ℝ))
    {j : ℝ} (hj : j ∈ Finset.univ.image (fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ))) :
    f j ∈ Finset.univ.image (fun k : Fin (2 * b) ↦ α - (b : ℝ) + (k : ℕ)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  obtain ⟨hg, h1, h2⟩ := (Finset.mem_image_gridLabel_iff hα).mp hj
  rw [Finset.mem_image_gridLabel_iff hα]
  refine ⟨?_, by rw [hf]; split_ifs <;> linarith, by rw [hf]; split_ifs <;> linarith⟩
  by_cases hjw : j < w
  · obtain ⟨k, hk⟩ := grid_add_int hg (-(n : ℤ))
    exact ⟨k, by rw [hf, ite_eq_left hjw]; push_cast at hk; linarith⟩
  · obtain ⟨k, hk⟩ := grid_add_int hg (n : ℤ)
    exact ⟨k, by rw [hf, ite_eq_right hjw]; push_cast at hk; linarith⟩

/-- Routing an excited set by the sign shift into the wider grid adds `2n` labels. -/
theorem card_routed_excited {a b n : ℕ} {α : ℝ} (hα : 0 < α ∧ α ≤ 1)
    (ha : (0 : ℝ) < a) (_hb : (0 : ℝ) < b) (hn : (0 : ℝ) < n)
    (habD : (a : ℝ) + (n : ℝ) = (b : ℝ)) (_hab : (a : ℝ) < b) (hab2 : 2 * b = 2 * a + 2 * n)
    {R P : Finset ℝ} {r : ℝ → ℝ}
    (hr : ∀ j, r j = if 0 < j then j + (n : ℝ) else j - (n : ℝ))
    (hR : ∀ j ∈ R, (∃ k : ℤ, j = k + α) ∧ -(a : ℝ) < j ∧ j ≤ (a : ℝ))
    (hP : ∀ j ∈ P, (∃ k : ℤ, j = k + α) ∧ -(2 * (a : ℝ)) < j ∧ j ≤ 2 * (a : ℝ) ∧
      (j ≤ -(a : ℝ) ∨ (a : ℝ) < j)) :
    (((Finset.univ.image fun k : Fin (2 * b) ↦ α - (b : ℝ) + (k : ℕ)) \ R.image r) ∪
        P.image r).card =
      (((Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ)) \ R) ∪ P).card +
        2 * n := by
  set FA : Finset ℝ := Finset.univ.image fun k : Fin (2 * a) ↦ α - (a : ℝ) + (k : ℕ) with hFA
  set FB : Finset ℝ := Finset.univ.image fun k : Fin (2 * b) ↦ α - (b : ℝ) + (k : ℕ) with hFB
  have hFAcard : FA.card = 2 * a := Finset.card_image_gridLabel
  have hFBcard : FB.card = 2 * b := Finset.card_image_gridLabel
  have memFA : ∀ {j : ℝ}, j ∈ FA ↔ (∃ t : ℤ, j = t + α) ∧ -(a : ℝ) < j ∧ j ≤ (a : ℝ) :=
    fun {j} ↦ Finset.mem_image_gridLabel_iff hα
  have memFB : ∀ {j : ℝ}, j ∈ FB ↔ (∃ t : ℤ, j = t + α) ∧ -(b : ℝ) < j ∧ j ≤ (b : ℝ) :=
    fun {j} ↦ Finset.mem_image_gridLabel_iff hα
  have hr_inj : Function.Injective r := sign_shift_injective hr hn.le
  have hRsub : R ⊆ FA := fun j hj ↦ memFA.mpr (hR j hj)
  have hPdisj : Disjoint P FA := by
    refine Finset.disjoint_left.mpr fun j hjP hjF ↦ ?_
    obtain ⟨-, h₁, h₂⟩ := memFA.mp hjF
    obtain ⟨-, -, -, h₃ | h₃⟩ := hP j hjP <;> linarith
  have hrRsub : R.image r ⊆ FB := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hg, h₁, h₂⟩ := hR j hj
    rw [memFB]
    by_cases hj0 : 0 < j
    · have hg' : ∃ k : ℤ, r j = k + α := by
        obtain ⟨k, hk⟩ := grid_add_int hg (n : ℤ)
        refine ⟨k, ?_⟩
        rw [hr, ite_eq_left hj0]
        push_cast at hk
        linarith
      exact ⟨hg', by rw [hr, ite_eq_left hj0]; linarith, by
        rw [hr, ite_eq_left hj0]; linarith⟩
    · have hg' : ∃ k : ℤ, r j = k + α := by
        obtain ⟨k, hk⟩ := grid_add_int hg (-(n : ℤ))
        refine ⟨k, ?_⟩
        rw [hr, ite_eq_right hj0]
        push_cast at hk
        linarith
      exact ⟨hg', by rw [hr, ite_eq_right hj0]; linarith, by
        rw [hr, ite_eq_right hj0]; linarith⟩
  have hrPdisj : Disjoint (P.image r) FB := by
    refine Finset.disjoint_left.mpr fun z hzP hzF ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzP
    obtain ⟨-, h₁, h₂⟩ := memFB.mp hzF
    obtain ⟨-, -, -, h₃ | h₃⟩ := hP j hj
    · have hj0 : ¬ 0 < j := by linarith
      rw [hr, ite_eq_right hj0] at h₁
      linarith
    · have hj0 : 0 < j := by linarith
      rw [hr, ite_eq_left hj0] at h₂
      linarith
  have hcardA : ((FA \ R) ∪ P).card = 2 * a - R.card + P.card := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono Finset.sdiff_subset le_rfl hPdisj.symm),
      Finset.card_sdiff, Finset.inter_eq_left.mpr hRsub, hFAcard]
  have hcardA' : ((FB \ R.image r) ∪ P.image r).card = 2 * b - R.card + P.card := by
    rw [Finset.card_union_of_disjoint
        (Disjoint.mono Finset.sdiff_subset le_rfl hrPdisj.symm), Finset.card_sdiff,
      Finset.inter_eq_left.mpr hrRsub, hFBcard, Finset.card_image_of_injective _ hr_inj,
      Finset.card_image_of_injective _ hr_inj]
  have hRle : R.card ≤ 2 * a := by
    have hle := Finset.card_le_card hRsub
    rwa [hFAcard] at hle
  rw [hcardA', hcardA]
  omega

/-- A value that is routed to `vec (j + s)` for `w ≤ j ≤ 2a - w` and to `vec (j - s)` for
`-2a + w ≤ j ≤ -w` equals `vec (f j)` for the threshold shift `f` at every label with
`w ≤ |j| ≤ 2a - w`. -/
theorem eq_threshold_shift_of_routed {V : Type*} {vec : ℝ → V} {y : V} {f : ℝ → ℝ}
    {w s a j : ℝ} (hw : 0 < w) (hf : ∀ j, f j = if j < w then j - s else j + s)
    (hpos : w ≤ j → j ≤ 2 * a - w → y = vec (j + s))
    (hneg : -2 * a + w ≤ j → j ≤ -w → y = vec (j - s))
    (hjw : w ≤ |j|) (hjb : |j| ≤ 2 * a - w) : y = vec (f j) := by
  by_cases hj0 : j ≤ 0
  · have h1 : -2 * a + w ≤ j := by
      have hle : -j ≤ 2 * a - w := le_trans (neg_le_abs j) hjb
      linarith
    have h2 : j ≤ -w := by
      have hge : w ≤ -j := by rwa [abs_of_nonpos hj0] at hjw
      linarith
    rw [hneg h1 h2, hf, ite_eq_left (by linarith)]
  · have hposj : 0 < j := not_le.mp hj0
    have h1 : w ≤ j := by rwa [abs_of_pos hposj] at hjw
    have h2 : j ≤ 2 * a - w := by rwa [abs_of_pos hposj] at hjb
    rw [hpos h1 h2, hf, ite_eq_right (not_lt.mpr h1)]

/-- A function of period `2s` takes the same value at a label and at its threshold
rotation. -/
theorem apply_threshold_rotate_of_add_two_mul {V : Type*} {F : ℝ → V} {s w : ℝ}
    {ρ : ℝ → ℝ} (hρ : ∀ x, ρ x = if x < -s + w then x + 2 * s else x)
    (hF : ∀ x, F (x + 2 * s) = F x) (x : ℝ) : F (ρ x) = F x := by
  rw [hρ]
  split_ifs
  · exact hF x
  · rfl

/-- A function of period `2s` takes the same value at the sign shift of a label and at
the label shifted up by `s`. -/
theorem apply_sign_shift_of_add_two_mul {V : Type*} {F : ℝ → V} {s : ℝ} {x : ℝ → ℝ}
    (hx : ∀ j, x j = if 0 < j then j - s else j + s) (hF : ∀ y, F (y + 2 * s) = F y)
    (j : ℝ) : F (x j) = F (j + s) := by
  rw [hx]
  split_ifs
  · have e : j + s = (j - s) + 2 * s := by ring
    rw [e, hF]
  · rfl
