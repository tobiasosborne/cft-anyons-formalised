/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-! # A shifted integer grid in an interval, as a finset

For `0 < α ≤ 1` and `m : ℕ`, the finset of labels `α - m + k` for `k < 2m` is exactly the set
of `j ∈ ℤ + α` with `-m < j ≤ m`, and its increasing enumeration is `k ↦ α - m + k`.
-/

@[expose] public section

open scoped BigOperators

namespace Finset

variable {m : ℕ} {α : ℝ}

/-- The labels `α - m + k`, for `k < 2m`, are strictly increasing in `k`. -/
theorem strictMono_gridLabel :
    StrictMono (fun k : Fin (2 * m) ↦ α - (m : ℝ) + (k : ℕ)) := by
  intro a b hab
  simp only
  have hcast : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
  linarith

/-- The finset of labels `α - m + k`, for `k < 2m`, has `2m` elements. -/
theorem card_image_gridLabel :
    (Finset.univ.image (fun k : Fin (2 * m) ↦ α - (m : ℝ) + (k : ℕ))).card = 2 * m := by
  rw [Finset.card_image_of_injOn strictMono_gridLabel.injective.injOn, Finset.card_univ,
    Fintype.card_fin]

/-- For `0 < α ≤ 1`, the labels `α - m + k`, for `k < 2m`, are exactly the elements of
`ℤ + α` in the interval `(-m, m]`. -/
theorem mem_image_gridLabel_iff (hα : 0 < α ∧ α ≤ 1) {j : ℝ} :
    j ∈ Finset.univ.image (fun k : Fin (2 * m) ↦ α - (m : ℝ) + (k : ℕ)) ↔
      (∃ t : ℤ, j = t + α) ∧ -(m : ℝ) < j ∧ j ≤ (m : ℝ) := by
  obtain ⟨hα0, hα1⟩ := hα
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    have hk : (k : ℕ) < 2 * m := k.isLt
    refine ⟨⟨(k : ℤ) - m, ?_⟩, ?_, ?_⟩
    · push_cast
      ring
    · have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      linarith
    · have hkm : ((k : ℕ) : ℝ) ≤ 2 * (m : ℝ) - 1 := by
        have h1 : (k : ℕ) + 1 ≤ 2 * m := hk
        have hcast : ((k : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast h1
        linarith
      linarith
  · rintro ⟨⟨t, rfl⟩, h₁, h₂⟩
    have ht₁ : -((m : ℤ)) ≤ t := by
      by_contra h
      push Not at h
      have hcast : (t : ℝ) ≤ -(m : ℝ) - 1 := by
        have hle : t + 1 ≤ -((m : ℤ)) := by omega
        have := Int.cast_le (R := ℝ).mpr hle
        push_cast at this
        linarith
      linarith
    have ht₂ : t < (m : ℤ) := by
      by_contra h
      push Not at h
      have hcast : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast h
      linarith
    have hnonneg : 0 ≤ t + (m : ℤ) := by omega
    refine ⟨⟨(t + m).toNat, by omega⟩, ?_⟩
    have hcast : (((t + (m : ℤ)).toNat : ℕ) : ℝ) = (t : ℝ) + (m : ℝ) := by
      have h := Int.toNat_of_nonneg hnonneg
      exact_mod_cast h
    simp only
    rw [hcast]
    ring

/-- The increasing enumeration of the labels `α - m + k`, for `k < 2m`, is
`k ↦ α - m + k`. -/
theorem orderEmbOfFin_image_gridLabel {k : ℕ}
    (h : (Finset.univ.image (fun i : Fin (2 * m) ↦ α - (m : ℝ) + (i : ℕ))).card = k)
    (i : Fin k) :
    (Finset.univ.image fun i : Fin (2 * m) ↦ α - (m : ℝ) + (i : ℕ)).orderEmbOfFin h i =
      α - (m : ℝ) + (i : ℕ) :=
  congrFun (Finset.orderEmbOfFin_unique h
    (fun i ↦ Finset.mem_image.mpr ⟨⟨(i : ℕ), by
      have hi := i.isLt
      have hc := card_image_gridLabel (m := m) (α := α)
      omega⟩, Finset.mem_univ _, rfl⟩)
    (fun a b hab ↦ by
      have hcast : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
      simp only
      linarith)).symm i

/-- The increasing enumeration of a finset equal to the grid labels `α - m + k` is
`k ↦ α - m + k`. -/
theorem orderEmbOfFin_of_eq_image_gridLabel {s : Finset ℝ} {k : ℕ}
    (hs : s = Finset.univ.image (fun i : Fin (2 * m) ↦ α - (m : ℝ) + (i : ℕ)))
    (h : s.card = k) (i : Fin k) :
    s.orderEmbOfFin h i = α - (m : ℝ) + (i : ℕ) := by
  subst hs
  exact orderEmbOfFin_image_gridLabel h i

/-- The sum of a function with `g (-x) = 1 - g x` over a finset of reals closed under
negation is the number of its positive elements, plus a half if it contains `0`. -/
theorem sum_eq_card_filter_pos (s : Finset ℝ) (hsym : ∀ x ∈ s, -x ∈ s) (g : ℝ → ℝ)
    (hg : ∀ x, g (-x) = 1 - g x) :
    ∑ x ∈ s, g x = ((s.filter (fun x ↦ 0 < x)).card : ℝ) + (if (0 : ℝ) ∈ s then 1 / 2 else 0) := by
  classical
  have hneg : ∑ x ∈ s, g (-x) = ∑ x ∈ s, g x := by
    refine Finset.sum_bij (fun x _ ↦ -x) (fun x hx ↦ hsym x hx) ?_ ?_ (fun x _ ↦ rfl)
    · intro a _ b _ h
      exact neg_injective h
    · intro x hx
      exact ⟨-x, hsym x hx, neg_neg x⟩
  have htwo : 2 * ∑ x ∈ s, g x = (s.card : ℝ) := by
    calc 2 * ∑ x ∈ s, g x = ∑ x ∈ s, (g x + g (-x)) := by
          rw [Finset.sum_add_distrib, hneg, two_mul]
      _ = ∑ _x ∈ s, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hg x]
          ring
      _ = (s.card : ℝ) := by simp
  have hcardneg : (s.filter (fun x ↦ x < 0)).card = (s.filter (fun x ↦ 0 < x)).card := by
    refine Finset.card_bij (fun x _ ↦ -x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hsym x hx.1, by linarith [hx.2]⟩
    · intro a _ b _ h
      exact neg_injective h
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨-x, Finset.mem_filter.mpr ⟨hsym x hx.1, by linarith [hx.2]⟩, neg_neg x⟩
  have hcard : s.card = 2 * (s.filter (fun x ↦ 0 < x)).card + (if (0 : ℝ) ∈ s then 1 else 0) := by
    have h1 : (s.filter (fun x ↦ 0 < x)).card +
        (s.filter (fun x ↦ ¬ 0 < x)).card = s.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : ((s.filter (fun x ↦ ¬ 0 < x)).filter (fun x ↦ x < 0)).card +
        ((s.filter (fun x ↦ ¬ 0 < x)).filter (fun x ↦ ¬ x < 0)).card =
        (s.filter (fun x ↦ ¬ 0 < x)).card :=
      Finset.card_filter_add_card_filter_not _
    have h3 : (s.filter (fun x ↦ ¬ 0 < x)).filter (fun x ↦ x < 0) =
        s.filter (fun x ↦ x < 0) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, -⟩, h⟩
        exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩
        exact ⟨⟨hx, by linarith⟩, h⟩
    have h4 : ((s.filter (fun x ↦ ¬ 0 < x)).filter (fun x ↦ ¬ x < 0)).card =
        (if (0 : ℝ) ∈ s then 1 else 0) := by
      have h5 : (s.filter (fun x ↦ ¬ 0 < x)).filter (fun x ↦ ¬ x < 0) =
          s.filter (fun x ↦ x = 0) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hx, h1⟩, h2⟩
          exact ⟨hx, by linarith⟩
        · rintro ⟨hx, rfl⟩
          exact ⟨⟨hx, by norm_num⟩, by norm_num⟩
      rw [h5]
      by_cases h0 : (0 : ℝ) ∈ s <;> simp [Finset.filter_eq', h0]
    have h3c := congrArg Finset.card h3
    omega
  by_cases h0 : (0 : ℝ) ∈ s
  · have h1 : (s.card : ℝ) = 2 * ((s.filter (fun x ↦ 0 < x)).card : ℝ) + 1 := by
      have hc := hcard
      rw [ite_eq_left h0] at hc
      exact_mod_cast hc
    rw [ite_eq_left h0]
    linarith
  · have h1 : (s.card : ℝ) = 2 * ((s.filter (fun x ↦ 0 < x)).card : ℝ) := by
      have hc := hcard
      rw [ite_eq_right h0] at hc
      exact_mod_cast hc
    rw [ite_eq_right h0]
    linarith

/-- The increasing enumeration of a finset inverts its canonical order isomorphism from
`Fin k`. -/
theorem orderEmbOfFin_orderIsoOfFin_symm_apply {β : Type*} [LinearOrder β] {s : Finset β}
    {k : ℕ} (h : s.card = k) {j : β} (hj : j ∈ s) :
    s.orderEmbOfFin h ((s.orderIsoOfFin h).symm ⟨j, hj⟩) = j := by
  rw [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- The grid enumeration inverts the canonical order isomorphism of the grid finset. -/
theorem gridLabel_orderIsoOfFin_symm_apply {k : ℕ}
    (h : (Finset.univ.image (fun i : Fin (2 * m) ↦ α - (m : ℝ) + (i : ℕ))).card = k)
    {y : ℝ} (hy : y ∈ Finset.univ.image (fun i : Fin (2 * m) ↦ α - (m : ℝ) + (i : ℕ))) :
    α - (m : ℝ) +
        (((Finset.univ.image fun i : Fin (2 * m) ↦ α - (m : ℝ) + (i : ℕ)).orderIsoOfFin
          h).symm ⟨y, hy⟩ : ℕ) = y := by
  have h1 := orderEmbOfFin_orderIsoOfFin_symm_apply h hy
  have h2 : (Finset.univ.image fun i : Fin (2 * m) ↦ α - (m : ℝ) + (i : ℕ)).orderEmbOfFin h
        (((Finset.univ.image fun i : Fin (2 * m) ↦ α - (m : ℝ) + (i : ℕ)).orderIsoOfFin
          h).symm ⟨y, hy⟩) =
      α - (m : ℝ) +
        (((Finset.univ.image fun i : Fin (2 * m) ↦ α - (m : ℝ) + (i : ℕ)).orderIsoOfFin
          h).symm ⟨y, hy⟩ : ℕ) :=
    orderEmbOfFin_image_gridLabel h _
  rw [h2] at h1
  exact h1

/-- Distinct elements of a finset have distinct cast-add slots of their enumeration
indices. -/
theorem castAdd_orderIsoOfFin_symm_injective {β : Type*} [LinearOrder β] {s : Finset β}
    {k q : ℕ} (h : s.card = k) {j j' : β} (hj : j ∈ s) (hj' : j' ∈ s)
    (hcon : Fin.castAdd q ((s.orderIsoOfFin h).symm ⟨j, hj⟩) =
      Fin.castAdd q ((s.orderIsoOfFin h).symm ⟨j', hj'⟩)) : j = j' := by
  have hsymm : (s.orderIsoOfFin h).symm ⟨j, hj⟩ = (s.orderIsoOfFin h).symm ⟨j', hj'⟩ := by
    refine Fin.ext ?_
    have h1 := congrArg Fin.val hcon
    rwa [Fin.val_castAdd, Fin.val_castAdd] at h1
  have h2 := congrArg (s.orderIsoOfFin h) hsymm
  simp only [OrderIso.apply_symm_apply] at h2
  exact congrArg Subtype.val h2

/-- Distinct elements of a finset have distinct nat-add slots of their enumeration
indices. -/
theorem natAdd_orderIsoOfFin_symm_apply_eq {β : Type*} [LinearOrder β] {s : Finset β}
    {k p : ℕ} (h : s.card = k) {y y' : β} (hy : y ∈ s) (hy' : y' ∈ s)
    (hcon : Fin.natAdd p ((s.orderIsoOfFin h).symm ⟨y, hy⟩) =
      Fin.natAdd p ((s.orderIsoOfFin h).symm ⟨y', hy'⟩)) : y = y' := by
  have hsymm : (s.orderIsoOfFin h).symm ⟨y, hy⟩ = (s.orderIsoOfFin h).symm ⟨y', hy'⟩ := by
    refine Fin.ext ?_
    have h1 := congrArg Fin.val hcon
    rw [Fin.val_natAdd, Fin.val_natAdd] at h1
    omega
  have h2 := congrArg (s.orderIsoOfFin h) hsymm
  simp only [OrderIso.apply_symm_apply] at h2
  exact congrArg Subtype.val h2

end Finset

/-- The twists `1 / 2` and `1` lie in `(0, 1]`. -/
theorem alpha_facts {α : ℝ} (hα : α = 1 / 2 ∨ α = 1) : 0 < α ∧ α ≤ 1 := by
  rcases hα with rfl | rfl <;> norm_num

/-- Translating a label in `ℤ + α` by an integer stays in `ℤ + α`. -/
theorem grid_add_int {α x : ℝ} (hx : ∃ k : ℤ, x = k + α) (m : ℤ) :
    ∃ k : ℤ, x + m = k + α := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k + m, by push_cast; ring⟩

/-- Every grid label `α - m + k` lies in `ℤ + α`. -/
theorem exists_int_add_gridLabel {m : ℕ} {α : ℝ} (k : Fin (2 * m)) :
    ∃ t : ℤ, α - (m : ℝ) + (k : ℕ) = t + α :=
  ⟨(k : ℤ) - m, by push_cast; ring⟩

/-- For `α ∈ {1/2, 1}`, the negative of a label in `ℤ + α` is again in `ℤ + α`. -/
theorem exists_int_add_neg {α j : ℝ} (hα : α = 1 / 2 ∨ α = 1)
    (h : ∃ k : ℤ, j = k + α) : ∃ t : ℤ, -j = t + α := by
  obtain ⟨k, hk⟩ := h
  rcases hα with hα | hα
  · exact ⟨-k - 1, by rw [hk, hα]; push_cast; ring⟩
  · exact ⟨-k - 2, by rw [hk, hα]; push_cast; ring⟩

/-- For `α ∈ {1/2, 1}`, the label `0` lies in `ℤ + α` only at `α = 1`. -/
theorem eq_one_of_exists_int_add_zero {α : ℝ} (hα : α = 1 / 2 ∨ α = 1)
    (h : ∃ k : ℤ, (0 : ℝ) = k + α) : α = 1 := by
  obtain ⟨k, hk⟩ := h
  rcases hα with hα | hα
  · exfalso
    rw [hα] at hk
    have h2 : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
    have h3 : 2 * k = (-1 : ℤ) := by exact_mod_cast h2
    omega
  · exact hα
