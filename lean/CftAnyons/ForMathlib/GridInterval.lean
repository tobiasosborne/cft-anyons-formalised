/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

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
theorem orderEmbOfFin_image_gridLabel
    (h : (Finset.univ.image (fun k : Fin (2 * m) ↦ α - (m : ℝ) + (k : ℕ))).card = 2 * m)
    (i : Fin (2 * m)) :
    (Finset.univ.image fun k : Fin (2 * m) ↦ α - (m : ℝ) + (k : ℕ)).orderEmbOfFin h i =
      α - (m : ℝ) + (i : ℕ) :=
  congrFun (Finset.orderEmbOfFin_unique h
    (fun k ↦ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩) strictMono_gridLabel).symm i

end Finset
