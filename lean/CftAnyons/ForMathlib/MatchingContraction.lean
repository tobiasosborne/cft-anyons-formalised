/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The contraction of a partial matching -/

@[expose] public section

variable {I J : Type*} [Fintype I] [Fintype J]

open Classical in
/-- A relation with at most one partner on either side gives a contraction of the `ℓ²` norm. -/
theorem sum_sq_matching_le (r : I → J → Prop) (h₁ : ∀ i j j', r i j → r i j' → j = j')
    (h₂ : ∀ i i' j, r i j → r i' j → i = i') (v : J → ℂ) :
    ∑ i, ‖∑ j, if r i j then v j else 0‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := by
  have h (i : I) : ‖∑ j, if r i j then v j else 0‖ ^ 2 = ∑ j, if r i j then ‖v j‖ ^ 2 else 0 := by
    by_cases hi : ∃ j, r i j
    · obtain ⟨j, hj⟩ := hi
      rw [Finset.sum_eq_single j (fun k _ hk ↦ ite_eq_right fun hr ↦ hk (h₁ i k j hr hj))
          (by simp),
        Finset.sum_eq_single j (fun k _ hk ↦ ite_eq_right fun hr ↦ hk (h₁ i k j hr hj)) (by simp),
        ite_eq_left hj, ite_eq_left hj]
    · simp only [not_exists] at hi
      simp [hi]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : ∃ i, r i j
  · obtain ⟨i, hi⟩ := hj
    rw [Finset.sum_eq_single i (fun k _ hk ↦ ite_eq_right fun hr ↦ hk (h₂ k i j hr hi)) (by simp),
      ite_eq_left hi]
  · simp only [not_exists] at hj
    simp [hj]
