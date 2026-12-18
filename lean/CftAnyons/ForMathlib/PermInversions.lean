/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.GroupTheory.Perm.Fin

/-! # The sign of a permutation that sorts a family of labels

If a permutation `σ` of `Fin p` orders the indices exactly as a family `μ` of labels in a
linear order does, its sign is `(-1)` to the number of inversions of `μ`, the pairs
`a < b` with `μ b < μ a`.
-/

@[expose] public section

namespace Equiv.Perm

/-- The sign of a permutation that sorts the labels `μ` is `(-1)` to the number of
inversions of `μ`. -/
theorem sign_eq_neg_one_pow_inversions {p : ℕ} {α : Type*} [LinearOrder α] (μ : Fin p → α)
    (σ : Equiv.Perm (Fin p)) (h : ∀ i j, σ i < σ j ↔ μ i < μ j) :
    σ.sign = (-1 : ℤˣ) ^
      ((Finset.univ.sigma fun b : Fin p ↦ Finset.Iio b).filter
        fun ab ↦ μ ab.1 < μ ab.2).card := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio, Finset.prod_sigma', ← Finset.prod_const (-1 : ℤˣ),
    Finset.prod_filter]
  refine Finset.prod_congr rfl fun ⟨b, a⟩ hab ↦ ?_
  simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hab
  have hne : μ a ≠ μ b := by
    intro he
    have hσ : σ a = σ b := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with h₁ | h₁
      · exact absurd ((h a b).mp h₁) (by rw [he]; exact lt_irrefl _)
      · exact absurd ((h b a).mp h₁) (by rw [he]; exact lt_irrefl _)
    exact hab.ne (σ.injective hσ)
  change (if σ a < σ b then (1 : ℤˣ) else -1) = if μ b < μ a then -1 else 1
  by_cases hμ : μ b < μ a
  · have hσ : ¬ σ a < σ b := by rw [h a b]; exact hμ.not_gt
    rw [ite_eq_right hσ, ite_eq_left hμ]
  · have hσ : σ a < σ b := (h a b).mpr (lt_of_le_of_ne (le_of_not_gt hμ) hne)
    rw [ite_eq_left hσ, ite_eq_right hμ]

end Equiv.Perm
