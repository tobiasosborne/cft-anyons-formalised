/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # Comparison of equal-cardinality sums across a cut -/

@[expose] public section

namespace Finset

/-- If the weights on `S \ A` are at most a common threshold and those on `A \ S`
are at least that threshold, the sum on `S` is minimal. Equality holds precisely
when all weights in the symmetric difference equal the threshold. -/
theorem sum_cut {ι : Type*} [DecidableEq ι] {S A : Finset ι}
    (hc : S.card = A.card) (f : ι → ℝ) (c : ℝ)
    (hs : ∀ i ∈ S \ A, f i ≤ c) (ha : ∀ i ∈ A \ S, c ≤ f i) :
    (∑ i ∈ S, f i) ≤ (∑ i ∈ A, f i) ∧
      ((∑ i ∈ A, f i) = (∑ i ∈ S, f i) ↔
        (∀ i ∈ S \ A, f i = c) ∧ (∀ i ∈ A \ S, f i = c)) := by
  have he : (∑ i ∈ A, f i) - (∑ i ∈ S, f i) =
      (∑ i ∈ A \ S, (f i - c)) + (∑ i ∈ S \ A, (c - f i)) := by
    rw [← sum_sdiff_sub_sum_sdiff, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const,
      card_sdiff_comm hc]
    linarith
  have hsa : ∀ i ∈ S \ A, 0 ≤ c - f i := fun i hi ↦ sub_nonneg.mpr (hs i hi)
  have haa : ∀ i ∈ A \ S, 0 ≤ f i - c := fun i hi ↦ sub_nonneg.mpr (ha i hi)
  refine ⟨sub_nonneg.mp (he ▸ add_nonneg (sum_nonneg haa) (sum_nonneg hsa)), ?_⟩
  rw [← sub_eq_zero, he, add_eq_zero_iff_of_nonneg (sum_nonneg haa) (sum_nonneg hsa),
    sum_eq_zero_iff_of_nonneg haa, sum_eq_zero_iff_of_nonneg hsa]
  simp only [sub_eq_zero]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun i hi ↦ (h₂ i hi).symm, h₁⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₂, fun i hi ↦ (h₁ i hi).symm⟩⟩

end Finset
