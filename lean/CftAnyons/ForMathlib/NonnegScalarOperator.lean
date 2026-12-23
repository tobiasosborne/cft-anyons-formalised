/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Positive scalar operators -/

@[expose] public section

open scoped ComplexOrder

/-- A positive operator that is a multiple of the identity is the multiple by its norm. -/
theorem ContinuousLinearMap.eq_norm_smul_one_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {x : H →L[ℂ] H} (hx : 0 ≤ x) {a : ℂ}
    (ha : x = a • 1) : x = ‖x‖ • 1 := by
  rcases subsingleton_or_nontrivial H with h | h
  · exact Subsingleton.elim _ _
  obtain ⟨ξ, hξ⟩ := exists_norm_eq H zero_le_one
  have h₀ : 0 ≤ a := by
    simpa [ha, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ] using
      (nonneg_iff_isPositive.1 hx).inner_nonneg_right ξ
  have hn : ‖x‖ = ‖a‖ := by rw [ha, norm_smul, norm_one, mul_one]
  rw [hn, ← Complex.coe_smul, Complex.norm_of_nonneg' h₀, ha]
