/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Dirichlet Laplacian on a path

The form of the Dirichlet Laplacian on the path with the vertices `0, …, m` is at least `(m + 2)⁻²`,
and affine sequences are harmonic, so the inverse is explicit at the ends.
-/

@[expose] public section

open scoped InnerProductSpace

section Form

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem norm_sq_le_partial (v : ℕ → E) (j : ℕ) :
    ‖v j‖ ^ 2 ≤ (j + 1) * (‖v 0‖ ^ 2 + ∑ i ∈ Finset.range j, ‖v (i + 1) - v i‖ ^ 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    set q := ‖v 0‖ ^ 2 + ∑ i ∈ Finset.range j, ‖v (i + 1) - v i‖ ^ 2
    set d := ‖v (j + 1) - v j‖
    have h : ‖v (j + 1)‖ ≤ ‖v j‖ + d := by
      simpa using norm_add_le (v j) (v (j + 1) - v j)
    have h1 : ‖v (j + 1)‖ ^ 2 ≤ (‖v j‖ + d) ^ 2 := by gcongr
    have hj : (0 : ℝ) < j + 1 := by positivity
    have h2 : 2 * ‖v j‖ * d ≤ q + (j + 1) * d ^ 2 := by
      have h3 : 0 ≤ (‖v j‖ - (j + 1) * d) ^ 2 := sq_nonneg _
      refine le_of_mul_le_mul_left ?_ hj
      nlinarith
    push_cast
    nlinarith

/-- The form of the Dirichlet Laplacian on a path with `m + 1` vertices is at least `(m + 2)⁻²`.
Auxiliary to `module: static-chain.main`. -/
theorem sum_norm_sq_le_dirichlet_form (v : ℕ → E) (m : ℕ) :
    ((m : ℝ) + 2)⁻¹ ^ 2 * ∑ i ∈ Finset.range (m + 1), ‖v i‖ ^ 2 ≤
      2 * ∑ i ∈ Finset.range (m + 1), ‖v i‖ ^ 2 -
        2 * ∑ i ∈ Finset.range m, RCLike.re ⟪v i, v (i + 1)⟫_𝕜 := by
  set q := ‖v 0‖ ^ 2 + ∑ i ∈ Finset.range m, ‖v (i + 1) - v i‖ ^ 2 with hq
  have h1 : 2 * ∑ i ∈ Finset.range (m + 1), ‖v i‖ ^ 2 -
      2 * ∑ i ∈ Finset.range m, RCLike.re ⟪v i, v (i + 1)⟫_𝕜 = q + ‖v m‖ ^ 2 := by
    have h (i : ℕ) : ‖v (i + 1) - v i‖ ^ 2 =
        ‖v (i + 1)‖ ^ 2 + ‖v i‖ ^ 2 - 2 * RCLike.re ⟪v i, v (i + 1)⟫_𝕜 := by
      rw [norm_sub_sq (𝕜 := 𝕜), inner_re_symm]; ring
    simp only [hq, h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 := Finset.sum_range_succ (fun i ↦ ‖v i‖ ^ 2) m
    have h3 := Finset.sum_range_succ' (fun i ↦ ‖v i‖ ^ 2) m
    linarith
  have h2 : ∑ i ∈ Finset.range (m + 1), ‖v i‖ ^ 2 ≤ ((m : ℝ) + 1) * ((m + 1) * q) := by
    refine (Finset.sum_le_card_nsmul _ _ ((m + 1) * q) fun i hi ↦ ?_).trans_eq (by simp)
    have hi : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine (norm_sq_le_partial v i).trans ?_
    gcongr
    · exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
        fun _ _ _ ↦ sq_nonneg _) _
  have hq0 : 0 ≤ q := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hm : (0 : ℝ) < m + 2 := by positivity
  rw [h1, inv_pow, inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖v m‖, mul_nonneg (sq_nonneg ((m : ℝ) + 2)) (sq_nonneg ‖v m‖),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hq0]

end Form

/-- Summation by parts on a path for a function that is harmonic at the vertices, with the values of
the second variable at the two boundary points left over.
Auxiliary to `module: static-chain.main`. -/
theorem Finset.sum_dirichlet_of_harmonic {M : Type*} [AddCommGroup M] (F : ℕ → ℕ → M) (m : ℕ)
    (h : ∀ i, 2 • F i (i + 1) = F i i + F i (i + 2)) :
    ∑ i ∈ range (m + 1), 2 • F i (i + 1) - ∑ i ∈ range m, (F i (i + 2) + F (i + 1) (i + 1)) =
      F 0 0 + F m (m + 2) := by
  simp only [h, sum_add_distrib]
  rw [sum_range_succ (fun i ↦ F i (i + 2)), sum_range_succ' (fun i ↦ F i i)]
  abel
