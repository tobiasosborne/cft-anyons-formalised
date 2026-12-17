/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Eigenvalues of a nonnegative matrix with a positive eigenvector

## Main results

* `Matrix.norm_le_of_mulVec_eq_smul`: if a matrix with nonnegative entries has a positive
  eigenvector with eigenvalue `r`, then every eigenvalue `μ` satisfies `‖μ‖ ≤ r`.
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- If a real matrix with nonnegative entries has an eigenvector with positive entries and
eigenvalue `r`, then all its eigenvalues have norm at most `r`. -/
theorem norm_le_of_mulVec_eq_smul {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {v : n → ℝ} {r : ℝ}
    (hv : ∀ i, 0 < v i) (h : A *ᵥ v = r • v) {u : n → 𝕜} {μ : 𝕜} (hu : u ≠ 0)
    (hμ : A.map (algebraMap ℝ 𝕜) *ᵥ u = μ • u) : ‖μ‖ ≤ r := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
  have : Nonempty n := ⟨j⟩
  -- Compare the two eigenvectors at an index where the ratio `‖u i‖ / v i` is maximal.
  obtain ⟨z, hz⟩ := Finite.exists_max fun i ↦ ‖u i‖ / v i
  set c := ‖u z‖ / v z with hc
  have hle (i : n) : ‖u i‖ ≤ c * v i := (div_le_iff₀ (hv i)).1 (hz i)
  have hpos : 0 < c := (div_pos (norm_pos_iff.2 hj) (hv j)).trans_le (hz j)
  have hcz : ‖u z‖ = c * v z := (div_mul_cancel₀ _ (hv z).ne').symm
  refine le_of_mul_le_mul_right ?_ (mul_pos hpos (hv z))
  calc ‖μ‖ * (c * v z) = ‖∑ i, algebraMap ℝ 𝕜 (A z i) * u i‖ := by
        rw [← hcz, ← norm_mul]
        exact congrArg norm (congrFun hμ z).symm
    _ ≤ ∑ i, A z i * (c * v i) := norm_sum_le_of_le _ fun i _ ↦ by
        rw [norm_mul, norm_algebraMap', Real.norm_of_nonneg (hA z i)]
        exact mul_le_mul_of_nonneg_left (hle i) (hA z i)
    _ = c * (A *ᵥ v) z := by
        simp only [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    _ = r * (c * v z) := by rw [h, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end Matrix
