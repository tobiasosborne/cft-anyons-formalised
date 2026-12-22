/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Subspace

/-! # Weighted sums over an orthogonal family

A finite weighted sum of vectors in pairwise orthogonal ranges of isometries, each of norm at most
`C`, has at most the norm `C` times the `ℓ²` norm of the weights. -/

public section

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)]
  {V : ∀ i, G i →ₗᵢ[𝕜] E}

/-- A weighted sum over an orthogonal family of vectors of norm at most `C` has at most the norm
`√(∑ i ∈ s, ‖a i‖ ^ 2) * C`. -/
theorem OrthogonalFamily.norm_sum_smul_le (hV : OrthogonalFamily 𝕜 G V) (s : Finset ι) (a : ι → 𝕜)
    {v : ∀ i, G i} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i ∈ s, ‖v i‖ ≤ C) :
    ‖∑ i ∈ s, a i • V i (v i)‖ ≤ √(∑ i ∈ s, ‖a i‖ ^ 2) * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hC)).1 ?_
  simp_rw [← map_smul]
  rw [hV.norm_sum, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [norm_smul, mul_pow]
  gcongr
  exact hv i hi
