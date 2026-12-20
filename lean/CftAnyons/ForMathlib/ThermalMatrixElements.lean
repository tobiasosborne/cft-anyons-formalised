/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # Matrix elements of operators in a finite orthonormal basis -/

@[expose] public section

open scoped InnerProductSpace

variable {𝕜 K κ : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [Fintype κ]

/-- A row of a diagonal operator picks out one coordinate. -/
theorem OrthonormalBasis.inner_apply_of_apply_eq_smul (b : OrthonormalBasis κ 𝕜 K)
    {T : K →L[𝕜] K} {m : κ → 𝕜} (hT : ∀ d, T (b d) = m d • b d) (c : κ) (v : K) :
    ⟪b c, T v⟫_𝕜 = m c * ⟪b c, v⟫_𝕜 := by
  classical
  conv_lhs => rw [← b.sum_repr' v]
  simp [map_sum, map_smul, hT, inner_sum, inner_smul_right, b.inner_eq_ite, mul_comm]

/-- The squared operator norm is at most the sum of the squared matrix elements. -/
theorem OrthonormalBasis.opNorm_sq_le_sum (b : OrthonormalBasis κ 𝕜 K) (S : K →L[𝕜] K) :
    ‖S‖ ^ 2 ≤ ∑ a, ∑ c, ‖⟪b c, S (b a)⟫_𝕜‖ ^ 2 := by
  simp_rw [b.sum_sq_norm_inner_right]
  have h0 : 0 ≤ ∑ a, ‖S (b a)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) h0]
  refine S.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  rw [mul_pow, Real.sq_sqrt h0, ← b.sum_sq_norm_inner_right v, mul_comm]
  calc ‖S v‖ ^ 2 ≤ (∑ a, ‖⟪b a, v⟫_𝕜‖ * ‖S (b a)‖) ^ 2 := by
        gcongr
        conv_lhs => rw [← b.sum_repr' v, map_sum]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
        rw [map_smul, norm_smul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
