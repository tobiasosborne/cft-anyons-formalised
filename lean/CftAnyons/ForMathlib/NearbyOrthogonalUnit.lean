/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # A unit vector of a subspace near a given unit vector -/

@[expose] public section

/-- Let `y` be a unit vector at distance at most `η < 1` from a vector `u` of the subspace `V`. If
`y` is orthogonal to `g ∈ V`, then `V` contains a unit vector orthogonal to `g` at distance at most
`2 η` from `y`: the normalised projection of `y`. -/
theorem Submodule.exists_norm_eq_one_inner_eq_zero_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (V : Submodule ℝ E) [V.HasOrthogonalProjection] {g u y : E} {η : ℝ}
    (hg : g ∈ V) (hu : u ∈ V) (hy : ‖y‖ = 1) (hgy : inner ℝ g y = 0) (huy : ‖y - u‖ ≤ η)
    (hη : η < 1) : ∃ g' ∈ V, ‖g'‖ = 1 ∧ inner ℝ g g' = 0 ∧ ‖y - g'‖ ≤ 2 * η := by
  obtain ⟨w, hw, hyw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := V) y
  have h₁ : ‖y - w‖ ≤ η := by
    refine le_trans ?_ huy
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y - w) (w - u)
      (Submodule.inner_left_of_mem_orthogonal (V.sub_mem hw hu) hyw)
    rw [sub_add_sub_cancel] at h
    nlinarith [norm_nonneg (y - w), norm_nonneg (y - u), mul_self_nonneg ‖w - u‖]
  have h₂ : ‖w‖ ≤ 1 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y - w) w
      (Submodule.inner_left_of_mem_orthogonal hw hyw)
    rw [sub_add_cancel, hy] at h
    nlinarith [norm_nonneg w, mul_self_nonneg ‖y - w‖]
  have h₃ : 1 - η ≤ ‖w‖ := by linarith [norm_sub_norm_le y w]
  have hw₀ : 0 < ‖w‖ := by linarith
  have hgw : inner ℝ g w = 0 := by
    have h := Submodule.inner_right_of_mem_orthogonal hg hyw
    rwa [inner_sub_right, hgy, zero_sub, neg_eq_zero] at h
  refine ⟨‖w‖⁻¹ • w, V.smul_mem _ hw, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw₀.ne']
  · rw [inner_smul_right, hgw, mul_zero]
  · have h₄ : ‖w - ‖w‖⁻¹ • w‖ = 1 - ‖w‖ := by
      have h : w - ‖w‖⁻¹ • w = (1 - ‖w‖⁻¹) • w := by rw [sub_smul, one_smul]
      have h' : 1 ≤ ‖w‖⁻¹ := (one_le_inv₀ hw₀).mpr h₂
      rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub, sub_mul,
        inv_mul_cancel₀ hw₀.ne', one_mul]
    linarith [norm_sub_le_norm_sub_add_norm_sub y w (‖w‖⁻¹ • w)]
