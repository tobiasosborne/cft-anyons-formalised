/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Quadratic forms of projections and columns -/

@[expose] public section

open scoped InnerProductSpace
open ContinuousLinearMap

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "𝓑" => H →L[ℂ] H

/-- The quadratic form of an adjoint times an operator is a squared norm.
`module: bounded-rank-projections-vanish.finite_stage` -/
theorem re_inner_star_mul_self (a : 𝓑) (v : H) :
    (⟪v, (star a * a) v⟫_ℂ).re = ‖a v‖ ^ 2 := by
  rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- The diagonal coefficient of an orthogonal projection is the squared action norm.
`module: bounded-rank-projections-vanish.finite_stage` -/
theorem re_inner_apply_of_isStarProjection {q : 𝓑} (hq : IsStarProjection q) (v : H) :
    (⟪v, q v⟫_ℂ).re = ‖q v‖ ^ 2 := by
  simpa only [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] using re_inner_star_mul_self q v

/-- A nonzero orthogonal projection fixes a unit vector.
`module: bounded-rank-projections-vanish.strong` -/
theorem exists_norm_eq_one_of_isStarProjection {q : 𝓑} (hq : IsStarProjection q) (hn : q ≠ 0) :
    ∃ v, q v = v ∧ ‖v‖ = 1 := by
  have hex : ∃ v, q v ≠ 0 := by
    by_contra! h
    exact hn (ext fun v ↦ h v)
  obtain ⟨v, hv⟩ := hex
  refine ⟨‖q v‖⁻¹ • q v, ?_, ?_⟩
  · rw [map_smul_of_tower]
    exact congrArg (‖q v‖⁻¹ • ·) (DFunLike.congr_fun hq.isIdempotentElem.eq v)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

/-- The Loewner column bound controls the sum of squared action norms on each vector.
`module: bounded-rank-projections-vanish.finite_stage` -/
theorem sum_norm_apply_sq_le {k : ℕ} (a : Fin k → 𝓑)
    (h : ∑ i, star (a i) * a i ≤ 1) (v : H) : ∑ i, ‖a i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hpos := (le_def.mp h).re_inner_nonneg_right v
  change 0 ≤ (⟪v, (1 - ∑ i, star (a i) * a i) v⟫_ℂ).re at hpos
  rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re, sum_apply, inner_sum,
    show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at hpos
  rw [← Complex.reCLM_apply, map_sum] at hpos
  simp only [Complex.reCLM_apply, re_inner_star_mul_self] at hpos
  linarith

end ContinuousLinearMap
