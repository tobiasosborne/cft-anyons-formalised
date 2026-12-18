/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The Loewner order through quadratic forms

Two self-adjoint operators compare in the Loewner order as soon as their quadratic forms compare
pointwise, and real multiples of an operator have real multiples of its form.

## Main results

* `ContinuousLinearMap.le_of_re_inner_le`: `S ≤ T` from `re ⟪x, S x⟫ ≤ re ⟪x, T x⟫`.
* `ContinuousLinearMap.norm_le_of_abs_re_inner_le`: a symmetric operator whose form is bounded
  by `c ‖x‖²` in absolute value has norm at most `c`.
* `ContinuousLinearMap.re_inner_real_smul_apply`: the form of `r • T` is `r` times that of `T`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Self-adjoint operators whose quadratic forms compare pointwise compare in the Loewner order. -/
theorem le_of_re_inner_le [CompleteSpace E] {S T : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) (h : ∀ x, RCLike.re ⟪x, S x⟫_𝕜 ≤ RCLike.re ⟪x, T x⟫_𝕜) : S ≤ T := by
  rw [le_def, isPositive_def']
  refine ⟨hT.sub hS, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, inner_re_symm, sub_apply, inner_sub_right, map_sub, sub_nonneg]
  exact h x

/-- A symmetric operator whose form is bounded by `c ‖x‖²` in absolute value has norm at most
`c`. -/
theorem norm_le_of_abs_re_inner_le {T : E →L[𝕜] E} (hT : T.IsSymmetric) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, |RCLike.re ⟪x, T x⟫_𝕜| ≤ c * ‖x‖ ^ 2) : ‖T‖ ≤ c := by
  rw [norm_eq_iSup_rayleighQuotient T hT]
  refine ciSup_le fun x ↦ ?_
  rw [rayleighQuotient, reApplyInnerSelf_apply, inner_re_symm, abs_div, abs_sq]
  rcases (sq_nonneg ‖x‖).eq_or_lt with hx | hx
  · rw [← hx, div_zero]
    exact hc
  · exact (div_le_iff₀ hx).mpr (h x)

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- A matrix element of a real multiple of an operator. -/
theorem inner_real_smul_apply (r : ℝ) (T : E' →L[ℂ] E') (x y : E') :
    ⟪x, (r • T) y⟫_ℂ = (r : ℂ) * ⟪x, T y⟫_ℂ := by
  rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  rfl

/-- The form of a real multiple of an operator is the real multiple of its form. -/
theorem re_inner_real_smul_apply (r : ℝ) (T : E' →L[ℂ] E') (x : E') :
    RCLike.re ⟪x, (r • T) x⟫_ℂ = r * RCLike.re ⟪x, T x⟫_ℂ := by
  rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, RCLike.re_ofReal_mul]

/-- The form of a real multiple of the identity is that multiple of the squared norm. -/
theorem re_inner_real_smul_one_apply (r : ℝ) (x : E') :
    RCLike.re ⟪x, (r • (1 : E' →L[ℂ] E')) x⟫_ℂ = r * ‖x‖ ^ 2 := by
  rw [re_inner_real_smul_apply, one_apply_eq_self, inner_self_eq_norm_sq]

/-- A real multiple of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_real_smul [CompleteSpace E'] (r : ℝ) {T : E' →L[ℂ] E'}
    (hT : IsSelfAdjoint T) : IsSelfAdjoint (r • T) := by
  rw [isSelfAdjoint_iff_isSymmetric] at hT ⊢
  intro x y
  have h := hT x y
  simp only [coe_coe] at h ⊢
  rw [← inner_conj_symm, inner_real_smul_apply, inner_real_smul_apply, map_mul,
    Complex.conj_ofReal, inner_conj_symm, h]

end ContinuousLinearMap
