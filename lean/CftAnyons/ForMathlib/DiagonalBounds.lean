/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OrthonormalDiagonal

/-! # Bounds for diagonal operators in an orthonormal basis -/

@[expose] public section

open scoped InnerProductSpace

namespace OrthonormalBasis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : OrthonormalBasis ι ℂ E) {T S : E →L[ℂ] E} {t s : ι → ℂ}

/-- The coordinates of a diagonal operator are the coordinates scaled by its diagonal. -/
theorem inner_apply_of_diagonal (ht : ∀ i, T (b i) = t i • b i) (x : E) (i : ι) :
    ⟪b i, T x⟫_ℂ = t i * ⟪b i, x⟫_ℂ := by
  simpa only [Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe] using
    b.toBasis.coord_apply_diagonal T.toLinearMap t (by simpa [b.coe_toBasis] using ht) x i

/-- Pointwise comparison of diagonal coefficients compares action norms. -/
theorem norm_apply_le_of_diagonal (ht : ∀ i, T (b i) = t i • b i)
    (hs : ∀ i, S (b i) = s i • b i) (hle : ∀ i, ‖t i‖ ≤ ‖s i‖) (x : E) :
    ‖T x‖ ≤ ‖S x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← b.sum_sq_norm_inner_right (T x), ← b.sum_sq_norm_inner_right (S x)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [b.inner_apply_of_diagonal ht, b.inner_apply_of_diagonal hs, norm_mul, norm_mul]
  gcongr
  exact hle i

/-- A uniform bound on the diagonal coefficients bounds the operator norm. -/
theorem opNorm_le_of_diagonal (ht : ∀ i, T (b i) = t i • b i) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ i, ‖t i‖ ≤ c) : ‖T‖ ≤ c := by
  refine T.opNorm_le_bound hc fun x ↦ ?_
  simpa only [smul_apply, one_apply_eq_self,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hc] using
    (b.norm_apply_le_of_diagonal (S := (c : ℂ) • 1) (s := fun _ ↦ (c : ℂ)) ht
      (fun _ ↦ by simp) (fun i ↦ by simpa [Real.norm_of_nonneg hc] using hle i) x)

end OrthonormalBasis
