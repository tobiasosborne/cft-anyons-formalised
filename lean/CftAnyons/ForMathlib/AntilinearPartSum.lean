/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HilbertBasisSum

/-!
# The antilinear part of a real-linear map on a real orthonormal family

For a bounded real-linear map `R` between complex Hilbert spaces `x ↦ R x + I • R (I • x)` is twice
the antilinear part. If it is square summable over one complex Hilbert basis, then it is square
summable over every family that is orthonormal for the real inner product.
-/

@[expose] public section

open scoped ClosedSubmodule

/-- If the antilinear part of `R` is Hilbert–Schmidt, it is square summable over every real
orthonormal family. -/
theorem HilbertBasis.summable_antilinear_of_orthonormal {ι κ h h₂ : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [CompleteSpace h₂] (e : HilbertBasis ι ℂ h) (R : h →L[ℝ] h₂)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) {v : κ → h}
    (hv : Orthonormal ℝ v) :
    Summable fun k ↦ ‖R (v k) + Complex.I • R (Complex.I • v k)‖ ^ 2 := by
  have := e.completeSpace
  let A : h →L[ℝ] h₂ := R + Complex.I • R ∘L (Complex.I • ContinuousLinearMap.id ℝ h)
  have hA (x : h) : A x = R x + Complex.I • R (Complex.I • x) := rfl
  have hAI (x : h) : A (Complex.I • x) = -(Complex.I • A x) := by simp [hA, smul_smul]
  obtain ⟨w, b, hb⟩ := hv.exists_hilbertBasis_sum
  obtain ⟨c, hc, hc'⟩ := e.exists_real
  have h₁ : Summable fun k ↦ ‖A (c k)‖ ^ 2 := by
    refine Summable.sum _ ?_ ?_
    · simpa [Function.comp_def, hc, hA] using hR
    · refine hR.congr fun i ↦ ?_
      rw [Function.comp_apply, hc', hAI, norm_neg, norm_smul, Complex.norm_I, one_mul, hA]
  have h₂ : Summable fun k ↦ ‖A (b k)‖ ^ 2 := by
    rw [summable_norm_sq_iff_tsum_eNorm_sq_ne_top] at h₁ ⊢
    rwa [A.tsum_eNorm_apply_sq_eq b c]
  simpa [Function.comp_def, hb, hA] using h₂.comp_injective Sum.inl_injective
