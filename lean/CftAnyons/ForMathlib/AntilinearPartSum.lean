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
summable over every family that is orthonormal for the real inner product. So `R` maps nearly
complex pairs of a real orthonormal family to nearly complex pairs.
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

/-- Let the antilinear part of `R` be Hilbert–Schmidt. Then `R` maps a real orthonormal family `v`
and a family `v'` that is square summably close to `I • v` to two families of the same kind. -/
theorem HilbertBasis.summable_norm_I_smul_sub {ι κ h h₂ : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [CompleteSpace h₂] (e : HilbertBasis ι ℂ h) (R : h →L[ℝ] h₂)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) {v v' : κ → h}
    (hv : Orthonormal ℝ v) (hs : Summable fun k ↦ ‖Complex.I • v k - v' k‖ ^ 2) :
    Summable fun k ↦ ‖Complex.I • R (v k) - R (v' k)‖ ^ 2 := by
  have hD := e.summable_antilinear_of_orthonormal R hR hv
  refine ((hD.add (hs.mul_left (‖R‖ ^ 2))).mul_left 2).of_nonneg_of_le (fun k ↦ sq_nonneg _)
    fun k ↦ ?_
  have h : Complex.I • R (v k) - R (v' k) = Complex.I • (R (v k) + Complex.I • R (Complex.I • v k))
      + R (Complex.I • v k - v' k) := by
    rw [map_sub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have hle : ‖Complex.I • R (v k) - R (v' k)‖ ≤
      ‖R (v k) + Complex.I • R (Complex.I • v k)‖ + ‖R‖ * ‖Complex.I • v k - v' k‖ := by
    rw [h]
    refine (norm_add_le _ _).trans (add_le_add ?_ (R.le_opNorm _))
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans add_sq_le
