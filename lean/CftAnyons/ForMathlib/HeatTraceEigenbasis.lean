/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HeatTrace

/-! # The trace of a heat operator as a sum over an orthonormal eigenbasis -/

@[expose] public section

namespace ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The trace of the heat operator `exp (-s T)` is the sum of the heat weights of the eigenvalues
of `T`, as a complex number. In particular it is real. -/
theorem trace_exp_neg_smul_eq_sum {ι : Type*} [Fintype ι] (T : K →L[ℂ] K) (s : ℝ)
    (b : OrthonormalBasis ι ℂ K) (e : ι → ℝ) (hb : ∀ i, T (b i) = (e i : ℂ) • b i) :
    LinearMap.trace ℂ K (NormedSpace.exp (-s • T) : K →L[ℂ] K) =
      ((∑ i, Real.exp (-(s * e i)) : ℝ) : ℂ) := by
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_coe, exp_neg_smul_apply_of_apply_eq_smul T s _ _ (hb i), inner_smul_right,
    inner_self_eq_norm_sq_to_K, b.norm_eq_one, neg_mul]
  simp

end ContinuousLinearMap
