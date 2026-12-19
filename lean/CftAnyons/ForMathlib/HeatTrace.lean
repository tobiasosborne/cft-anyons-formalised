/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OperatorExponential
public import CftAnyons.ForMathlib.OperatorTrace
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Heat operators in an orthonormal eigenbasis -/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- On an eigenvector with real eigenvalue, the heat operator acts by the real heat weight. -/
theorem exp_neg_smul_apply_of_apply_eq_smul (H : K →L[ℂ] K) (β : ℝ) (x : K) (e : ℝ)
    (hx : H x = (e : ℂ) • x) :
    NormedSpace.exp (-β • H) x = (Real.exp (-β * e) : ℂ) • x := by
  have heig : (-β • H) x = ((-β * e : ℝ) : ℂ) • x := by
    rw [smul_apply, hx, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    push_cast
    rfl
  rw [exp_apply_of_apply_eq_smul _ _ _ heig, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]

/-- The trace pairing with the heat operator is a sum of heat-weighted diagonal entries. -/
theorem re_trace_exp_neg_smul_comp_eq_sum {ι : Type*} [Fintype ι]
    (H F : K →L[ℂ] K) (β : ℝ) (b : OrthonormalBasis ι ℂ K) (e : ι → ℝ)
    (hb : ∀ i, H (b i) = (e i : ℂ) • b i) :
    (LinearMap.trace ℂ K (NormedSpace.exp (-β • H) ∘L F)).re =
      ∑ i, Real.exp (-β * e i) * (⟪b i, F (b i)⟫_ℂ).re := by
  change (traceₗ (NormedSpace.exp (-β • H) * F)).re = _
  rw [traceₗ_mul_comm, traceₗ_apply, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coe_coe, mul_apply_eq_comp, exp_neg_smul_apply_of_apply_eq_smul H β _ _ (hb i),
    map_smul, inner_smul_right, Complex.re_ofReal_mul]

end ContinuousLinearMap
