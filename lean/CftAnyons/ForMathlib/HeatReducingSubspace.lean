/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HeatTrace
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The heat of a self-adjoint operator on a reducing subspace

Let `Q` be an orthogonal projection of a finite-dimensional Hilbert space that commutes with a
self-adjoint operator `H`, and let `H` be at least `μ` on the range of `Q`. Then `exp (-t H) Q` is
positive, and its trace is at most the dimension of the space times `exp (-t μ)`.

## Main results

* `ContinuousLinearMap.exp_neg_smul_comp_nonneg`: positivity.
* `ContinuousLinearMap.re_trace_exp_neg_smul_comp_le`: the bound of the trace.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {H Q : F →L[ℂ] F}

/-- The heat of a self-adjoint operator times a projection that commutes with it is positive. -/
theorem exp_neg_smul_comp_nonneg (hH : IsSelfAdjoint H) (hQ : IsStarProjection Q)
    (hc : Commute H Q) (t : ℝ) : 0 ≤ NormedSpace.exp (-t • H) ∘L Q := by
  have hcexp : Commute (NormedSpace.exp (-t • H)) Q := (hc.smul_left (-t)).exp_left
  have h₁ : 0 ≤ NormedSpace.exp (-t • H) := ((IsSelfAdjoint.all (-t)).smul hH).exp_nonneg
  have h₂ := star_left_conjugate_nonneg h₁ Q
  rwa [hQ.isSelfAdjoint.star_eq, mul_assoc, hcexp.eq, ← mul_assoc, hQ.isIdempotentElem.eq,
    ← hcexp.eq] at h₂

/-- The heat trace of a self-adjoint operator on a reducing subspace, where it is at least `μ`. -/
theorem re_trace_exp_neg_smul_comp_le (hH : IsSelfAdjoint H) (hQ : IsStarProjection Q)
    (hc : Commute H Q) {μ : ℝ} (hμ : ∀ x, μ * ‖Q x‖ ^ 2 ≤ (⟪Q x, H (Q x)⟫_ℂ).re) {t : ℝ}
    (ht : 0 ≤ t) :
    (LinearMap.trace ℂ F (NormedSpace.exp (-t • H) ∘L Q : F →L[ℂ] F)).re ≤
      Module.finrank ℂ F * Real.exp (-t * μ) := by
  have hself (x : F) : ⟪x, Q x⟫_ℂ = ((‖Q x‖ ^ 2 : ℝ) : ℂ) := by
    have h₁ : Q (Q x) = Q x := DFunLike.congr_fun hQ.isIdempotentElem.eq x
    have h₂ := hQ.isSelfAdjoint.isSymmetric x (Q x)
    simp only [coe_coe, h₁] at h₂
    rw [← h₂, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsym := hH.isSymmetric
  let e := hsym.eigenvectorBasis rfl
  have he (i) : H (e i) = (hsym.eigenvalues rfl i : ℂ) • e i := hsym.apply_eigenvectorBasis rfl i
  rw [re_trace_exp_neg_smul_comp_eq_sum H Q t e _ he]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (b := ∑ _i : Fin (Module.finrank ℂ F), Real.exp (-t * μ)) (by simp)
  rw [hself, Complex.ofReal_re]
  have hle : ‖Q (e i)‖ ^ 2 ≤ 1 := by
    have := (Q.le_opNorm (e i)).trans (mul_le_mul_of_nonneg_right hQ.norm_le (norm_nonneg _))
    rw [e.norm_eq_one, one_mul] at this
    exact pow_le_one₀ (norm_nonneg _) this
  have hen := hμ (e i)
  rw [show H (Q (e i)) = (hsym.eigenvalues rfl i : ℂ) • Q (e i) by
      rw [← map_smul, ← he]; exact DFunLike.congr_fun hc.eq (e i),
    inner_smul_right, Complex.re_ofReal_mul,
    show (⟪Q (e i), Q (e i)⟫_ℂ).re = ‖Q (e i)‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at hen
  rcases (sq_nonneg ‖Q (e i)‖).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    positivity
  · have hge := le_of_mul_le_mul_right hen h0
    calc _ ≤ Real.exp (-t * μ) * 1 := by
          gcongr ?_ * ?_
          exact Real.exp_le_exp.2 (by nlinarith)
      _ = _ := mul_one _

end ContinuousLinearMap
