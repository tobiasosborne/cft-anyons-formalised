/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.ForMathlib.PartialIsometryCode
import CftAnyons.Results.Carrier.TraceNorm
import CftAnyons.Results.Limits.ExtendedTraceNorm

/-! # A uniform bound for the heat traces of a finite spin tower

At a fixed time `t > 0` the heat of stage `k` is `T_k X^t T_k† + e^{-t c_k} (1 - T_k T_k†)`. The
trace of the first term is at most the trace norm of `X^t`. The trace of the second is at most
`d_k ^ n_k * e^{-t c_k}`, which tends to zero, so it is bounded over all stages. -/

public section

open scoped InnerProduct
open ContinuousLinearMap NormedSpace

namespace CftAnyons

/-- The heat traces of a finite spin tower at a fixed time are bounded uniformly in the stage.
`module: neutral-spin-heat-bound.spin_trace` -/
theorem FiniteSpinTower.exists_trace_exp_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) {t : ℝ} (ht : 0 < t)
    (hX : extendedTraceNorm (X ^ t) ≠ ⊤) :
    ∃ M : ℝ, ∀ k, (LinearMap.trace ℂ (SpinWords (T.n k) (T.d k))
      (exp (-t • T.K k) : SpinWords (T.n k) (T.d k) →L[ℂ] SpinWords (T.n k) (T.d k))).re ≤ M := by
  obtain ⟨C, hC⟩ := (T.tendsto_complement t ht).bddAbove_range
  refine ⟨(extendedTraceNorm (X ^ t)).toReal + C, fun k ↦ ?_⟩
  have hK : -t • T.K k = -(t : ℂ) • T.K k := by
    ext; simp
  have hP := T.isStarProjection k
  have hT := T.adjoint_comp_T k
  have hcode := (re_trace_le_traceNorm _).trans
    (traceNorm_conj_le_toReal (norm_le_one_of_adjoint_comp_self_eq hP hT) hX)
  have hcompl := mul_le_mul_of_nonneg_left ((re_trace_le_traceNorm _).trans
    (traceNorm_one_sub_le (isStarProjection_comp_adjoint hP hT))) (Real.exp_nonneg (-(t * T.c k)))
  have hdim : Module.finrank ℂ (SpinWords (T.n k) (T.d k)) = T.d k ^ T.n k := by
    simp [SpinWords, ZMod.card]
  rw [hdim, Nat.cast_pow, mul_comm (Real.exp _) ((T.d k : ℝ) ^ _)] at hcompl
  rw [hK, T.exp_neg_K k t ht.le, toLinearMap_add, map_add, toLinearMap_smul, map_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]
  exact add_le_add hcode (hcompl.trans (hC ⟨k, rfl⟩))

end CftAnyons
