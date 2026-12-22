/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower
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

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem norm_le_one_of_adjoint_comp_self {T : H →L[ℂ] E} {P : H →L[ℂ] H}
    (hP : IsStarProjection P) (hT : T† ∘L T = P) : ‖T‖ ≤ 1 := by
  have h : ‖T‖ * ‖T‖ ≤ 1 := by
    rw [← norm_adjoint_comp_self, hT]
    exact hP.norm_le
  nlinarith [norm_nonneg T]

/-- Conjugation by a contraction into a finite-dimensional space gives an operator whose trace is at
most the extended trace norm. -/
private theorem re_trace_conj_le [FiniteDimensional ℂ E] {T : H →L[ℂ] E} (hT : ‖T‖ ≤ 1)
    {Z : H →L[ℂ] H} (hZ : extendedTraceNorm Z ≠ ⊤) :
    (LinearMap.trace ℂ E (T ∘L Z ∘L T† : E →L[ℂ] E)).re ≤ (extendedTraceNorm Z).toReal := by
  have hT' : ‖T‖ₑ ≤ 1 := by simpa [← ofReal_norm] using hT
  have hTa : ‖T†‖ₑ ≤ 1 := by simpa [← ofReal_norm] using hT
  have hx : extendedTraceNorm (T ∘L Z ∘L T†) ≤ extendedTraceNorm Z :=
    calc extendedTraceNorm (T ∘L Z ∘L T†) ≤ ‖T‖ₑ * extendedTraceNorm Z * ‖T†‖ₑ :=
          extendedTraceNorm_comp_comp_le _ _ _
      _ ≤ 1 * extendedTraceNorm Z * 1 := by gcongr
      _ = extendedTraceNorm Z := by simp
  rw [extendedTraceNorm_eq_traceNorm, ENNReal.ofReal_le_iff_le_toReal hZ] at hx
  have hd := (traceNorm_dual (T ∘L Z ∘L T†)).1 1 norm_id_le
  rw [one_mul] at hd
  exact (Complex.re_le_norm _).trans (hd.trans hx)

/-- The complement of the range of `T` contributes at most the dimension to the trace. -/
private theorem re_trace_one_sub_le [FiniteDimensional ℂ E] (T : H →L[ℂ] E) :
    (LinearMap.trace ℂ E (1 - T ∘L T† : E →L[ℂ] E)).re ≤ Module.finrank ℂ E := by
  have h := traceNorm_of_nonneg (T ∘L T†)
    (ContinuousLinearMap.nonneg_iff_isPositive.2 (isPositive_self_comp_adjoint T))
  rw [toLinearMap_sub, map_sub, ← h, toLinearMap_one, LinearMap.trace_one]
  simpa using traceNorm_nonneg (T ∘L T†)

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
  have hcode := re_trace_conj_le
    (norm_le_one_of_adjoint_comp_self (T.isStarProjection k) (T.adjoint_comp_T k)) hX
  have hcompl := mul_le_mul_of_nonneg_left (re_trace_one_sub_le (T.T k))
    (Real.exp_nonneg (-(t * T.c k)))
  have hdim : Module.finrank ℂ (SpinWords (T.n k) (T.d k)) = T.d k ^ T.n k := by
    simp [SpinWords, ZMod.card]
  rw [hdim, Nat.cast_pow, mul_comm (Real.exp _) ((T.d k : ℝ) ^ _)] at hcompl
  rw [hK, T.exp_neg_K k t ht.le, toLinearMap_add, map_add, toLinearMap_smul, map_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]
  exact add_le_add hcode (hcompl.trans (hC ⟨k, rfl⟩))

end CftAnyons
