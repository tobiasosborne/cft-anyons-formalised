/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Intertwining operator exponentials -/

@[expose] public section

open NormedSpace

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A continuous linear map intertwining two operators also intertwines their exponentials.
`module: effective-heat.heat_bound` -/
theorem exp_comp_eq_comp_exp {A : F →L[ℂ] F} {B : E →L[ℂ] E} {W : E →L[ℂ] F}
    (h : A ∘L W = W ∘L B) : exp A ∘L W = W ∘L exp B := by
  let L := (compL ℂ E F F).flip W
  let R := compL ℂ E E F W
  change L (exp A) = R (exp B)
  simp only [exp_eq_tsum (𝕂 := ℂ)]
  rw [L.map_tsum (expSeries_summable' A),
    R.map_tsum (expSeries_summable' B)]
  have hp (n : ℕ) : (A ^ n) ∘L W = W ∘L (B ^ n) := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      rw [pow_succ' A, pow_succ' B]
      change (A ∘L (A ^ n)) ∘L W = W ∘L (B ∘L (B ^ n))
      rw [comp_assoc, ih, ← comp_assoc A, h, comp_assoc]
  simp only [map_smul]
  exact tsum_congr fun n ↦ congrArg _ (hp n)

/-- On an eigenvector, the operator exponential acts by the scalar exponential.
`module: exp-perturbation.trace_mono` -/
theorem exp_apply_of_apply_eq_smul (A : E →L[ℂ] E) (x : E) (z : ℂ) (h : A x = z • x) :
    exp A x = exp z • x := by
  have hp (n : ℕ) : (A ^ n) x = z ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih, h, smul_smul, mul_comm z]
  change apply ℂ E x (exp A) = toSpanSingleton ℂ x (exp z)
  simp only [exp_eq_tsum (𝕂 := ℂ)]
  rw [(apply ℂ E x).map_tsum (expSeries_summable' A),
    (toSpanSingleton ℂ x).map_tsum (expSeries_summable' z)]
  simp only [map_smul]
  exact tsum_congr fun n ↦ congrArg _ (hp n)

end ContinuousLinearMap
