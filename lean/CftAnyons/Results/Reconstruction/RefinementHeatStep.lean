/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HeatTraceEigenbasis
public import CftAnyons.ForMathlib.TensorOperator
public import CftAnyons.Results.Carrier.BottomEnergies
public import CftAnyons.Results.Reconstruction.EigenvalueCompression

/-!
# One refinement step for the heat trace

Module `refinement-heat-step`. A refinement inequality at the first power,
`U† (1 + D' ⊗ 1 + c 1 ⊗ N) U ≤ (1 + ε) (1 + D)` with an isometry `U`, bounds the heat trace of `D`
by the product of the heat traces of `D'` and of `c N` at the rescaled time `s (1 + ε)⁻¹`, up to the
factor `exp (s (1 - (1 + ε)⁻¹))`. No operator is assumed positive, and `c` has any sign.

## Main results

* `CftAnyons.re_trace_exp_neg_smul_eq_sum_bottomEnergy`: the heat trace by ordered eigenvalues.
* `CftAnyons.re_trace_exp_neg_smul_anti`: the heat trace of a positive operator decreases in time.
* `CftAnyons.re_trace_exp_neg_le_of_compression_le`: the comparison along an isometry.
* `CftAnyons.re_trace_exp_neg_tensor`: the heat trace of `D ⊗ 1 + c 1 ⊗ N` is a product.
* `CftAnyons.refinement_heat_step`: the refinement step.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace TensorProduct

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The heat trace of a self-adjoint operator is the sum of the heat weights of its ordered
eigenvalues. `module: refinement-heat-step.trace_sum` -/
theorem re_trace_exp_neg_smul_eq_sum_bottomEnergy (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (s : ℝ) :
    (LinearMap.trace ℂ H (NormedSpace.exp (-s • T) : H →L[ℂ] H)).re =
      ∑ j ∈ Finset.range (Module.finrank ℂ H), Real.exp (-(s * bottomEnergy T j)) := by
  have hS := hT.isSymmetric
  rw [ContinuousLinearMap.trace_exp_neg_smul_eq_sum T s (hS.eigenvectorBasis rfl)
    (hS.eigenvalues rfl) (hS.apply_eigenvectorBasis rfl), Complex.ofReal_re, Finset.sum_range,
    ← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(bottomEnergy_spec T hT j).2, Fin.revPerm_apply]

/-- The heat trace of a positive operator decreases in time, and for nonnegative times it is at
most the dimension. `module: refinement-heat-step.monotone` -/
theorem re_trace_exp_neg_smul_anti (T : H →L[ℂ] H) (hT : 0 ≤ T) :
    (∀ s t : ℝ, s ≤ t →
        (LinearMap.trace ℂ H (NormedSpace.exp (-t • T) : H →L[ℂ] H)).re ≤
          (LinearMap.trace ℂ H (NormedSpace.exp (-s • T) : H →L[ℂ] H)).re) ∧
      ∀ s : ℝ, 0 ≤ s →
        (LinearMap.trace ℂ H (NormedSpace.exp (-s • T) : H →L[ℂ] H)).re ≤
          (Module.finrank ℂ H : ℝ) := by
  have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have h0 (j : ℕ) (hj : j < Module.finrank ℂ H) : 0 ≤ bottomEnergy T j := by
    have h := bottomEnergy_smul_add T hsa 0 0 le_rfl j hj
    rw [zero_smul, zero_smul, add_zero, zero_mul, add_zero] at h
    exact h ▸ bottomEnergy_mono 0 T (IsSelfAdjoint.zero _) hsa hT j hj
  simp only [re_trace_exp_neg_smul_eq_sum_bottomEnergy T hsa]
  refine ⟨fun s t hst ↦ Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.2 <| neg_le_neg <|
    mul_le_mul_of_nonneg_right hst (h0 j (Finset.mem_range.1 hj)), fun s hs ↦ ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j hj ↦ Real.exp_le_one_iff.2 <| neg_nonpos.2 <|
    mul_nonneg hs (h0 j (Finset.mem_range.1 hj))).trans (by simp)

/-- A bound of the compression of `1 + B` by `(1 + ε) (1 + D)` bounds the heat trace of `D` by that
of `B` at the time `s (1 + ε)⁻¹`. `module: refinement-heat-step.step` -/
theorem re_trace_exp_neg_le_of_compression_le (D : K →L[ℂ] K) (hD : IsSelfAdjoint D)
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (U : K →L[ℂ] H) (hU : U† ∘L U = 1) (ε : ℝ)
    (hε : 0 ≤ ε) (h : U† ∘L (1 + B) ∘L U ≤ (1 + ε) • (1 + D)) (s : ℝ) (hs : 0 ≤ s) :
    (LinearMap.trace ℂ K (NormedSpace.exp (-s • D) : K →L[ℂ] K)).re ≤
      Real.exp (s * (1 - (1 + ε)⁻¹)) *
        (LinearMap.trace ℂ H (NormedSpace.exp (-(s * (1 + ε)⁻¹) • B) : H →L[ℂ] H)).re := by
  have hdim : Module.finrank ℂ K ≤ Module.finrank ℂ H :=
    LinearMap.finrank_le_finrank_of_injective (f := (U : K →ₗ[ℂ] H))
      (Function.LeftInverse.injective (g := U†) (DFunLike.congr_fun hU))
  have hε' : 0 < 1 + ε := by positivity
  rw [re_trace_exp_neg_smul_eq_sum_bottomEnergy D hD,
    re_trace_exp_neg_smul_eq_sum_bottomEnergy B hB, Finset.mul_sum]
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans <| Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 hdim) fun _ _ _ ↦ by positivity
  have h1 := mul_le_mul_of_nonneg_left
    (one_add_bottomEnergy_le_of_compression_le D hD B hB U hU ε hε h j (Finset.mem_range.1 hj))
    (inv_nonneg.2 hε'.le)
  rw [inv_mul_cancel_left₀ hε'.ne'] at h1
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h1 hs]

/-- The heat trace of a self-adjoint operator is real. -/
private theorem trace_exp_neg_smul_eq_ofReal (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (s : ℝ) :
    LinearMap.trace ℂ H (NormedSpace.exp (-s • T) : H →L[ℂ] H) =
      ((LinearMap.trace ℂ H (NormedSpace.exp (-s • T) : H →L[ℂ] H)).re : ℂ) := by
  rw [ContinuousLinearMap.trace_exp_neg_smul_eq_sum T s (hT.isSymmetric.eigenvectorBasis rfl)
    (hT.isSymmetric.eigenvalues rfl) (hT.isSymmetric.apply_eigenvectorBasis rfl),
    Complex.ofReal_re]

/-- The exponential of `X ⊗ 1 + 1 ⊗ Y` is the tensor product of the exponentials. -/
private theorem exp_rTensor_add_lTensor (X : E →L[ℂ] E) (Y : F →L[ℂ] F) :
    NormedSpace.exp (X.rTensor F + Y.lTensor E) =
      TensorProduct.mapL (NormedSpace.exp X) (NormedSpace.exp Y) := by
  have hcomm : Commute (X.rTensor F) (Y.lTensor E) :=
    (ContinuousLinearMap.rTensor_comp_lTensor _ _).trans
      (ContinuousLinearMap.lTensor_comp_rTensor _ _).symm
  let : NormedAlgebra ℚ ((E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) := .restrictScalars ℚ ℂ _
  rw [NormedSpace.exp_add_of_commute hcomm, ← ContinuousLinearMap.rTensor_exp,
    ← ContinuousLinearMap.lTensor_exp]
  exact ContinuousLinearMap.rTensor_comp_lTensor _ _

/-- The heat trace of `D ⊗ 1 + c 1 ⊗ N` is the product of the heat traces of `D` and of `c N`.
`module: refinement-heat-step.tensor` -/
theorem re_trace_exp_neg_tensor (D : E →L[ℂ] E) (hD : IsSelfAdjoint D) (N : F →L[ℂ] F)
    (hN : IsSelfAdjoint N) (c τ : ℝ) :
    (LinearMap.trace ℂ (E ⊗[ℂ] F)
        (NormedSpace.exp (-τ • (D.rTensor F + c • N.lTensor E)) :
          E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F)).re =
      (LinearMap.trace ℂ E (NormedSpace.exp (-τ • D) : E →L[ℂ] E)).re *
        (LinearMap.trace ℂ F (NormedSpace.exp (-(τ * c) • N) : F →L[ℂ] F)).re := by
  have hexp : NormedSpace.exp (-τ • (D.rTensor F + c • N.lTensor E)) =
      TensorProduct.mapL (NormedSpace.exp (-τ • D)) (NormedSpace.exp (-(τ * c) • N)) := by
    rw [← exp_rTensor_add_lTensor]
    congr 1
    simp only [← Complex.coe_smul, ContinuousLinearMap.rTensor_smul,
      ContinuousLinearMap.lTensor_smul, smul_add, smul_smul]
    push_cast
    rw [neg_mul]
  rw [hexp, TensorProduct.toLinearMap_mapL, LinearMap.trace_tensorProduct',
    trace_exp_neg_smul_eq_ofReal D hD, trace_exp_neg_smul_eq_ofReal N hN, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re]

/-- One refinement step for the heat trace: a refinement inequality at the first power bounds the
heat trace of `D` by those of the predecessor `D'` and of the detail `c N`.
`module: refinement-heat-step.refinement` -/
theorem refinement_heat_step (D' : E →L[ℂ] E) (hD' : IsSelfAdjoint D') (N : F →L[ℂ] F)
    (hN : IsSelfAdjoint N) (c : ℝ) (D : K →L[ℂ] K) (hD : IsSelfAdjoint D)
    (U : K →L[ℂ] E ⊗[ℂ] F) (hU : U† ∘L U = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : U† ∘L (1 + (D'.rTensor F + c • N.lTensor E)) ∘L U ≤ (1 + ε) • (1 + D)) (s : ℝ)
    (hs : 0 ≤ s) :
    (LinearMap.trace ℂ K (NormedSpace.exp (-s • D) : K →L[ℂ] K)).re ≤
      Real.exp (s * (1 - (1 + ε)⁻¹)) *
        (LinearMap.trace ℂ E (NormedSpace.exp (-(s * (1 + ε)⁻¹) • D') : E →L[ℂ] E)).re *
        (LinearMap.trace ℂ F (NormedSpace.exp (-(s * (1 + ε)⁻¹ * c) • N) : F →L[ℂ] F)).re := by
  have hB : IsSelfAdjoint (D'.rTensor F + c • N.lTensor E) := by
    refine .add ?_ (ContinuousLinearMap.isSelfAdjoint_real_smul c ?_)
    · rw [ContinuousLinearMap.rTensor_eq_mapL, ContinuousLinearMap.isSelfAdjoint_iff',
        TensorProduct.adjoint_mapL, hD'.adjoint_eq, ContinuousLinearMap.adjoint_id]
    · rw [ContinuousLinearMap.lTensor_eq_mapL, ContinuousLinearMap.isSelfAdjoint_iff',
        TensorProduct.adjoint_mapL, hN.adjoint_eq, ContinuousLinearMap.adjoint_id]
  rw [mul_assoc, ← re_trace_exp_neg_tensor D' hD' N hN]
  exact re_trace_exp_neg_le_of_compression_le D hD _ hB U hU ε hε h s hs

end CftAnyons
