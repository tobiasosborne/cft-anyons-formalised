/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OperatorTraceEigenbasis
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! # The trace of the positive part of a finite-dimensional operator -/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local instance : CompleteSpace K := FiniteDimensional.completeSpace ℂ K

/-- The diagonal expectation of a star projection equals its squared output norm. -/
theorem IsStarProjection.re_inner_apply_eq_norm_sq {P : K →L[ℂ] K} (hP : IsStarProjection P)
    (x : K) : (⟪x, P x⟫_ℂ).re = ‖P x‖ ^ 2 := by
  have h := P.apply_norm_sq_eq_inner_adjoint_right x
  change ‖P x‖ ^ 2 = (⟪x, (star P * P) x⟫_ℂ).re at h
  rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem] at h
  exact h.symm

/-- The positive part is attained by multiplying by the positive spectral projection. -/
theorem IsSelfAdjoint.exists_isStarProjection_mul_eq_posPart {A : K →L[ℂ] K}
    (hA : IsSelfAdjoint A) : ∃ P : K →L[ℂ] K, IsStarProjection P ∧ A * P = A⁺ := by
  let h := hA.isSymmetric
  let u := h.eigenvectorBasis rfl
  let a := h.eigenvalues rfl
  let f (z : ℝ) : ℝ := if 0 < z then 1 else 0
  let P := cfc f A
  have hdiag i : P (u i) = (f (a i) : ℂ) • u i :=
    cfc_real_apply_of_apply_eq_smul f hA (h.apply_eigenvectorBasis rfl i)
  refine ⟨P, ⟨?_, IsSelfAdjoint.cfc⟩, ?_⟩
  · change P * P = P
    apply ContinuousLinearMap.coe_injective
    apply u.toBasis.ext
    intro i
    change P (P (u i)) = P (u i)
    simp only [hdiag, map_smul, smul_smul]
    by_cases hz : 0 < a i <;> simp [f, hz]
  · apply ContinuousLinearMap.coe_injective
    apply u.toBasis.ext
    intro i
    change A (P (u i)) = A⁺ (u i)
    rw [hdiag, map_smul, CFC.posPart_def, cfcₙ_eq_cfc,
      cfc_real_apply_of_apply_eq_smul _ hA (h.apply_eigenvectorBasis rfl i)]
    have he : A (u i) = (a i : ℂ) • u i := h.apply_eigenvectorBasis rfl i
    rw [he, smul_smul]
    change ((f (a i) : ℂ) * (a i : ℂ)) • u i = (↑((a i)⁺) : ℂ) • u i
    by_cases hz : 0 < a i
    · simp [f, hz, _root_.posPart_def, max_eq_left hz.le]
    · simp [f, hz, _root_.posPart_def, max_eq_right (le_of_not_gt hz)]

/-- The real trace of a product with a self-adjoint first factor, in an eigenbasis of that
factor. -/
theorem LinearMap.re_trace_mul_of_eigenbasis {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℂ K) {A : K →L[ℂ] K} (B : K →L[ℂ] K) {a : ι → ℝ}
    (hA : IsSelfAdjoint A) (ha : ∀ i, A (u i) = (a i : ℂ) • u i) :
    (LinearMap.trace ℂ K (A * B : K →L[ℂ] K)).re =
      ∑ i, a i * (⟪u i, B (u i)⟫_ℂ).re := by
  rw [LinearMap.trace_eq_sum_inner _ u, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (⟪u i, A (B (u i))⟫_ℂ).re = _
  have he : ⟪u i, A (B (u i))⟫_ℂ = ⟪A (u i), B (u i)⟫_ℂ :=
    (hA.isSymmetric (u i) (B (u i))).symm
  rw [he, ha, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- Pairing with any star projection gives a lower bound for the trace of the positive part. -/
theorem LinearMap.re_trace_mul_le_re_trace_posPart {A P : K →L[ℂ] K}
    (hA : IsSelfAdjoint A) (hP : IsStarProjection P) :
    (LinearMap.trace ℂ K (A * P : K →L[ℂ] K)).re ≤ (LinearMap.trace ℂ K (A⁺ : K →L[ℂ] K)).re := by
  let h := hA.isSymmetric
  let u := h.eigenvectorBasis rfl
  let a := h.eigenvalues rfl
  have he (i : Fin (Module.finrank ℂ K)) : A (u i) = (a i : ℂ) • u i :=
    h.apply_eigenvectorBasis rfl i
  rw [LinearMap.re_trace_mul_of_eigenbasis u P hA he, LinearMap.trace_eq_sum_inner _ u,
    Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp : ‖P (u i)‖ ≤ 1 := by
    simpa [u.norm_eq_one] using P.le_of_opNorm_le hP.norm_le (u i)
  have he' : A⁺ (u i) = (↑((a i)⁺) : ℂ) • u i := by
    rw [CFC.posPart_def, cfcₙ_eq_cfc]
    exact cfc_real_apply_of_apply_eq_smul _ hA (he i)
  change _ ≤ (⟪u i, A⁺ (u i)⟫_ℂ).re
  rw [hP.re_inner_apply_eq_norm_sq, he']
  have hi : ⟪u i, u i⟫_ℂ = 1 := by simp
  simp only [inner_smul_right, hi, mul_one, Complex.ofReal_re, _root_.posPart_def]
  by_cases hn : 0 ≤ a i
  · rw [max_eq_left hn]
    exact mul_le_of_le_one_right hn (by nlinarith [norm_nonneg (P (u i))])
  · rw [max_eq_right (le_of_not_ge hn)]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (sq_nonneg _)

/-- The real trace of the product with a star projection is nonnegative for a nonnegative
operator. -/
theorem LinearMap.re_trace_mul_starProjection_nonneg {A P : K →L[ℂ] K}
    (hA : 0 ≤ A) (hP : IsStarProjection P) :
    0 ≤ (LinearMap.trace ℂ K (A * P : K →L[ℂ] K)).re := by
  have h := ContinuousLinearMap.IsPositive.conj_adjoint (nonneg_iff_isPositive.mp hA) P
  rw [show P.adjoint = P from hP.isSelfAdjoint.star_eq] at h
  have ht := h.toLinearMap.trace_nonneg
  apply (Complex.nonneg_iff.mp ht).1.trans_eq
  congr 1
  change LinearMap.trace ℂ K ((P : K →ₗ[ℂ] K) * ((A * P : K →L[ℂ] K) : K →ₗ[ℂ] K)) = _
  rw [LinearMap.trace_mul_comm]
  change LinearMap.trace ℂ K ((A * P) * P : K →L[ℂ] K) = _
  rw [mul_assoc, hP.isIdempotentElem]

/-- The real trace of the positive part is monotone on self-adjoint operators. -/
theorem LinearMap.re_trace_posPart_mono {A B : K →L[ℂ] K} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hab : A ≤ B) :
    (LinearMap.trace ℂ K (A⁺ : K →L[ℂ] K)).re ≤ (LinearMap.trace ℂ K (B⁺ : K →L[ℂ] K)).re := by
  obtain ⟨P, hP, hp⟩ := hA.exists_isStarProjection_mul_eq_posPart
  rw [← hp]
  refine le_trans ?_ (LinearMap.re_trace_mul_le_re_trace_posPart hB hP)
  have h := LinearMap.re_trace_mul_starProjection_nonneg (sub_nonneg.mpr hab) hP
  rw [sub_mul] at h
  change 0 ≤ (LinearMap.trace ℂ K ((B * P : K →L[ℂ] K).toLinearMap -
    (A * P : K →L[ℂ] K).toLinearMap)).re at h
  simpa only [map_sub, Complex.sub_re, sub_nonneg] using h
