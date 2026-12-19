/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcFiniteSpectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # Functional calculus and trace in orthonormal eigenbases -/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap InnerProductSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [FiniteDimensional ℂ K] in
/-- A diagonal operator with nonnegative real diagonal is nonnegative. -/
theorem OrthonormalBasis.nonneg_of_apply_eq_smul (u : OrthonormalBasis ι ℂ K)
    {A : K →L[ℂ] K} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hA : ∀ i, A (u i) = (a i : ℂ) • u i) : 0 ≤ A := by
  classical
  have he : A = ∑ i, (a i : ℂ) • rankOne ℂ (u i) (u i) := by
    apply ContinuousLinearMap.coe_injective
    apply u.toBasis.ext
    intro i
    change A (u i) = (∑ j, (a j : ℂ) • rankOne ℂ (u j) (u j)) (u i)
    rw [hA i]
    simp [rankOne_apply, orthonormal_iff_ite.mp u.orthonormal, smul_ite]
  rw [he]
  exact Finset.sum_nonneg fun i _ ↦ smul_nonneg (by simpa using ha i)
    (nonneg_iff_isPositive.mpr (isPositive_rankOne_self _))

local instance : CompleteSpace K := FiniteDimensional.completeSpace ℂ K

/-- The real continuous functional calculus acts on a real eigenvector by scalar evaluation. -/
theorem ContinuousLinearMap.cfc_real_apply_of_apply_eq_smul (f : ℝ → ℝ)
    {A : K →L[ℂ] K} (ha : IsSelfAdjoint A) {a : ℝ} {x : K}
    (hx : A x = (a : ℂ) • x) : cfc f A x = (f a : ℂ) • x := by
  rw [cfc_real_eq_complex f ha, cfc_apply_of_apply_eq_smul _ A hx ha.isStarNormal]
  simp

/-- The real power of a nonnegative operator acts on its eigenvectors by the scalar power. -/
theorem ContinuousLinearMap.rpow_apply_of_apply_eq_smul {A : K →L[ℂ] K} (hA : 0 ≤ A)
    {a t : ℝ} {x : K} (hx : A x = (a : ℂ) • x) : (A ^ t) x = (a ^ t : ℝ) • x := by
  rw [CFC.rpow_eq_cfc_real hA, cfc_real_apply_of_apply_eq_smul _ hA.isSelfAdjoint hx]
  rfl

omit [FiniteDimensional ℂ K] in
/-- Expanding the quadratic form of an operator in an orthonormal eigenbasis. -/
theorem OrthonormalBasis.inner_apply_of_eigenbasis (u : OrthonormalBasis ι ℂ K)
    {A : K →L[ℂ] K} {a : ι → ℝ} (hA : ∀ i, A (u i) = (a i : ℂ) • u i) (x : K) :
    ⟪x, A x⟫_ℂ = ∑ i, (a i * ‖⟪x, u i⟫_ℂ‖ ^ 2 : ℝ) := by
  calc
    ⟪x, A x⟫_ℂ = ⟪x, A (∑ i, ⟪u i, x⟫_ℂ • u i)⟫_ℂ := by rw [u.sum_repr']
    _ = _ := by
      simp only [map_sum, map_smul, hA, inner_sum, inner_smul_right]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = (a i : ℂ) * (⟪x, u i⟫_ℂ * star ⟪x, u i⟫_ℂ) := by
          have h : ⟪u i, x⟫_ℂ = star ⟪x, u i⟫_ℂ := (inner_conj_symm (u i) x).symm
          rw [h]
          ring
        _ = _ := by
          change (a i : ℂ) * (⟪x, u i⟫_ℂ * (starRingEnd ℂ) ⟪x, u i⟫_ℂ) = _
          rw [Complex.mul_conj']

/-- The trace of an operator product in the respective orthonormal eigenbases. -/
theorem LinearMap.re_trace_mul_of_eigenbases (u : OrthonormalBasis ι ℂ K)
    (v : OrthonormalBasis κ ℂ K) {A B : K →L[ℂ] K} {a : ι → ℝ} {b : κ → ℝ}
    (hA : IsSelfAdjoint A) (ha : ∀ i, A (u i) = (a i : ℂ) • u i)
    (hb : ∀ j, B (v j) = (b j : ℂ) • v j) :
    (LinearMap.trace ℂ K (A * B : K →L[ℂ] K)).re =
      ∑ i, ∑ j, a i * b j * ‖⟪u i, v j⟫_ℂ‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ u, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (⟪u i, A (B (u i))⟫_ℂ).re = _
  have hsym : ⟪u i, A (B (u i))⟫_ℂ = ⟪A (u i), B (u i)⟫_ℂ :=
    (hA.isSymmetric (u i) (B (u i))).symm
  rw [hsym, ha, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
    v.inner_apply_of_eigenbasis hb, Complex.ofReal_re, Finset.mul_sum]
  simp [mul_assoc]
