/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcEigenvector
public import CftAnyons.ForMathlib.Ell2Basis
public import CftAnyons.ForMathlib.LpDiagonal
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Operators diagonal in a Hilbert basis

Bounded operators on a Hilbert space of any dimension that are diagonal in a Hilbert basis:
existence, coordinates, order, real powers, and the bound of the testing sums of the trace norm by
the sum of the absolute values of the diagonal. In finite dimension see
`CftAnyons.ForMathlib.OperatorTraceEigenbasis`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace HilbertBasis

/-- Every bounded family of numbers is the diagonal of a bounded operator. -/
theorem exists_apply_eq_smul (b : HilbertBasis ι ℂ H) {a : ι → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) : ∃ A : H →L[ℂ] H, ∀ i, A (b i) = a i • b i := by
  classical
  have hn (i : ι) : ‖a i • (1 : ℂ →L[ℂ] ℂ)‖ ≤ C := by simpa [norm_smul] using ha i
  let e := b.repr.toContinuousLinearEquiv
  refine ⟨(e.symm : _ →L[ℂ] H) ∘L lp.diagonal (fun i ↦ a i • 1) hC hn ∘L (e : H →L[ℂ] _),
    fun i ↦ b.repr.injective ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj
    simp [e, b.repr_self]
  · simp [e, b.repr_self, hj]

/-- A diagonal operator multiplies the coordinates by the diagonal entries. -/
theorem inner_apply_of_apply_eq_smul (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H} {a : ι → ℂ}
    (hA : ∀ i, A (b i) = a i • b i) (i : ι) (x : H) : ⟪b i, A x⟫_ℂ = a i * ⟪b i, x⟫_ℂ := by
  classical
  suffices h : innerSL ℂ (b i) ∘L A = a i • innerSL ℂ (b i) from congr($h x)
  refine b.ext_clm fun j ↦ ?_
  by_cases hj : i = j
  · subst hj
    simp [hA]
  · simp [hA, b.orthonormal.2 hj]

/-- The matrix elements of a diagonal operator, expanded in the basis. -/
theorem hasSum_inner_apply_of_apply_eq_smul (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H} {a : ι → ℂ}
    (hA : ∀ i, A (b i) = a i • b i) (x y : H) :
    HasSum (fun i ↦ a i * (⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ)) ⟪x, A y⟫_ℂ := by
  refine (b.hasSum_inner_mul_inner x (A y)).congr_fun fun i ↦ ?_
  rw [b.inner_apply_of_apply_eq_smul hA]
  ring

/-- A diagonal operator with nonnegative entries is nonnegative. -/
theorem nonneg_of_apply_eq_smul [CompleteSpace H] (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H}
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hA : ∀ i, A (b i) = (a i : ℂ) • b i) : 0 ≤ A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h := b.hasSum_inner_apply_of_apply_eq_smul hA x x
  have hr : HasSum (fun i ↦ ((a i * ‖⟪x, b i⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪x, A x⟫_ℂ := by
    refine h.congr_fun fun i ↦ ?_
    rw [← inner_conj_symm (b i) x, Complex.mul_conj']
    push_cast
    rfl
  obtain ⟨r, hr0, hrx⟩ : ∃ r : ℝ, 0 ≤ r ∧ (r : ℂ) = ⟪x, A x⟫_ℂ :=
    ⟨_, tsum_nonneg fun i ↦ mul_nonneg (ha i) (sq_nonneg _), by
      rw [Complex.ofReal_tsum]; exact hr.tsum_eq⟩
  rw [← inner_conj_symm (A x) x, ← hrx]
  simpa using hr0

/-- A diagonal operator with entries at most one is at most the identity. -/
theorem le_one_of_apply_eq_smul [CompleteSpace H] (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H}
    {a : ι → ℝ} (ha : ∀ i, a i ≤ 1) (hA : ∀ i, A (b i) = (a i : ℂ) • b i) : A ≤ 1 := by
  rw [← sub_nonneg]
  exact b.nonneg_of_apply_eq_smul (a := fun i ↦ 1 - a i) (fun i ↦ sub_nonneg.mpr (ha i))
    fun i ↦ by simp [hA, sub_smul]

/-- For a diagonal operator, every testing sum of the trace norm over two finite orthonormal
families is at most the sum of the absolute values of the diagonal entries. -/
theorem sum_eNorm_inner_apply_le (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H} {a : ι → ℂ}
    (hA : ∀ i, A (b i) = a i • b i) {κ : Type*} [Fintype κ] {e f : κ → H}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) :
    ∑ k, ‖⟪f k, A (e k)⟫_ℂ‖ₑ ≤ ∑' i, ‖a i‖ₑ := by
  have hone (i : ι) : ∑ k, ‖⟪f k, b i⟫_ℂ * ⟪b i, e k⟫_ℂ‖ₑ ≤ 1 := by
    have h1 := hf.sum_inner_products_le (b i) (s := Finset.univ)
    have h2 := he.sum_inner_products_le (b i) (s := Finset.univ)
    rw [b.orthonormal.1 i, one_pow] at h1 h2
    have h : ∑ k, ‖⟪f k, b i⟫_ℂ * ⟪b i, e k⟫_ℂ‖ ≤ 1 := calc
      _ ≤ ∑ k, (‖⟪f k, b i⟫_ℂ‖ ^ 2 + ‖⟪e k, b i⟫_ℂ‖ ^ 2) / 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_inner_symm (b i)]
        linarith [two_mul_le_add_sq ‖⟪f k, b i⟫_ℂ‖ ‖⟪e k, b i⟫_ℂ‖]
      _ ≤ 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        linarith
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    exact ENNReal.ofReal_le_one.mpr h
  calc
    _ ≤ ∑ k, ∑' i, ‖a i * (⟪f k, b i⟫_ℂ * ⟪b i, e k⟫_ℂ)‖ₑ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← (b.hasSum_inner_apply_of_apply_eq_smul hA (f k) (e k)).tsum_eq]
      exact eNorm_tsum_le_tsum_eNorm
    _ = ∑' i, ‖a i‖ₑ * ∑ k, ‖⟪f k, b i⟫_ℂ * ⟪b i, e k⟫_ℂ‖ₑ := by
      rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
      simp_rw [eNorm_mul (a _), Finset.mul_sum]
    _ ≤ _ := tsum_le_tsum fun i ↦ mul_le_of_le_one_right' (hone i)

end HilbertBasis

/-- A nonnegative real power of a nonnegative operator acts on an eigenvector by the power of the
eigenvalue. The dimension is arbitrary; in finite dimension the exponent may be negative, see
`ContinuousLinearMap.rpow_apply_of_apply_eq_smul`. -/
theorem ContinuousLinearMap.rpow_apply_of_apply_eq_smul_of_nonneg [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : 0 ≤ A) {a t : ℝ} (ht : 0 ≤ t) {x : H} (hx : A x = (a : ℂ) • x) :
    (A ^ t) x = ((a ^ t : ℝ) : ℂ) • x := by
  have hs := IsSelfAdjoint.of_nonneg hA
  have := hs.isStarNormal
  have hc : Continuous fun z : ℂ ↦ ((z.re ^ t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((Real.continuous_rpow_const ht).comp Complex.continuous_re)
  rw [CFC.rpow_eq_cfc_real hA, cfc_real_eq_complex _ hs,
    cfc_apply_of_apply_eq_smul_of_continuous hc A hx, Complex.ofReal_re]
