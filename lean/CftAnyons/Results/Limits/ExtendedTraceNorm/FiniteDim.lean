/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.TraceNorm
public import CftAnyons.Results.Limits.ExtendedTraceNorm.Basic
public import CftAnyons.Results.Limits.ExtendedTraceNorm.Svd
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The extended trace norm in finite dimension

On a finite-dimensional space the extended trace norm agrees with the
trace norm `traceNorm`, by trace duality in both directions.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem extendedTraceNorm_le_ofReal_traceNorm [CompleteSpace H]
    [FiniteDimensional ℂ H] (X : H →L[ℂ] H) :
    extendedTraceNorm X ≤ ENNReal.ofReal (traceNorm X) := by
  refine extendedTraceNorm_le_of_testSum_le _ fun n e f he hf ↦ ?_
  classical
  have hφ : ∀ k : Fin n, ∃ φ : ℂ, ‖φ‖ = 1 ∧
      φ * ⟪f k, X (e k)⟫_ℂ = (‖⟪f k, X (e k)⟫_ℂ‖ : ℂ) := by
    intro k
    by_cases hα : ⟪f k, X (e k)⟫_ℂ = 0
    · exact ⟨1, norm_one, by simp [hα]⟩
    · refine ⟨(‖⟪f k, X (e k)⟫_ℂ‖ : ℂ) / ⟪f k, X (e k)⟫_ℂ, ?_, div_mul_cancel₀ _ hα⟩
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hα)
  choose φ hφ1 hφ2 using hφ
  set Y : H →L[ℂ] H := ∑ k, φ k • InnerProductSpace.rankOne ℂ (e k) (f k) with hY
  have hYapply : ∀ h : H, Y h = ∑ k, (φ k * ⟪f k, h⟫_ℂ) • e k := by
    intro h
    rw [hY, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
  have hYnorm : ‖Y‖ ≤ 1 := by
    refine Y.opNorm_le_bound zero_le_one fun h ↦ ?_
    rw [one_mul]
    have hz : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hkey : ⟪Y h, Y h⟫_ℂ = ∑ k, ((‖⟪f k, h⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hYapply h, Orthonormal.inner_sum he]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hz, norm_mul, hφ1 k, one_mul]
    have hsq : ‖Y h‖ ^ 2 = ∑ k, ‖⟪f k, h⟫_ℂ‖ ^ 2 := by
      have hnorm : ‖⟪Y h, Y h⟫_ℂ‖ = ‖Y h‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
      rw [hkey, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)] at hnorm
      exact hnorm.symm
    have hle : ‖Y h‖ ^ 2 ≤ ‖h‖ ^ 2 :=
      hsq.trans_le (Orthonormal.sum_inner_products_le h hf)
    have hsqrt := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have htrace : LinearMap.trace ℂ H ((Y * X : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      ((∑ k, ‖⟪f k, X (e k)⟫_ℂ‖ : ℝ) : ℂ) := by
    have hYX : Y * X = ∑ k, φ k • InnerProductSpace.rankOne ℂ (e k)
        (ContinuousLinearMap.adjoint X (f k)) := by
      rw [hY, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_mul_assoc, ContinuousLinearMap.mul_def]
      congr 1
      ext z
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
        ContinuousLinearMap.adjoint_inner_left]
    rw [hYX, ContinuousLinearMap.toLinearMap_sum, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, InnerProductSpace.trace_rankOne,
      smul_eq_mul, ContinuousLinearMap.adjoint_inner_left]
    exact hφ2 k
  have hle : (∑ k, ‖⟪f k, X (e k)⟫_ℂ‖) ≤ traceNorm X := by
    have h := (traceNorm_dual X).1 Y hYnorm
    rw [htrace, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)] at h
    exact h
  rw [sum_eNorm_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal hle

private theorem ofReal_traceNorm_le_extendedTraceNorm [CompleteSpace H]
    [FiniteDimensional ℂ H] (X : H →L[ℂ] H) :
    ENNReal.ofReal (traceNorm X) ≤ extendedTraceNorm X := by
  classical
  obtain ⟨b, s, u, hs0, hu1, _hXbj, hinner, huorth, hexp⟩ := exists_svd X
  have hsum_le : ENNReal.ofReal (∑ j, s j) ≤ extendedTraceNorm X := by
    set J : Finset (Fin (Module.finrank ℂ H)) := Finset.univ.filter (fun j ↦ s j ≠ 0) with hJ
    set e : Fin J.card ≃ J := (J.orderIsoOfFin rfl).toEquiv with he
    have hsJ : ∀ j : Fin J.card, s (e j).1 ≠ 0 := by
      intro j
      have hmem : (e j).1 ∈ Finset.univ.filter (fun j ↦ s j ≠ 0) := (e j).2
      exact (Finset.mem_filter.mp hmem).2
    have hvorth : Orthonormal ℂ (fun j ↦ b (e j).1) :=
      b.orthonormal.comp _ (fun i j hij ↦ e.injective (Subtype.ext hij))
    have huorth' : Orthonormal ℂ (fun j ↦ u (e j).1) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [huorth (e i).1 (e j).1 (hsJ i) (hsJ j)]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : (e i).1 ≠ (e j).1 := fun hh ↦ hij (e.injective (Subtype.ext hh))
        simp [hij, hne]
    have htest := extendedTraceNorm_testSum_le X hvorth huorth'
    have hsum_eq : (∑ k, ‖⟪u (e k).1, X (b (e k).1)⟫_ℂ‖ₑ) =
        ENNReal.ofReal (∑ k, s (e k).1) := by
      rw [sum_eNorm_eq_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinner (e k).1, Complex.norm_real, Real.norm_of_nonneg (hs0 _)]
    have hsumJ : (∑ k, s (e k).1) = ∑ j, s j := by
      calc (∑ k, s (e k).1) = ∑ j : J, s j.1 := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        _ = ∑ j ∈ J, s j := Finset.sum_coe_sort J s
        _ = ∑ j, s j := Finset.sum_subset (Finset.subset_univ J) (fun j _ hj ↦ by
            by_contra hjj
            exact hj (show j ∈ J from Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjj⟩))
    rw [← hsumJ, ← hsum_eq]
    exact htest
  have htrace_le : traceNorm X ≤ ∑ j, s j := by
    obtain ⟨Y, hYnorm, hYtr⟩ := (traceNorm_dual X).2
    have hXeq : X = ∑ j, (s j : ℂ) • InnerProductSpace.rankOne ℂ (u j) (b j) := by
      ext x
      rw [hexp x, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
    have htr : LinearMap.trace ℂ H ((Y * X : H →L[ℂ] H) : H →ₗ[ℂ] H) =
        ∑ j, (s j : ℂ) * ⟪b j, Y (u j)⟫_ℂ := by
      have hYX : Y * X =
          ∑ j, (s j : ℂ) • InnerProductSpace.rankOne ℂ (Y (u j)) (b j) := by
        rw [hXeq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul_comm, ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne]
      rw [hYX, ContinuousLinearMap.toLinearMap_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.toLinearMap_smul, map_smul, InnerProductSpace.trace_rankOne,
        smul_eq_mul]
    have hnorm_tr : ‖((traceNorm X : ℝ) : ℂ)‖ ≤ ∑ j, s j := by
      rw [← hYtr, htr]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0 j)]
      have h1 : ‖⟪b j, Y (u j)⟫_ℂ‖ ≤ 1 := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [b.orthonormal.norm_eq_one j, one_mul]
        refine (Y.le_opNorm (u j)).trans ?_
        simpa using mul_le_mul hYnorm (hu1 j) (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul_of_nonneg_left h1 (hs0 j)
      rwa [mul_one] at h2
    rwa [Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg X)] at hnorm_tr
  exact (ENNReal.ofReal_le_ofReal htrace_le).trans hsum_le

/-- In finite dimension the extended trace norm agrees with the trace norm.
`module: extended-trace-norm.finite_dim` -/
theorem extendedTraceNorm_eq_traceNorm [CompleteSpace H] [FiniteDimensional ℂ H]
    (X : H →L[ℂ] H) :
    extendedTraceNorm X = ENNReal.ofReal (traceNorm X) :=
  le_antisymm (extendedTraceNorm_le_ofReal_traceNorm X)
    (ofReal_traceNorm_le_extendedTraceNorm X)

end CftAnyons
