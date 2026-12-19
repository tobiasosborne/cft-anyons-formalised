/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExtendedTraceNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.OrderClosed

/-! # Basic estimates for the extended trace norm

Testing sums, the norm axioms, invariance under the adjoint, and lower
semicontinuity in the weak operator topology.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace
open Filter

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The enorm is the embedded norm. -/
theorem eNorm_eq_ofReal_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  rw [show ‖x‖ₑ = (‖x‖₊ : ℝ≥0∞) from rfl, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]

/-- A finite sum of enorms of complex numbers is the embedded sum of the norms. -/
theorem sum_eNorm_eq_ofReal {n : ℕ} (z : Fin n → ℂ) :
    ∑ k, ‖z k‖ₑ = ENNReal.ofReal (∑ k, ‖z k‖) := by
  simp_rw [eNorm_eq_ofReal_norm]
  exact (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ norm_nonneg _).symm

private theorem eNorm_conj (z : ℂ) : ‖(starRingEnd ℂ) z‖ₑ = ‖z‖ₑ := by
  rw [eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm, RCLike.norm_conj]

/-- Each testing sum is at most the extended trace norm. -/
theorem extendedTraceNorm_testSum_le (T : H →L[ℂ] K) {n : ℕ} {e : Fin n → H}
    {f : Fin n → K} (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) :
    ∑ k, ‖⟪f k, T (e k)⟫_ℂ‖ₑ ≤ extendedTraceNorm T :=
  le_iSup_of_le n (le_iSup_of_le e (le_iSup_of_le f (le_iSup_of_le he (le_iSup_of_le hf le_rfl))))

/-- The extended trace norm is the least upper bound of the testing sums. -/
theorem extendedTraceNorm_le_of_testSum_le (T : H →L[ℂ] K) {C : ℝ≥0∞}
    (h : ∀ (n : ℕ) (e : Fin n → H) (f : Fin n → K), Orthonormal ℂ e → Orthonormal ℂ f →
      (∑ k, ‖⟪f k, T (e k)⟫_ℂ‖ₑ) ≤ C) :
    extendedTraceNorm T ≤ C :=
  iSup_le fun n ↦ iSup_le fun e ↦ iSup_le fun f ↦ iSup_le fun he ↦ iSup_le fun hf ↦
    h n e f he hf

/-- The adjoint is bounded by the operator norm, pointwise. -/
theorem norm_adjoint_apply_le [CompleteSpace H] [CompleteSpace K] (A : H →L[ℂ] K) (y : K) :
    ‖ContinuousLinearMap.adjoint A y‖ ≤ ‖A‖ * ‖y‖ := by
  by_cases hy : ContinuousLinearMap.adjoint A y = 0
  · rw [hy, norm_zero]
    exact mul_nonneg (norm_nonneg A) (norm_nonneg y)
  have hpos : 0 < ‖ContinuousLinearMap.adjoint A y‖ := norm_pos_iff.mpr hy
  have hsq : ‖ContinuousLinearMap.adjoint A y‖ ^ 2 =
      RCLike.re ⟪y, A (ContinuousLinearMap.adjoint A y)⟫_ℂ := by
    have h := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right
      (ContinuousLinearMap.adjoint A) y
    rwa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply] at h
  have hle : ‖ContinuousLinearMap.adjoint A y‖ ^ 2 ≤
      (‖A‖ * ‖y‖) * ‖ContinuousLinearMap.adjoint A y‖ := by
    rw [hsq]
    refine ((RCLike.abs_re_le_norm _).trans' (le_abs_self _)).trans ?_
    refine (norm_inner_le_norm y _).trans ?_
    have h1 : ‖A (ContinuousLinearMap.adjoint A y)‖ ≤
        ‖A‖ * ‖ContinuousLinearMap.adjoint A y‖ := A.le_opNorm _
    calc ‖y‖ * ‖A (ContinuousLinearMap.adjoint A y)‖
        ≤ ‖y‖ * (‖A‖ * ‖ContinuousLinearMap.adjoint A y‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg y)
      _ = (‖A‖ * ‖y‖) * ‖ContinuousLinearMap.adjoint A y‖ := by ring
  have h2 : ‖ContinuousLinearMap.adjoint A y‖ * ‖ContinuousLinearMap.adjoint A y‖ ≤
      (‖A‖ * ‖y‖) * ‖ContinuousLinearMap.adjoint A y‖ := by
    rw [← pow_two]; exact hle
  exact le_of_mul_le_mul_right h2 hpos

/-- Cauchy–Schwarz for finite sums of nonnegative reals. -/
theorem sum_mul_le_sqrt_mul_sqrt {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) :
    ∑ k, a k * b k ≤ Real.sqrt (∑ k, a k ^ 2) * Real.sqrt (∑ k, b k ^ 2) := by
  have h1 : 0 ≤ ∑ k, a k * b k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (hb k)
  have h2 := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)
  rwa [Real.sqrt_sq h1,
    Real.sqrt_mul (Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k))] at h2

private theorem orthonormal_fin_one {e : H} (he : ‖e‖ = 1) :
    Orthonormal ℂ (fun _ : Fin 1 ↦ e) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hij : i = j := Subsingleton.elim i j
  subst hij
  simp [inner_self_eq_norm_sq_to_K, he]

private theorem extendedTraceNorm_zero : extendedTraceNorm (0 : H →L[ℂ] K) = 0 := by
  refine le_antisymm ?_ bot_le
  refine extendedTraceNorm_le_of_testSum_le _ fun n e f _ _ ↦ ?_
  simp

private theorem eNorm_le_extendedTraceNorm (T : H →L[ℂ] K) :
    ‖T‖ₑ ≤ extendedTraceNorm T := by
  rcases eq_or_ne (extendedTraceNorm T) ⊤ with h | h
  · rw [h]; exact le_top
  have hr : ENNReal.ofReal (extendedTraceNorm T).toReal = extendedTraceNorm T :=
    ENNReal.ofReal_toReal h
  rw [eNorm_eq_ofReal_norm, ← hr]
  refine ENNReal.ofReal_le_ofReal ?_
  refine T.opNorm_le_bound ENNReal.toReal_nonneg fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (norm_nonneg x)
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hTxp : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  have hnorm1 : ∀ z : H, z ≠ 0 → ‖(‖z‖ : ℂ)⁻¹ • z‖ = 1 := by
    intro z hz
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have hnorm2 : ∀ z : K, z ≠ 0 → ‖(‖z‖ : ℂ)⁻¹ • z‖ = 1 := by
    intro z hz
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have htest := extendedTraceNorm_testSum_le T
    (orthonormal_fin_one (hnorm1 x hx)) (orthonormal_fin_one (hnorm2 (T x) hTx))
  rw [Fin.sum_univ_one] at htest
  have hinner : ⟪(‖T x‖ : ℂ)⁻¹ • T x, T ((‖x‖ : ℂ)⁻¹ • x)⟫_ℂ = ((‖T x‖ / ‖x‖ : ℝ) : ℂ) := by
    rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    rw [show (starRingEnd ℂ) ((‖T x‖ : ℂ)⁻¹) = ((‖T x‖ : ℂ)⁻¹) by
      simp [Complex.conj_ofReal]]
    have e1 : ((‖T x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hTxp
    have e2 : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hxp
    rw [Complex.ofReal_div]
    field_simp
    norm_num [Complex.ofReal_pow]
  rw [hinner, eNorm_eq_ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), ← hr] at htest
  have hdiv : ‖T x‖ / ‖x‖ ≤ (extendedTraceNorm T).toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp htest
  rwa [div_le_iff₀ hxp] at hdiv

private theorem extendedTraceNorm_add_le (S T : H →L[ℂ] K) :
    extendedTraceNorm (S + T) ≤ extendedTraceNorm S + extendedTraceNorm T := by
  refine extendedTraceNorm_le_of_testSum_le _ fun n e f he hf ↦ ?_
  calc (∑ k, ‖⟪f k, (S + T) (e k)⟫_ℂ‖ₑ)
      = ∑ k, ‖⟪f k, S (e k)⟫_ℂ + ⟪f k, T (e k)⟫_ℂ‖ₑ := by
        congr 1
        ext k
        rw [add_apply, inner_add_right]
    _ ≤ ∑ k, (‖⟪f k, S (e k)⟫_ℂ‖ₑ + ‖⟪f k, T (e k)⟫_ℂ‖ₑ) :=
        Finset.sum_le_sum fun k _ ↦ eNorm_add_le _ _
    _ = (∑ k, ‖⟪f k, S (e k)⟫_ℂ‖ₑ) + ∑ k, ‖⟪f k, T (e k)⟫_ℂ‖ₑ := Finset.sum_add_distrib
    _ ≤ extendedTraceNorm S + extendedTraceNorm T :=
        add_le_add (extendedTraceNorm_testSum_le S he hf) (extendedTraceNorm_testSum_le T he hf)

private theorem extendedTraceNorm_smul_le (c : ℂ) (T : H →L[ℂ] K) :
    extendedTraceNorm (c • T) ≤ ‖c‖ₑ * extendedTraceNorm T := by
  refine extendedTraceNorm_le_of_testSum_le _ fun n e f he hf ↦ ?_
  calc (∑ k, ‖⟪f k, (c • T) (e k)⟫_ℂ‖ₑ)
      = ∑ k, ‖c‖ₑ * ‖⟪f k, T (e k)⟫_ℂ‖ₑ := by
        congr 1
        ext k
        rw [smul_apply, inner_smul_right, ← smul_eq_mul, eNorm_smul]
    _ = ‖c‖ₑ * ∑ k, ‖⟪f k, T (e k)⟫_ℂ‖ₑ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖c‖ₑ * extendedTraceNorm T := by
        gcongr
        exact extendedTraceNorm_testSum_le T he hf

private theorem extendedTraceNorm_smul (c : ℂ) (T : H →L[ℂ] K) :
    extendedTraceNorm (c • T) = ‖c‖ₑ * extendedTraceNorm T := by
  by_cases hc : c = 0
  · simp [hc, extendedTraceNorm_zero]
  refine le_antisymm (extendedTraceNorm_smul_le c T) ?_
  have h := extendedTraceNorm_smul_le c⁻¹ (c • T)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  have hc1 : ‖c‖ₑ * ‖c⁻¹‖ₑ = 1 := by
    rw [← eNorm_smul, smul_eq_mul, mul_inv_cancel₀ hc, eNorm_eq_ofReal_norm]
    simp
  calc ‖c‖ₑ * extendedTraceNorm T
      ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * extendedTraceNorm (c • T)) := by
        gcongr
    _ = extendedTraceNorm (c • T) := by rw [← mul_assoc, hc1, one_mul]

private theorem extendedTraceNorm_adjoint_le [CompleteSpace H] [CompleteSpace K]
    (T : H →L[ℂ] K) :
    extendedTraceNorm (ContinuousLinearMap.adjoint T) ≤ extendedTraceNorm T := by
  refine extendedTraceNorm_le_of_testSum_le _ fun n g h hg hh ↦ ?_
  have heq : ∀ k, ‖⟪h k, ContinuousLinearMap.adjoint T (g k)⟫_ℂ‖ₑ =
      ‖⟪g k, T (h k)⟫_ℂ‖ₑ := by
    intro k
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, eNorm_conj]
  rw [Finset.sum_congr rfl (fun k _ ↦ heq k)]
  exact extendedTraceNorm_testSum_le T hh hg

private theorem extendedTraceNorm_adjoint [CompleteSpace H] [CompleteSpace K]
    (T : H →L[ℂ] K) :
    extendedTraceNorm (ContinuousLinearMap.adjoint T) = extendedTraceNorm T :=
  le_antisymm (extendedTraceNorm_adjoint_le T) (by
    simpa using extendedTraceNorm_adjoint_le (ContinuousLinearMap.adjoint T))

private theorem extendedTraceNorm_eq_zero_iff (T : H →L[ℂ] K) :
    extendedTraceNorm T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have hle := eNorm_le_extendedTraceNorm T
    rw [h] at hle
    exact eNorm_eq_zero.mp (le_antisymm hle bot_le)
  · intro h
    rw [h]
    exact extendedTraceNorm_zero

/-- The extended trace norm dominates the operator norm, is subadditive and
absolutely homogeneous, is invariant under the adjoint, and vanishes exactly
at zero. `module: extended-trace-norm.norm` -/
theorem extendedTraceNorm_isNorm [CompleteSpace H] [CompleteSpace K] (S T : H →L[ℂ] K) (c : ℂ) :
    ‖T‖ₑ ≤ extendedTraceNorm T ∧
    extendedTraceNorm (S + T) ≤ extendedTraceNorm S + extendedTraceNorm T ∧
    extendedTraceNorm (c • T) = ‖c‖ₑ * extendedTraceNorm T ∧
    extendedTraceNorm (ContinuousLinearMap.adjoint T) = extendedTraceNorm T ∧
    (extendedTraceNorm T = 0 ↔ T = 0) :=
  ⟨eNorm_le_extendedTraceNorm T, extendedTraceNorm_add_le S T, extendedTraceNorm_smul c T,
    extendedTraceNorm_adjoint T, extendedTraceNorm_eq_zero_iff T⟩

/-- The extended trace norm is lower semicontinuous for pointwise weak
convergence of matrix elements along a nontrivial filter.
`module: extended-trace-norm.lower_semicontinuous` -/
theorem extendedTraceNorm_le_of_tendsto [CompleteSpace H] [CompleteSpace K] {ι : Type*}
    {l : Filter ι} [l.NeBot]
    (T : ι → H →L[ℂ] K) (T₀ : H →L[ℂ] K)
    (hT : ∀ x y, Filter.Tendsto (fun i ↦ ⟪y, T i x⟫_ℂ) l (nhds ⟪y, T₀ x⟫_ℂ))
    (C : ℝ≥0∞) (hC : ∀ᶠ i in l, extendedTraceNorm (T i) ≤ C) : extendedTraceNorm T₀ ≤ C := by
  refine extendedTraceNorm_le_of_testSum_le _ fun n e f he hf ↦ ?_
  have htend : Filter.Tendsto (fun i ↦ ∑ k, ‖⟪f k, T i (e k)⟫_ℂ‖ₑ) l
      (nhds (∑ k, ‖⟪f k, T₀ (e k)⟫_ℂ‖ₑ)) := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    exact (continuous_eNorm.tendsto _).comp (hT (e k) (f k))
  exact le_of_tendsto_of_tendsto htend tendsto_const_nhds
    (hC.mono fun i hi ↦ (extendedTraceNorm_testSum_le (T i) he hf).trans hi)

end CftAnyons
