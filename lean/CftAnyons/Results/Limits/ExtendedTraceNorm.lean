/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.ExtendedTraceNorm.Basic
public import CftAnyons.Results.Limits.ExtendedTraceNorm.FiniteDim
public import CftAnyons.Results.Limits.ExtendedTraceNorm.Svd
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The extended trace norm: ideal property, isometries, finite rank

The operator-ideal inequality for the extended trace norm, its invariance
under composition with isometries, and the finite-rank bound.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace CftAnyons

variable {H K H' K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K']

/-- The extended trace norm is an operator ideal norm.
`module: extended-trace-norm.ideal` -/
theorem extendedTraceNorm_comp_comp_le [CompleteSpace H] [CompleteSpace K] [CompleteSpace H']
    [CompleteSpace K'] (A : K →L[ℂ] K') (T : H →L[ℂ] K) (B : H' →L[ℂ] H) :
    extendedTraceNorm (A ∘L T ∘L B) ≤ ‖A‖ₑ * extendedTraceNorm T * ‖B‖ₑ := by
  refine extendedTraceNorm_le_of_testSum_le _ fun n e f he hf ↦ ?_
  classical
  set E : Submodule ℂ H := Submodule.span ℂ (Set.range fun k ↦ B (e k)) with hE
  set F : Submodule ℂ K :=
    Submodule.span ℂ (Set.range fun k ↦ ContinuousLinearMap.adjoint A (f k)) with hF
  have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨p, v, s, u, hv, hs0, hu1, _hinner, hsum, hexp⟩ := exists_compression T E F
  have hsqrtB : ∀ j, Real.sqrt (∑ k, ‖⟪v j, B (e k)⟫_ℂ‖ ^ 2) ≤ ‖B‖ := by
    intro j
    have hterm : ∀ k, ‖⟪v j, B (e k)⟫_ℂ‖ =
        ‖⟪e k, ContinuousLinearMap.adjoint B (v j)⟫_ℂ‖ := by
      intro k
      rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm]
      exact RCLike.norm_conj _
    have hB1 : ‖ContinuousLinearMap.adjoint B (v j)‖ ≤ ‖B‖ := by
      have h := norm_adjoint_apply_le B (v j)
      rwa [hv.norm_eq_one j, mul_one] at h
    calc Real.sqrt (∑ k, ‖⟪v j, B (e k)⟫_ℂ‖ ^ 2)
        = Real.sqrt (∑ k, ‖⟪e k, ContinuousLinearMap.adjoint B (v j)⟫_ℂ‖ ^ 2) := by
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hterm k]
      _ ≤ Real.sqrt (‖ContinuousLinearMap.adjoint B (v j)‖ ^ 2) :=
          Real.sqrt_le_sqrt (Orthonormal.sum_inner_products_le _ he)
      _ ≤ ‖B‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
          exact hB1
  have hsqrtA : ∀ j, Real.sqrt (∑ k, ‖⟪f k, A (u j)⟫_ℂ‖ ^ 2) ≤ ‖A‖ := by
    intro j
    have hA1 : ‖A (u j)‖ ≤ ‖A‖ :=
      (A.le_opNorm (u j)).trans (by
        have h1 := mul_le_mul_of_nonneg_left (hu1 j) (norm_nonneg A)
        rwa [mul_one] at h1)
    calc Real.sqrt (∑ k, ‖⟪f k, A (u j)⟫_ℂ‖ ^ 2)
        ≤ Real.sqrt (‖A (u j)‖ ^ 2) :=
          Real.sqrt_le_sqrt (Orthonormal.sum_inner_products_le _ hf)
      _ ≤ ‖A‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
          exact hA1
  have hCS : ∀ j, (∑ k, ‖⟪v j, B (e k)⟫_ℂ‖ * ‖⟪f k, A (u j)⟫_ℂ‖) ≤ ‖A‖ * ‖B‖ := by
    intro j
    calc (∑ k, ‖⟪v j, B (e k)⟫_ℂ‖ * ‖⟪f k, A (u j)⟫_ℂ‖)
        ≤ Real.sqrt (∑ k, ‖⟪v j, B (e k)⟫_ℂ‖ ^ 2) *
            Real.sqrt (∑ k, ‖⟪f k, A (u j)⟫_ℂ‖ ^ 2) :=
          sum_mul_le_sqrt_mul_sqrt _ _ (fun k ↦ norm_nonneg _) (fun k ↦ norm_nonneg _)
      _ ≤ ‖B‖ * ‖A‖ := mul_le_mul (hsqrtB j) (hsqrtA j) (Real.sqrt_nonneg _) (norm_nonneg B)
      _ = ‖A‖ * ‖B‖ := mul_comm _ _
  have hpt : ∀ k, ‖⟪f k, (A ∘L T ∘L B) (e k)⟫_ℂ‖ ≤
      ∑ j, s j * (‖⟪v j, B (e k)⟫_ℂ‖ * ‖⟪f k, A (u j)⟫_ℂ‖) := by
    intro k
    have hmem1 : B (e k) ∈ E := Submodule.subset_span ⟨k, rfl⟩
    have hmem2 : ContinuousLinearMap.adjoint A (f k) ∈ F := Submodule.subset_span ⟨k, rfl⟩
    have hcomp : ⟪f k, (A ∘L T ∘L B) (e k)⟫_ℂ =
        ∑ j, (s j : ℂ) * ⟪v j, B (e k)⟫_ℂ * ⟪f k, A (u j)⟫_ℂ := by
      have hexp' := hexp (B (e k)) hmem1 (ContinuousLinearMap.adjoint A (f k)) hmem2
      simp only [ContinuousLinearMap.comp_apply]
      rw [← ContinuousLinearMap.adjoint_inner_left, hexp']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left A (u j) (f k)]
    rw [hcomp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0 j), mul_assoc]
  have hreal : (∑ k, ‖⟪f k, (A ∘L T ∘L B) (e k)⟫_ℂ‖) ≤ ‖A‖ * ‖B‖ * ∑ j, s j := by
    calc (∑ k, ‖⟪f k, (A ∘L T ∘L B) (e k)⟫_ℂ‖)
        ≤ ∑ k, ∑ j, s j * (‖⟪v j, B (e k)⟫_ℂ‖ * ‖⟪f k, A (u j)⟫_ℂ‖) :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = ∑ j, ∑ k, s j * (‖⟪v j, B (e k)⟫_ℂ‖ * ‖⟪f k, A (u j)⟫_ℂ‖) := Finset.sum_comm
      _ = ∑ j, s j * (∑ k, ‖⟪v j, B (e k)⟫_ℂ‖ * ‖⟪f k, A (u j)⟫_ℂ‖) := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j, s j * (‖A‖ * ‖B‖) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hCS j) (hs0 j)
      _ = ‖A‖ * ‖B‖ * ∑ j, s j := by
          rw [← Finset.sum_mul]
          exact mul_comm _ _
  rw [sum_eNorm_eq_ofReal]
  calc ENNReal.ofReal (∑ k, ‖⟪f k, (A ∘L T ∘L B) (e k)⟫_ℂ‖)
      ≤ ENNReal.ofReal (‖A‖ * ‖B‖ * ∑ j, s j) := ENNReal.ofReal_le_ofReal hreal
    _ = ‖A‖ₑ * ENNReal.ofReal (∑ j, s j) * ‖B‖ₑ := by
        rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg A) (norm_nonneg B)),
          ENNReal.ofReal_mul (norm_nonneg A), ← eNorm_eq_ofReal_norm, ← eNorm_eq_ofReal_norm]
        ring
    _ ≤ ‖A‖ₑ * extendedTraceNorm T * ‖B‖ₑ := by
        gcongr

/-- The extended trace norm is invariant under composition with isometries
and adjoints of isometries. `module: extended-trace-norm.isometry` -/
theorem extendedTraceNorm_isometry_comp [CompleteSpace H] [CompleteSpace K] [CompleteSpace H']
    [CompleteSpace K'] (T : H →L[ℂ] K) (V : K →ₗᵢ[ℂ] K') (W : H →ₗᵢ[ℂ] H') :
    extendedTraceNorm (V.toContinuousLinearMap ∘L T ∘L
      ContinuousLinearMap.adjoint W.toContinuousLinearMap) = extendedTraceNorm T := by
  have hnormV : ‖V.toContinuousLinearMap‖ ≤ 1 := by
    refine V.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact le_of_eq (V.norm_map x)
  have hnormW1 : ‖W.toContinuousLinearMap‖ ≤ 1 := by
    refine W.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact le_of_eq (W.norm_map x)
  have hnormW : ‖ContinuousLinearMap.adjoint W.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (norm_adjoint_apply_le W.toContinuousLinearMap x).trans ?_
    calc ‖W.toContinuousLinearMap‖ * ‖x‖ ≤ 1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right hnormW1 (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  refine le_antisymm ?_ ?_
  · refine (extendedTraceNorm_comp_comp_le V.toContinuousLinearMap T
      (ContinuousLinearMap.adjoint W.toContinuousLinearMap)).trans ?_
    have hVe : ‖V.toContinuousLinearMap‖ₑ ≤ 1 := by
      rw [eNorm_eq_ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hnormV
    have hWe : ‖ContinuousLinearMap.adjoint W.toContinuousLinearMap‖ₑ ≤ 1 := by
      rw [eNorm_eq_ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hnormW
    calc ‖V.toContinuousLinearMap‖ₑ * extendedTraceNorm T *
          ‖ContinuousLinearMap.adjoint W.toContinuousLinearMap‖ₑ
        ≤ 1 * extendedTraceNorm T * 1 := by
          gcongr
      _ = extendedTraceNorm T := by simp
  · refine extendedTraceNorm_le_of_testSum_le _ fun n e f he hf ↦ ?_
    have hWk : ∀ k, ContinuousLinearMap.adjoint W.toContinuousLinearMap (W (e k)) = e k := by
      intro k
      have h := DFunLike.congr_fun (LinearIsometry.adjoint_comp_self W) (e k)
      rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
      exact h
    have htest := extendedTraceNorm_testSum_le
      (V.toContinuousLinearMap ∘L T ∘L ContinuousLinearMap.adjoint W.toContinuousLinearMap)
      (he.comp_linearIsometry W) (hf.comp_linearIsometry V)
    have heq : ∀ k, ⟪V (f k), (V.toContinuousLinearMap ∘L T ∘L
        ContinuousLinearMap.adjoint W.toContinuousLinearMap) (W (e k))⟫_ℂ =
        ⟪f k, T (e k)⟫_ℂ := by
      intro k
      simp only [ContinuousLinearMap.comp_apply, hWk k]
      exact LinearIsometry.inner_map_map V (f k) (T (e k))
    have hsum : (∑ k, ‖⟪f k, T (e k)⟫_ℂ‖ₑ) =
        ∑ k, ‖⟪(⇑V ∘ f) k, (V.toContinuousLinearMap ∘L T ∘L
          ContinuousLinearMap.adjoint W.toContinuousLinearMap) ((⇑W ∘ e) k)⟫_ℂ‖ₑ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Function.comp_apply]
      rw [heq k]
    rw [hsum]
    exact htest

/-- A finite-rank operator has extended trace norm at most its rank times
its operator norm. `module: extended-trace-norm.finite_rank` -/
theorem extendedTraceNorm_le_finrank_mul [CompleteSpace H] [CompleteSpace K] (T : H →L[ℂ] K)
    [FiniteDimensional ℂ (LinearMap.range T.toLinearMap)] :
    extendedTraceNorm T ≤
      (Module.finrank ℂ (LinearMap.range T.toLinearMap) : ℝ≥0∞) * ‖T‖ₑ := by
  refine extendedTraceNorm_le_of_testSum_le _ fun n e f he hf ↦ ?_
  classical
  set F : Submodule ℂ K := LinearMap.range T.toLinearMap with hF
  set b := stdOrthonormalBasis ℂ F with hb
  have hpt : ∀ k, ‖⟪f k, T (e k)⟫_ℂ‖ ≤
      ∑ j, ‖⟪((b j : F) : K), T (e k)⟫_ℂ‖ * ‖⟪f k, ((b j : F) : K)⟫_ℂ‖ := by
    intro k
    have hmem : T (e k) ∈ F := LinearMap.mem_range_self T.toLinearMap (e k)
    have hexp : T (e k) = ∑ j, ⟪((b j : F) : K), T (e k)⟫_ℂ • ((b j : F) : K) := by
      have h := b.sum_repr (⟨T (e k), hmem⟩ : F)
      have h2 : (⟨T (e k), hmem⟩ : F) = ∑ j, ⟪b j, (⟨T (e k), hmem⟩ : F)⟫_ℂ • b j := by
        conv_lhs => rw [← h]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [b.repr_apply_apply]
      have h3 := congrArg (fun x : F ↦ (x : K)) h2
      rw [Submodule.coe_sum] at h3
      refine h3.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [F.coe_inner (b j) (⟨T (e k), hmem⟩ : F), Submodule.coe_smul]
    have hcomp : ⟪f k, T (e k)⟫_ℂ =
        ∑ j, ⟪((b j : F) : K), T (e k)⟫_ℂ * ⟪f k, ((b j : F) : K)⟫_ℂ := by
      conv_lhs => rw [hexp]
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ inner_smul_right _ _ _
    rw [hcomp]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ le_of_eq (norm_mul _ _))
  have hCS : ∀ j, (∑ k, ‖⟪((b j : F) : K), T (e k)⟫_ℂ‖ *
      ‖⟪f k, ((b j : F) : K)⟫_ℂ‖) ≤ ‖T‖ := by
    intro j
    have hb1 : ‖((b j : F) : K)‖ = 1 := by
      rw [Submodule.norm_coe]
      exact b.orthonormal.norm_eq_one j
    have hsqrt1 : Real.sqrt (∑ k, ‖⟪((b j : F) : K), T (e k)⟫_ℂ‖ ^ 2) ≤ ‖T‖ := by
      have hterm : ∀ k, ‖⟪((b j : F) : K), T (e k)⟫_ℂ‖ =
          ‖⟪e k, ContinuousLinearMap.adjoint T (((b j : F) : K))⟫_ℂ‖ := by
        intro k
        rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm]
        exact RCLike.norm_conj _
      have hT1 : ‖ContinuousLinearMap.adjoint T (((b j : F) : K))‖ ≤ ‖T‖ := by
        have h := norm_adjoint_apply_le T (((b j : F) : K))
        rwa [hb1, mul_one] at h
      calc Real.sqrt (∑ k, ‖⟪((b j : F) : K), T (e k)⟫_ℂ‖ ^ 2)
          = Real.sqrt (∑ k,
              ‖⟪e k, ContinuousLinearMap.adjoint T (((b j : F) : K))⟫_ℂ‖ ^ 2) := by
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ by rw [hterm k]
        _ ≤ Real.sqrt (‖ContinuousLinearMap.adjoint T (((b j : F) : K))‖ ^ 2) :=
            Real.sqrt_le_sqrt (Orthonormal.sum_inner_products_le _ he)
        _ ≤ ‖T‖ := by
            rw [Real.sqrt_sq (norm_nonneg _)]
            exact hT1
    have hsqrt2 : Real.sqrt (∑ k, ‖⟪f k, ((b j : F) : K)⟫_ℂ‖ ^ 2) ≤ 1 := by
      calc Real.sqrt (∑ k, ‖⟪f k, ((b j : F) : K)⟫_ℂ‖ ^ 2)
          ≤ Real.sqrt (‖((b j : F) : K)‖ ^ 2) :=
            Real.sqrt_le_sqrt (Orthonormal.sum_inner_products_le _ hf)
        _ = 1 := by rw [Real.sqrt_sq (norm_nonneg _), hb1]
    calc (∑ k, ‖⟪((b j : F) : K), T (e k)⟫_ℂ‖ * ‖⟪f k, ((b j : F) : K)⟫_ℂ‖)
        ≤ Real.sqrt (∑ k, ‖⟪((b j : F) : K), T (e k)⟫_ℂ‖ ^ 2) *
            Real.sqrt (∑ k, ‖⟪f k, ((b j : F) : K)⟫_ℂ‖ ^ 2) :=
          sum_mul_le_sqrt_mul_sqrt _ _ (fun k ↦ norm_nonneg _) (fun k ↦ norm_nonneg _)
      _ ≤ ‖T‖ * 1 := mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  have hreal : (∑ k, ‖⟪f k, T (e k)⟫_ℂ‖) ≤ (Module.finrank ℂ F : ℝ) * ‖T‖ := by
    calc (∑ k, ‖⟪f k, T (e k)⟫_ℂ‖)
        ≤ ∑ k, ∑ j, ‖⟪((b j : F) : K), T (e k)⟫_ℂ‖ * ‖⟪f k, ((b j : F) : K)⟫_ℂ‖ :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = ∑ j, ∑ k, ‖⟪((b j : F) : K), T (e k)⟫_ℂ‖ * ‖⟪f k, ((b j : F) : K)⟫_ℂ‖ :=
          Finset.sum_comm
      _ ≤ ∑ _j : Fin (Module.finrank ℂ F), ‖T‖ :=
          Finset.sum_le_sum fun j _ ↦ hCS j
      _ = (Module.finrank ℂ F : ℝ) * ‖T‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_eNorm_eq_ofReal]
  have hRHS : (Module.finrank ℂ (LinearMap.range T.toLinearMap) : ℝ≥0∞) * ‖T‖ₑ =
      ENNReal.ofReal ((Module.finrank ℂ F : ℝ) * ‖T‖) := by
    rw [eNorm_eq_ofReal_norm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hRHS]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Conjugation by a contraction into a finite-dimensional space gives an operator whose trace norm
is at most the extended trace norm. Auxiliary to `module: extended-trace-norm.ideal`. -/
theorem traceNorm_conj_le_toReal [CompleteSpace H] [CompleteSpace K] [FiniteDimensional ℂ K]
    {T : H →L[ℂ] K} (hT : ‖T‖ ≤ 1) {Z : H →L[ℂ] H} (hZ : extendedTraceNorm Z ≠ ⊤) :
    traceNorm (T ∘L Z ∘L ContinuousLinearMap.adjoint T) ≤ (extendedTraceNorm Z).toReal := by
  have h₁ : ‖T‖ₑ ≤ 1 := by simpa [← ofReal_norm] using hT
  have h₂ : ‖ContinuousLinearMap.adjoint T‖ₑ ≤ 1 := by simpa [← ofReal_norm] using hT
  rw [← ENNReal.ofReal_le_iff_le_toReal hZ, ← extendedTraceNorm_eq_traceNorm]
  calc extendedTraceNorm (T ∘L Z ∘L ContinuousLinearMap.adjoint T) ≤
        ‖T‖ₑ * extendedTraceNorm Z * ‖ContinuousLinearMap.adjoint T‖ₑ :=
        extendedTraceNorm_comp_comp_le _ _ _
    _ ≤ 1 * extendedTraceNorm Z * 1 := by gcongr
    _ = extendedTraceNorm Z := by simp

end CftAnyons
