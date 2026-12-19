/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.ExtendedTraceNorm.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Finite-dimensional singular value decomposition and compression

The singular value decomposition of an operator between finite-dimensional
inner product spaces, from the eigenbasis of `Z† ∘L Z`, and its application
to the compression of a bounded operator to two finite-dimensional
subspaces.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace CftAnyons

/-- Singular value decomposition of a continuous linear map between
finite-dimensional complex inner product spaces: in an orthonormal basis
`b` of the domain, `Z (b j) = s j • u j` with `s j ≥ 0`, the `u j` with
`s j ≠ 0` orthonormal, and `Z x = ∑ j, (s j * ⟪b j, x⟫) • u j`. -/
theorem exists_svd {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (Z : E →L[ℂ] F) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (s : Fin (Module.finrank ℂ E) → ℝ) (u : Fin (Module.finrank ℂ E) → F),
      (∀ j, 0 ≤ s j) ∧ (∀ j, ‖u j‖ ≤ 1) ∧ (∀ j, Z (b j) = (s j : ℂ) • u j) ∧
      (∀ j, ⟪u j, Z (b j)⟫_ℂ = (s j : ℂ)) ∧
      (∀ i j, s i ≠ 0 → s j ≠ 0 → ⟪u i, u j⟫_ℂ = if i = j then 1 else 0) ∧
      ∀ x, Z x = ∑ j, ((s j : ℂ) * ⟪b j, x⟫_ℂ) • u j := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  have hsym : ((ContinuousLinearMap.adjoint Z ∘L Z : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  set b := hsym.eigenvectorBasis rfl with hb
  have hAapply : ∀ j, (ContinuousLinearMap.adjoint Z ∘L Z) (b j) =
      (hsym.eigenvalues rfl j : ℂ) • b j := fun j ↦ hsym.apply_eigenvectorBasis rfl j
  have hlam_eq : ∀ j, (hsym.eigenvalues rfl j : ℂ) = (‖Z (b j)‖ : ℂ) ^ 2 := by
    intro j
    have h1 : ⟪b j, (ContinuousLinearMap.adjoint Z ∘L Z) (b j)⟫_ℂ =
        (hsym.eigenvalues rfl j : ℂ) := by
      rw [hAapply j, inner_smul_right, inner_self_eq_norm_sq_to_K,
        b.orthonormal.norm_eq_one j, RCLike.ofReal_one, one_pow, mul_one]
    have h2 : ⟪b j, (ContinuousLinearMap.adjoint Z ∘L Z) (b j)⟫_ℂ =
        (‖Z (b j)‖ : ℂ) ^ 2 := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      norm_num [Complex.ofReal_pow]
    rw [h1] at h2
    exact h2
  have hZZ : ∀ i j, ⟪Z (b i), Z (b j)⟫_ℂ =
      if i = j then (‖Z (b j)‖ : ℂ) ^ 2 else 0 := by
    intro i j
    have hstep : ⟪Z (b i), Z (b j)⟫_ℂ =
        (hsym.eigenvalues rfl j : ℂ) * ⟪b i, b j⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        hAapply j, inner_smul_right]
    rw [hstep, hlam_eq j, (orthonormal_iff_ite.mp b.orthonormal) i j]
    by_cases hij : i = j <;> simp [hij]
  have hZbj : ∀ j, Z (b j) = (‖Z (b j)‖ : ℂ) •
      (if ‖Z (b j)‖ = 0 then (0 : F) else ((‖Z (b j)‖ : ℂ))⁻¹ • Z (b j)) := by
    intro j
    by_cases h0 : ‖Z (b j)‖ = 0
    · rw [ite_eq_left h0, smul_zero]
      exact norm_eq_zero.mp h0
    · have e0 : ((‖Z (b j)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
      rw [ite_eq_right h0, smul_smul, mul_inv_cancel₀ e0, one_smul]
  have hu_norm : ∀ j, ‖if ‖Z (b j)‖ = 0 then (0 : F)
      else ((‖Z (b j)‖ : ℂ))⁻¹ • Z (b j)‖ ≤ 1 := by
    intro j
    by_cases h0 : ‖Z (b j)‖ = 0
    · rw [ite_eq_left h0, norm_zero]
      exact zero_le_one
    · rw [ite_eq_right h0, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ h0]
  have hu_norm_eq : ∀ j, ‖Z (b j)‖ ≠ 0 →
      ‖if ‖Z (b j)‖ = 0 then (0 : F) else ((‖Z (b j)‖ : ℂ))⁻¹ • Z (b j)‖ = 1 := by
    intro j h0
    rw [ite_eq_right h0, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ h0]
  refine ⟨b, fun j ↦ ‖Z (b j)‖,
    fun j ↦ if ‖Z (b j)‖ = 0 then (0 : F) else ((‖Z (b j)‖ : ℂ))⁻¹ • Z (b j),
    fun j ↦ norm_nonneg _, hu_norm, hZbj, ?_, ?_, ?_⟩
  · intro j
    by_cases h0 : ‖Z (b j)‖ = 0
    · change ⟪(if ‖Z (b j)‖ = 0 then (0 : F) else ((‖Z (b j)‖ : ℂ))⁻¹ • Z (b j)),
        Z (b j)⟫_ℂ = (‖Z (b j)‖ : ℂ)
      rw [ite_eq_left h0, inner_zero_left, h0]
      simp
    · rw [hZbj j, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm_eq j h0,
        RCLike.ofReal_one, one_pow, mul_one]
  · intro i j hi hj
    have e0i : ((‖Z (b i)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
    have e0j : ((‖Z (b j)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hj
    change ⟪(if ‖Z (b i)‖ = 0 then (0 : F) else ((‖Z (b i)‖ : ℂ))⁻¹ • Z (b i)),
      (if ‖Z (b j)‖ = 0 then (0 : F) else ((‖Z (b j)‖ : ℂ))⁻¹ • Z (b j))⟫_ℂ = _
    rw [ite_eq_right hi, ite_eq_right hj, inner_smul_left, inner_smul_right,
      show (starRingEnd ℂ) ((‖Z (b i)‖ : ℂ))⁻¹ = ((‖Z (b i)‖ : ℂ))⁻¹ by
        simp [Complex.conj_ofReal], hZZ i j]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      field_simp
      simp
    · rw [ite_eq_right hij, ite_eq_right hij]
      simp
  · intro x
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Z ((b.repr x).ofLp j • b j) = _
    rw [b.repr_apply_apply, map_smul, hZbj j, smul_smul, mul_comm]

/-- Compression of a bounded operator `T` to finite-dimensional subspaces
`E` of the domain and `F` of the codomain: singular values `s j` whose sum
is at most the extended trace norm of `T`, and the expansion
`⟪y, T x⟫ = ∑ j, s j * ⟪v j, x⟫ * ⟪y, u j⟫` for `x ∈ E`, `y ∈ F`. -/
theorem exists_compression {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] K) (E : Submodule ℂ H) (F : Submodule ℂ K)
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] :
    ∃ (p : ℕ) (v : Fin p → H) (s : Fin p → ℝ) (u : Fin p → K),
      Orthonormal ℂ v ∧ (∀ j, 0 ≤ s j) ∧ (∀ j, ‖u j‖ ≤ 1) ∧
      (∀ j, ⟪u j, T (v j)⟫_ℂ = (s j : ℂ)) ∧
      ENNReal.ofReal (∑ j, s j) ≤ extendedTraceNorm T ∧
      ∀ (x : H), x ∈ E → ∀ (y : K), y ∈ F →
        ⟪y, T x⟫_ℂ = ∑ j, (s j : ℂ) * ⟪v j, x⟫_ℂ * ⟪y, u j⟫_ℂ := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  set Z : E →L[ℂ] F := F.orthogonalProjectionOnto ∘L T ∘L E.subtypeL with hZ
  obtain ⟨b, s, u, hs0, hu1, _hZbj, hinner, huorth, hexp⟩ := exists_svd Z
  have hproj : ∀ (x' : E), Z x' = F.orthogonalProjectionOnto (T (x' : H)) := by
    intro x'
    simp [hZ]
  have hv : Orthonormal ℂ (fun j ↦ ((b j : E) : H)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← E.coe_inner (b i) (b j)]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  have hinnerK : ∀ j, ⟪((u j : F) : K), T (((b j : E) : H))⟫_ℂ = (s j : ℂ) := by
    intro j
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u j)
      (T (((b j : E) : H))), ← hproj (b j)]
    exact hinner j
  refine ⟨_, fun j ↦ ((b j : E) : H), s, fun j ↦ ((u j : F) : K), hv, hs0,
    fun j ↦ by simpa using hu1 j, hinnerK, ?_, ?_⟩
  · set J : Finset (Fin (Module.finrank ℂ E)) := Finset.univ.filter (fun j ↦ s j ≠ 0) with hJ
    set e : Fin J.card ≃ J := (J.orderIsoOfFin rfl).toEquiv with he
    have hsJ : ∀ j : Fin J.card, s (e j).1 ≠ 0 := by
      intro j
      have hmem : (e j).1 ∈ Finset.univ.filter (fun j ↦ s j ≠ 0) := (e j).2
      exact (Finset.mem_filter.mp hmem).2
    have hvorth : Orthonormal ℂ (fun j ↦ ((b (e j).1 : E) : H)) :=
      hv.comp _ (fun i j hij ↦ e.injective (Subtype.ext hij))
    have huorth' : Orthonormal ℂ (fun j ↦ ((u (e j).1 : F) : K)) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [← F.coe_inner (u (e i).1) (u (e j).1),
        huorth (e i).1 (e j).1 (hsJ i) (hsJ j)]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : (e i).1 ≠ (e j).1 := fun hh ↦ hij (e.injective (Subtype.ext hh))
        simp [hij, hne]
    have htest := extendedTraceNorm_testSum_le T hvorth huorth'
    have hsum_eq : (∑ k, ‖⟪((u (e k).1 : F) : K), T (((b (e k).1 : E) : H))⟫_ℂ‖ₑ) =
        ENNReal.ofReal (∑ k, s (e k).1) := by
      rw [sum_eNorm_eq_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinnerK (e k).1, Complex.norm_real, Real.norm_of_nonneg (hs0 _)]
    have hsumJ : (∑ k, s (e k).1) = ∑ j, s j := by
      calc (∑ k, s (e k).1) = ∑ j : J, s j.1 := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        _ = ∑ j ∈ J, s j := Finset.sum_coe_sort J s
        _ = ∑ j, s j := Finset.sum_subset (Finset.subset_univ J) (fun j _ hj ↦ by
            by_contra hjj
            exact hj (show j ∈ J from Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjj⟩))
    rw [← hsumJ, ← hsum_eq]
    exact htest
  · intro x hx y hy
    have h1 : ⟪y, T x⟫_ℂ = ⟪(⟨y, hy⟩ : F), Z (⟨x, hx⟩ : E)⟫_ℂ := by
      rw [hproj (⟨x, hx⟩ : E)]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨y, hy⟩ : F) (T x)).symm
    rw [h1, hexp (⟨x, hx⟩ : E), inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, E.coe_inner (b j) (⟨x, hx⟩ : E), F.coe_inner (⟨y, hy⟩ : F) (u j)]

end CftAnyons
