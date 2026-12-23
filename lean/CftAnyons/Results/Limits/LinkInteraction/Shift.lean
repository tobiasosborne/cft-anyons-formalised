/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BandApproximation
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# A low band after subtracting the lowest energy

If an operator has the energy `q + s K` as a band, where `K` is nonnegative with a ground state,
then its lowest energy is close to `q`. After subtracting it and dividing by `s` the band is `K`.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A band approximation with worse constants. -/
theorem IsBandApproximation.mono {h : E →L[ℂ] E} {K : X →L[ℂ] X} {J : X →L[ℂ] E}
    {p q g p' q' g' : ℝ} (hB : IsBandApproximation h K J p q g) (hp : p ≤ p') (hq : q ≤ q')
    (hg : g' ≤ g) : IsBandApproximation h K J p' q' g' := by
  obtain ⟨B, h1, h2, h3, h4⟩ := hB
  exact ⟨B, h1, h2.trans hp, h3.trans hq, fun y hy ↦ le_trans (by gcongr) (h4 y hy)⟩

/-- A band approximation in other coordinates of the large space. -/
theorem IsBandApproximation.conj {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [CompleteSpace E'] {h : E →L[ℂ] E} {K : X →L[ℂ] X} {J : X →L[ℂ] E} {p q g : ℝ}
    (hB : IsBandApproximation h K J p q g) (Θ : E ≃ₗᵢ[ℂ] E') :
    IsBandApproximation ((Θ : E →L[ℂ] E') ∘L h ∘L (Θ.symm : E' →L[ℂ] E)) K
      ((Θ : E →L[ℂ] E') ∘L J) p q g := by
  obtain ⟨B, h1, h2, h3, h4⟩ := hB
  refine ⟨Θ.toLinearIsometry.comp B, fun x ↦ ?_, ?_, ?_, fun y hy ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h1 x
    exact ⟨z, by simpa using congrArg Θ hz⟩
  · refine le_trans (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_) h2
    refine le_trans (le_of_eq ?_) ((B.toContinuousLinearMap - J).le_opNorm x)
    calc _ = ‖Θ (B x - J x)‖ := by simp
      _ = _ := by rw [Θ.norm_map]; rfl
  · convert h3 using 3
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    simp [adjoint_inner_right]
  · have h5 := h4 (Θ.symm y) fun z hz ↦ by
      obtain ⟨x, rfl⟩ := hz
      have := hy (Θ (B x)) ⟨x, by simp⟩
      rwa [← Θ.inner_map_map, Θ.apply_symm_apply]
    rw [Θ.symm.norm_map] at h5
    rwa [← Θ.inner_map_map, Θ.apply_symm_apply] at h5

/-- A self-adjoint operator on a finite-dimensional space has a lowest eigenvalue. -/
theorem exists_lowest_eigenvalue [FiniteDimensional ℂ E] [Nontrivial E] {M : E →L[ℂ] E}
    (hM : IsSelfAdjoint M) : ∃ e : ℝ, (∀ y, e * ‖y‖ ^ 2 ≤ (⟪y, M y⟫_ℂ).re) ∧
      ∃ ξ, ‖ξ‖ = 1 ∧ M ξ = (e : ℂ) • ξ := by
  have hs : (M : E →ₗ[ℂ] E).IsSymmetric := isSelfAdjoint_iff_isSymmetric.1 hM
  obtain ⟨ξ, hξ⟩ := hs.hasEigenvalue_iInf_of_finiteDimensional.exists_hasEigenvector
  refine ⟨⨅ x : { x : E // x ≠ 0 }, RCLike.re ⟪(M : E →ₗ[ℂ] E) x, x⟫_ℂ / ‖(x : E)‖ ^ 2,
    fun y ↦ ?_, (‖ξ‖⁻¹ : ℂ) • ξ, ?_, ?_⟩
  rotate_left
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ.2)]
  · have h := hξ.apply_eq_smul
    rw [map_smul, ← coe_coe, h, smul_comm]
    rfl
  · obtain rfl | hy := eq_or_ne y 0
    · simp
    have hbdd : BddBelow (Set.range fun x : { x : E // x ≠ 0 } ↦
        RCLike.re ⟪(M : E →ₗ[ℂ] E) x, x⟫_ℂ / ‖(x : E)‖ ^ 2) := by
      refine ⟨-‖M‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hx : 0 < ‖(x : E)‖ ^ 2 := by have := norm_pos_iff.2 x.2; positivity
      rw [le_div_iff₀ hx]
      have h1 := (abs_le.1 (Complex.abs_re_le_norm ⟪M x, x⟫_ℂ)).1
      have h2 := (norm_inner_le_norm (𝕜 := ℂ) (M x) (x : E)).trans
        (mul_le_mul_of_nonneg_right (M.le_opNorm x) (norm_nonneg _))
      simp only [RCLike.re_to_complex, coe_coe]
      nlinarith
    have h1 := ciInf_le hbdd ⟨y, hy⟩
    have hy' : 0 < ‖y‖ ^ 2 := by have := norm_pos_iff.2 hy; positivity
    have h2 := (le_div_iff₀ hy').1 h1
    rwa [← inner_conj_symm, Complex.conj_re]

/-- Subtraction of the lowest energy. The unit vector `φ` shows that it is at most `a`, which is
below the energies `g` off the band. -/
theorem IsBandApproximation.sub_lowest [FiniteDimensional ℂ E] {M : E →L[ℂ] E} {K : X →L[ℂ] X}
    {J : X →L[ℂ] E} {p δ g q s a : ℝ} (hM : IsSelfAdjoint M) (hs : 0 < s)
    (hB : IsBandApproximation M ((q : ℂ) • 1 + (s : ℂ) • K) J p δ g) (hK : 0 ≤ K)
    (hK0 : ∃ ψ, ψ ≠ 0 ∧ K ψ = 0) {φ : E} (hφ : ‖φ‖ = 1) (hφa : (⟪φ, M φ⟫_ℂ).re ≤ a)
    (ha : a < g) : ∃ e : ℝ, let L := ((s⁻¹ : ℝ) : ℂ) • (M - (e : ℂ) • 1)
      0 ≤ L ∧ (∃ ψ, ψ ≠ 0 ∧ L ψ = 0) ∧ IsBandApproximation L K J p (2 * δ / s) ((g - a) / s) := by
  have : Nontrivial E := ⟨φ, 0, fun h ↦ by simp [h] at hφ⟩
  obtain ⟨e, he, ξ, hξ, hMξ⟩ := exists_lowest_eigenvalue hM
  have hea : e ≤ a := by simpa [hφ] using (he φ).trans hφa
  obtain ⟨B, h1, h2, h3, h4⟩ := hB
  set B' := B.toContinuousLinearMap
  have hin (u : X) : |(⟪B u, M (B u)⟫_ℂ).re - (q * ‖u‖ ^ 2 + s * (⟪u, K u⟫_ℂ).re)| ≤
      δ * ‖u‖ ^ 2 := by
    have h5 : ((⟪B u, M (B u)⟫_ℂ).re - (q * ‖u‖ ^ 2 + s * (⟪u, K u⟫_ℂ).re)) =
        (⟪u, (adjoint B' ∘L M ∘L B' - ((q : ℂ) • 1 + (s : ℂ) • K)) u⟫_ℂ).re := by
      rw [sub_apply, inner_sub_right, comp_apply, adjoint_inner_right, add_apply, smul_apply,
        smul_apply, inner_add_right, inner_smul_right, inner_smul_right, Complex.sub_re,
        Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      congr 3
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    rw [h5]
    calc _ ≤ ‖u‖ * (δ * ‖u‖) := (Complex.abs_re_le_norm _).trans
          ((norm_inner_le_norm _ _).trans (by gcongr; exact le_of_opNorm_le _ h3 u))
      _ = _ := by ring
  have hKn (u : X) : 0 ≤ (⟪u, K u⟫_ℂ).re :=
    (nonneg_iff_isPositive.1 hK).re_inner_nonneg_right u
  have hup : e ≤ q + δ := by
    obtain ⟨ψ, hψ, hψK⟩ := hK0
    have h5 := (abs_le.1 (hin ψ)).2
    have h6 := he (B ψ)
    rw [B.norm_map] at h6
    rw [hψK, inner_zero_right, Complex.zero_re, mul_zero, add_zero] at h5
    have : 0 < ‖ψ‖ ^ 2 := by have := norm_pos_iff.2 hψ; positivity
    exact le_of_mul_le_mul_right (by linarith) this
  have hBB (x : X) : adjoint B' (B' x) = x := congrArg (fun T ↦ T x) B.adjoint_comp_self
  have hlow : q - δ ≤ e := by
    set u := adjoint B' ξ
    set y := ξ - B u
    have hy : y ∈ (LinearMap.range B.toLinearMap)ᗮ := by
      rintro _ ⟨x, rfl⟩
      change ⟪B' x, ξ - B' (adjoint B' ξ)⟫_ℂ = 0
      rw [← adjoint_inner_right, map_sub, hBB, sub_self, inner_zero_right]
    have hyB (x : X) : ⟪y, B x⟫_ℂ = 0 := by
      exact inner_eq_zero_symm.1 (hy _ ⟨x, rfl⟩)
    have hyM : ⟪y, M y⟫_ℂ = (e * ‖y‖ ^ 2 : ℝ) := by
      obtain ⟨z, hz⟩ := h1 u
      have hz' : M (B u) = B z := hz.symm
      have hyξ : ⟪y, ξ⟫_ℂ = ⟪y, y⟫_ℂ := by
        rw [show ξ = y + B u by simp [y], inner_add_right, hyB, add_zero]
      rw [show M y = (e : ℂ) • ξ - B z by rw [← hMξ, ← hz', ← map_sub], inner_sub_right, hyB,
        sub_zero, inner_smul_right, hyξ, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have hy0 : y = 0 := by
      have h5 := h4 y hy
      rw [hyM, Complex.ofReal_re] at h5
      by_contra hne
      have : 0 < ‖y‖ ^ 2 := by have := norm_pos_iff.2 hne; positivity
      exact absurd (le_of_mul_le_mul_right h5 this) (by linarith)
    have hξu : ξ = B u := sub_eq_zero.1 hy0
    have hu : ‖u‖ = 1 := by rw [← B.norm_map, ← hξu, hξ]
    have h5 := (abs_le.1 (hin u)).1
    have h6 : (⟪B u, M (B u)⟫_ℂ).re = e := by
      rw [← hξu, hMξ, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
      simp
    rw [h6, hu] at h5
    nlinarith [mul_nonneg hs.le (hKn u)]
  have hs' : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  have hsL (y : E) : (⟪y, (((s⁻¹ : ℝ) : ℂ) • (M - (e : ℂ) • 1)) y⟫_ℂ).re =
      s⁻¹ * ((⟪y, M y⟫_ℂ).re - e * ‖y‖ ^ 2) := by
    rw [smul_apply, sub_apply, smul_apply, inner_smul_right, inner_sub_right, inner_smul_right,
      Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul]
    congr 3
    exact inner_self_eq_norm_sq (𝕜 := ℂ) y
  refine ⟨e, ?_, ⟨ξ, fun h ↦ by simp [h] at hξ, by simp [hMξ]⟩, B, fun x ↦ ?_, h2, ?_,
    fun y hy ↦ ?_⟩
  · rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨?_, fun y ↦ ?_⟩
    · exact .smul (Complex.conj_ofReal _) (hM.sub (.smul (Complex.conj_ofReal _) (.one _)))
    · rw [reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re, RCLike.re_to_complex, hsL]
      exact mul_nonneg hs' (sub_nonneg.2 (he y))
  · obtain ⟨z, hz⟩ := h1 x
    refine ⟨((s⁻¹ : ℝ) : ℂ) • (z - (e : ℂ) • x), ?_⟩
    have hz' : B z = M (B x) := hz
    change B _ = _
    rw [B.map_smul, B.map_sub, B.map_smul, hz']
    rfl
  · have h5 : adjoint B' ∘L (((s⁻¹ : ℝ) : ℂ) • (M - (e : ℂ) • 1)) ∘L B' - K =
        ((s⁻¹ : ℝ) : ℂ) • ((adjoint B' ∘L M ∘L B' - ((q : ℂ) • 1 + (s : ℂ) • K)) +
          ((q - e : ℝ) : ℂ) • 1) := by
      have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have h6 : adjoint B' ∘L (((s⁻¹ : ℝ) : ℂ) • (M - (e : ℂ) • 1)) ∘L B' =
          ((s⁻¹ : ℝ) : ℂ) • (adjoint B' ∘L M ∘L B' - (e : ℂ) • 1) := by
        rw [smul_comp, comp_smul, sub_comp, comp_sub, smul_comp, comp_smul]
        congr 3
        exact ContinuousLinearMap.ext hBB
      have h7 : K = ((s⁻¹ : ℝ) : ℂ) • ((s : ℂ) • K) := by
        rw [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hs0, one_smul]
      rw [h6, h7, ← smul_sub, ← h7, Complex.ofReal_sub]
      congr 1
      module
    rw [h5, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs', mul_comm, ← div_eq_mul_inv]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, two_mul]
    exact add_le_add h3 ((mul_le_of_le_one_right (abs_nonneg _) norm_id_le).trans
      (abs_le.2 ⟨by linarith, by linarith⟩))
  · rw [hsL, div_eq_inv_mul, mul_assoc]
    have h5 := h4 y hy
    have : (g - a) * ‖y‖ ^ 2 ≤ (⟪y, M y⟫_ℂ).re - e * ‖y‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hea (sq_nonneg ‖y‖)]
    gcongr

end CftAnyons
