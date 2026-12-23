/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BandApproximation
public import CftAnyons.ForMathlib.LoewnerForm
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Subtraction of the ground energy from a Hamiltonian with a low band

A band approximation can be rescaled. If the approximate energy has the lowest eigenvalue `e₀`, then
the lowest eigenvalue of the Hamiltonian is as close to `e₀` as the energies are, and subtracting it
doubles the error of the energy at most.
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

section Scale

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A band approximation can be multiplied by a nonnegative number.
Auxiliary to `module: static-chain.main`. -/
theorem IsBandApproximation.smul {h : E →L[ℂ] E} {K : X →L[ℂ] X} {J : X →L[ℂ] E} {p q g c : ℝ}
    (hB : IsBandApproximation h K J p q g) (hc : 0 ≤ c) :
    IsBandApproximation ((c : ℂ) • h) ((c : ℂ) • K) J p (c * q) (c * g) := by
  obtain ⟨B, hinv, hp, hq, hg⟩ := hB
  refine ⟨B, fun x ↦ Submodule.smul_mem _ _ (hinv x), hp, ?_, fun y hy ↦ ?_⟩
  · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← smul_sub, norm_smul,
      Complex.norm_of_nonneg hc]
    gcongr
  · rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg y hy) hc

/-- The constants of a band approximation can be weakened.
Auxiliary to `module: static-chain.main`. -/
theorem IsBandApproximation.mono {h : E →L[ℂ] E}
    {K : X →L[ℂ] X} {J : X →L[ℂ] E} {p q g p' q' g' : ℝ} (hB : IsBandApproximation h K J p q g)
    (hp : p ≤ p') (hq : q ≤ q') (hg : g' ≤ g) : IsBandApproximation h K J p' q' g' := by
  obtain ⟨B, hinv, hp', hq', hg'⟩ := hB
  exact ⟨B, hinv, hp'.trans hp, hq'.trans hq, fun y hy ↦
    (mul_le_mul_of_nonneg_right hg (sq_nonneg _)).trans (hg' y hy)⟩

end Scale

private theorem re_inner_smul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : ℝ) (x : E) : (⟪x, (e : ℂ) • x⟫_ℂ).re = e * ‖x‖ ^ 2 := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  norm_cast

/-- A self-adjoint operator on a nonzero finite-dimensional space has a lowest eigenvalue.
Auxiliary to `module: static-chain.main`. -/
theorem exists_lowest_eigenvalue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [Nontrivial E] {h : E →L[ℂ] E}
    (hh : IsSelfAdjoint h) :
    ∃ e : ℝ, (∃ φ, φ ≠ 0 ∧ h φ = (e : ℂ) • φ) ∧ ∀ x, e * ‖x‖ ^ 2 ≤ (⟪x, h x⟫_ℂ).re := by
  have hs := hh.isSymmetric
  obtain ⟨φ, hφ⟩ := hs.hasEigenvalue_iInf_of_finiteDimensional.exists_hasEigenvector
  refine ⟨_, ⟨φ, hφ.2, hφ.apply_eq_smul⟩, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx' : 0 < ‖x‖ ^ 2 := by positivity
    rw [← le_div_iff₀ hx', show ⟪x, h x⟫_ℂ = ⟪h x, x⟫_ℂ from (hs x x).symm]
    refine ciInf_le (f := fun x : { x : E // x ≠ 0 } ↦ RCLike.re ⟪h x, x⟫_ℂ / ‖(x : E)‖ ^ 2)
      ⟨-‖h‖, ?_⟩ ⟨x, hx⟩
    rintro _ ⟨y, rfl⟩
    have hy : 0 < ‖(y : E)‖ ^ 2 := by have := norm_pos_iff.2 y.2; positivity
    rw [le_div_iff₀ hy]
    have h1 := (abs_le.1 ((RCLike.abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (h y) y))).1
    have h2 := mul_le_mul_of_nonneg_right (h.le_opNorm y) (norm_nonneg (y : E))
    nlinarith

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

/-- Let `h` have the energy `K` as a band with the error `δ` and let `e₀` be the lowest eigenvalue
of `K`. The lowest eigenvalue `e` of `h` differs from `e₀` by at most `δ`, and `h - e` has the
energy `K - e₀` as a band. Auxiliary to `module: static-chain.main`. -/
theorem IsBandApproximation.exists_sub_lowest {h : E →L[ℂ] E} {K : X →L[ℂ] X} {J : X →L[ℂ] E}
    {p δ g e₀ : ℝ} (hB : IsBandApproximation h K J p δ g) (hh : IsSelfAdjoint h)
    (hK : 0 ≤ K - (e₀ : ℂ) • 1) (hK0 : ∃ ψ, ψ ≠ 0 ∧ (K - (e₀ : ℂ) • 1) ψ = 0)
    (hg : e₀ - δ ≤ g) :
    ∃ e : ℝ, 0 ≤ h - (e : ℂ) • 1 ∧ (∃ ψ, ψ ≠ 0 ∧ (h - (e : ℂ) • 1) ψ = 0) ∧
      IsBandApproximation (h - (e : ℂ) • 1) (K - (e₀ : ℂ) • 1) J p (2 * δ) (g - (e₀ + δ)) := by
  obtain ⟨B, hinv, hp, hq, hgap⟩ := hB
  obtain ⟨ψ, hψ, hKψ⟩ := hK0
  have : Nontrivial E := ⟨⟨B ψ, 0, fun h ↦ hψ (B.injective (h.trans B.map_zero.symm))⟩⟩
  obtain ⟨e, ⟨φ, hφ, hhφ⟩, he⟩ := exists_lowest_eigenvalue hh
  set B' := B.toContinuousLinearMap with hB'
  have hBB : adjoint B' ∘L B' = 1 := by
    ext1 x
    exact ext_inner_right ℂ fun y ↦ by
      rw [comp_apply, adjoint_inner_left]; exact B.inner_map_map x y
  -- the energies of the band
  have hR (z : X) : |(⟪B z, h (B z)⟫_ℂ).re - (⟪z, K z⟫_ℂ).re| ≤ δ * ‖z‖ ^ 2 := by
    have h1 : (⟪B z, h (B z)⟫_ℂ).re - (⟪z, K z⟫_ℂ).re =
        (⟪z, (adjoint B' ∘L h ∘L B' - K) z⟫_ℂ).re := by
      rw [sub_apply, inner_sub_right, Complex.sub_re,
        comp_apply, adjoint_inner_right]
      rfl
    rw [h1]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h2 := (le_opNorm (adjoint B' ∘L h ∘L B' - K) z).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg z))
    nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg z)]
  have hKe (z : X) : e₀ * ‖z‖ ^ 2 ≤ (⟪z, K z⟫_ℂ).re := by
    have h1 := (nonneg_iff_isPositive.1 hK).re_inner_nonneg_right z
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, map_sub,
      RCLike.re_to_complex, RCLike.re_to_complex, re_inner_smul_self] at h1
    linarith
  -- the two bounds of `e`
  have hle : e ≤ e₀ + δ := by
    have h1 := he (B ψ)
    have h2 := (abs_le.1 (hR ψ)).2
    have h3 : K ψ = (e₀ : ℂ) • ψ := by simpa [sub_eq_zero] using hKψ
    have h4 : (⟪ψ, K ψ⟫_ℂ).re = e₀ * ‖ψ‖ ^ 2 := by
      rw [h3, re_inner_smul_self]
    have h5 : 0 < ‖ψ‖ ^ 2 := by have := norm_pos_iff.2 hψ; positivity
    rw [B.norm_map] at h1
    exact le_of_mul_le_mul_right (by linarith) h5
  have hge : e₀ - δ ≤ e := by
    set z := adjoint B' φ
    set y := φ - B z with hy
    have hyB : ∀ x, ⟪B x, y⟫_ℂ = 0 := fun x ↦ by
      rw [hy, inner_sub_right, B.inner_map_map, sub_eq_zero]
      exact (adjoint_inner_right B' x φ).symm
    have hyr : y ∈ (LinearMap.range B.toLinearMap)ᗮ := by
      rintro _ ⟨x, rfl⟩; exact hyB x
    obtain ⟨u, hu⟩ := hinv z
    have hu : B u = h (B z) := hu
    have hφ' : φ = B z + y := by simp [hy]
    have h1 : (⟪φ, h φ⟫_ℂ).re = (⟪B z, h (B z)⟫_ℂ).re + (⟪y, h y⟫_ℂ).re := by
      have h2 : ⟪B z, h y⟫_ℂ = 0 := by
        rw [show ⟪B z, h y⟫_ℂ = ⟪h (B z), y⟫_ℂ from (hh.isSymmetric (B z) y).symm, ← hu, hyB]
      have h3 : ⟪y, h (B z)⟫_ℂ = 0 := by rw [← inner_conj_symm, ← hu, hyB, map_zero]
      rw [hφ', map_add, inner_add_left, inner_add_right, inner_add_right, h2, h3]
      simp
    have h2 : ‖φ‖ ^ 2 = ‖z‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [hφ', sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hyB z), B.norm_map]
      ring
    have h3 : (⟪φ, h φ⟫_ℂ).re = e * ‖φ‖ ^ 2 := by
      rw [hhφ, re_inner_smul_self]
    have h4 := (abs_le.1 (hR z)).1
    have h5 := hKe z
    have h6 := hgap y hyr
    have h7 : 0 < ‖φ‖ ^ 2 := by have := norm_pos_iff.2 hφ; positivity
    have h8 := mul_le_mul_of_nonneg_right hg (sq_nonneg ‖y‖)
    refine le_of_mul_le_mul_right ?_ h7
    rw [← h3, h1, h2]
    linarith
  refine ⟨e, ?_, ⟨φ, hφ, by simp [hhφ]⟩, B, fun x ↦ ?_, hp, ?_, fun y hy ↦ ?_⟩
  · refine sub_nonneg.2 (le_of_re_inner_le
      (IsSelfAdjoint.smul (Complex.conj_ofReal e) (IsSelfAdjoint.one _)) hh
      fun x ↦ ?_)
    rw [smul_apply, one_apply_eq_self]
    exact (re_inner_smul_self e x).trans_le (he x)
  · exact Submodule.sub_mem _ (hinv x) ⟨(e : ℂ) • x, by simp⟩
  · have h1 : adjoint B' ∘L (h - (e : ℂ) • 1) ∘L B' - (K - (e₀ : ℂ) • 1) =
        (adjoint B' ∘L h ∘L B' - K) - ((e - e₀ : ℝ) : ℂ) • (1 : X →L[ℂ] X) := by
      rw [← hBB]
      ext1 x
      simp
      module
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖((e - e₀ : ℝ) : ℂ) • (1 : X →L[ℂ] X)‖ ≤ δ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h3 : |e - e₀| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
      calc |e - e₀| * ‖(1 : X →L[ℂ] X)‖ ≤ |e - e₀| * 1 := by
            gcongr; exact ContinuousLinearMap.norm_id_le
        _ ≤ δ := by rwa [mul_one]
    linarith
  · have h1 := hgap y hy
    rw [sub_apply, inner_sub_right, smul_apply, one_apply_eq_self, Complex.sub_re,
      re_inner_smul_self]
    have h3 := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y‖)
    linarith

end CftAnyons
