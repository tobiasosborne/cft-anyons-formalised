/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Reconstruction.RankMargin

/-!
# One-sided comparison across a refinement step

Module `one-sided-comparison`. The rank bound with a zero-dimensional excluded
subspace compares the bottoms of the corresponding sectors. A separate slope
hypothesis then bounds the mass.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace TensorProduct
open ContinuousLinearMap

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- If the adjoint of the refinement sends zero-detail vectors over `S'ᗮ` into `Sᗮ`,
their inner products with the images of vectors in `S` vanish.
`module: one-sided-comparison.orthogonal` -/
theorem inner_tmul_eq_zero_of_adjoint_mem_orthogonal {E F K : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (U : K →L[ℂ] E ⊗[ℂ] F) (ω : F) (S' : Submodule ℂ E) (S : Submodule ℂ K)
    (hV : ∀ η ∈ S'ᗮ, (U†) (η ⊗ₜ[ℂ] ω) ∈ Sᗮ) :
    ∀ ξ ∈ S, ∀ η ∈ S'ᗮ, ⟪η ⊗ₜ[ℂ] ω, U ξ⟫_ℂ = 0 := by
  intro ξ hξ η hη
  rw [← U.adjoint_inner_left]
  exact Submodule.inner_left_of_mem_orthogonal hξ (hV η hη)

/-- A coarse form bound on `S'` gives a fine form bound on `S` through the refinement.
`module: one-sided-comparison.bottom` -/
theorem refinement_bottom_form_ge {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (D' : E →L[ℂ] E)
    (hD' : 0 ≤ D') (N : F →L[ℂ] F) (hN : IsSelfAdjoint N) (ω : F) (hω : ‖ω‖ = 1) (hNω : N ω = 0)
    (hN1 : ∀ y, ⟪ω, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N y⟫_ℂ) (c : ℝ) (hc : 0 ≤ c)
    (S' : Submodule ℂ E) (w : ℝ) (hw : ∀ x ∈ S', w * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D' x⟫_ℂ)
    (D : K →L[ℂ] K) (U : K →L[ℂ] E ⊗[ℂ] F) (hU : U† ∘L U = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : U† ∘L (1 + (D'.rTensor F + c • N.lTensor E)) ∘L U ≤ (1 + ε) • (1 + D))
    (S : Submodule ℂ K) (hUS : ∀ ξ ∈ S, ∀ η ∈ S'ᗮ, ⟪η ⊗ₜ[ℂ] ω, U ξ⟫_ℂ = 0) :
    ∀ x ∈ S, ((1 + ε)⁻¹ * (1 + min w c) - 1) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ := by
  obtain ⟨P, hPdim, hP⟩ :=
    refinement_rank_step D' hD' N hN ω hω hNω hN1 c hc S' ⊥ w (fun x hx _ ↦ hw x hx)
      D U hU ε hε h S hUS
  have hPbot : P = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.mp (by simpa using hPdim))
  subst P
  exact fun x hx ↦ hP x hx (by simp)

/-- The fine eigenvalue and the refinement loss bound the coarse form constant.
`module: one-sided-comparison.projection` -/
theorem one_add_le_of_refinement_eigenvector {E F K : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (D' : E →L[ℂ] E) (hD' : 0 ≤ D') (N : F →L[ℂ] F) (hN : IsSelfAdjoint N) (ω : F) (hω : ‖ω‖ = 1)
    (hNω : N ω = 0) (hN1 : ∀ y, ⟪ω, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N y⟫_ℂ) (c : ℝ)
    (hc : 0 ≤ c) (S' : Submodule ℂ E) (w : ℝ) (hw : ∀ x ∈ S', w * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D' x⟫_ℂ)
    (D : K →L[ℂ] K) (U : K →L[ℂ] E ⊗[ℂ] F) (hU : U† ∘L U = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : U† ∘L (1 + (D'.rTensor F + c • N.lTensor E)) ∘L U ≤ (1 + ε) • (1 + D))
    (S : Submodule ℂ K) (hUS : ∀ ξ ∈ S, ∀ η ∈ S'ᗮ, ⟪η ⊗ₜ[ℂ] ω, U ξ⟫_ℂ = 0) (hwc : w ≤ c) (e : ℝ)
    (ξ : K) (hξS : ξ ∈ S) (hξ0 : ξ ≠ 0) (hξ : D ξ = (e : ℂ) • ξ) :
    1 + w ≤ (1 + ε) * (1 + e) := by
  have hform := refinement_bottom_form_ge D' hD' N hN ω hω hNω hN1 c hc S' w hw
    D U hU ε hε h S hUS ξ hξS
  rw [min_eq_left hwc, hξ, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq] at hform
  have hbound := le_of_mul_le_mul_right hform (pow_pos (norm_pos_iff.2 hξ0) 2)
  have hε1 : 0 < 1 + ε := by positivity
  exact (inv_mul_le_iff₀ hε1).1 (by linarith only [hbound])

/-- When the detail cost is at least two and both values are at most four fifths,
the difference of the coarse and fine values is at most `9 / 5 * ε`.
`module: one-sided-comparison.projection_numbers` -/
theorem sub_le_of_refinement_eigenvector {E F K : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (D' : E →L[ℂ] E) (hD' : 0 ≤ D') (N : F →L[ℂ] F) (hN : IsSelfAdjoint N) (ω : F) (hω : ‖ω‖ = 1)
    (hNω : N ω = 0) (hN1 : ∀ y, ⟪ω, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N y⟫_ℂ) (c : ℝ)
    (hc : 2 ≤ c) (S' : Submodule ℂ E) (w : ℝ) (hw : ∀ x ∈ S', w * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D' x⟫_ℂ)
    (D : K →L[ℂ] K) (U : K →L[ℂ] E ⊗[ℂ] F) (hU : U† ∘L U = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : U† ∘L (1 + (D'.rTensor F + c • N.lTensor E)) ∘L U ≤ (1 + ε) • (1 + D))
    (S : Submodule ℂ K) (hUS : ∀ ξ ∈ S, ∀ η ∈ S'ᗮ, ⟪η ⊗ₜ[ℂ] ω, U ξ⟫_ℂ = 0) (hw45 : w ≤ 4 / 5)
    (e : ℝ) (ξ : K) (hξS : ξ ∈ S) (hξ0 : ξ ≠ 0) (hξ : D ξ = (e : ℂ) • ξ) (he : e ≤ 4 / 5) :
    w - e ≤ 9 / 5 * ε := by
  have hproj := one_add_le_of_refinement_eigenvector D' hD' N hN ω hω hNω hN1 c
    (by linarith only [hc]) S' w hw D U hU ε hε h S hUS (by linarith only [hw45, hc])
    e ξ hξS hξ0 hξ
  calc
    w - e ≤ ε * (1 + e) := by linarith only [hproj]
    _ ≤ 9 / 5 * ε := by
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_right (by linarith only [he]) hε

/-- A slope lower bound with remainder `R` and an upper bound `a`
on the difference of the sector values bound `n * |μ|`.
`module: one-sided-comparison.slope` -/
theorem mul_abs_le_of_slope (w e a ς R μ m n : ℝ) (hς : 0 < ς) (hmn : 2 * m ≤ n)
    (hproj : w - e ≤ a) (hslope : ς * (n * |μ| - m * |μ|) - R ≤ w - e) :
    n * |μ| ≤ 2 / ς * (a + R) := by
  have hmass := mul_le_mul_of_nonneg_right hmn (mul_nonneg hς.le (abs_nonneg μ))
  rw [div_mul_eq_mul_div₀, le_div_iff₀ hς]
  nlinarith only [hmass, hproj, hslope]

/-- The refinement estimate and a slope lower bound on the difference of the sector values
give an upper bound on `n * |μ|`.
`module: one-sided-comparison.comparison` -/
theorem mul_abs_mass_le_of_refinement {E F K : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (D' : E →L[ℂ] E) (hD' : 0 ≤ D') (N : F →L[ℂ] F) (hN : IsSelfAdjoint N) (ω : F) (hω : ‖ω‖ = 1)
    (hNω : N ω = 0) (hN1 : ∀ y, ⟪ω, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N y⟫_ℂ) (c : ℝ)
    (hc : 2 ≤ c) (S' : Submodule ℂ E) (w : ℝ) (hw : ∀ x ∈ S', w * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D' x⟫_ℂ)
    (D : K →L[ℂ] K) (U : K →L[ℂ] E ⊗[ℂ] F) (hU : U† ∘L U = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : U† ∘L (1 + (D'.rTensor F + c • N.lTensor E)) ∘L U ≤ (1 + ε) • (1 + D))
    (S : Submodule ℂ K) (hUS : ∀ ξ ∈ S, ∀ η ∈ S'ᗮ, ⟪η ⊗ₜ[ℂ] ω, U ξ⟫_ℂ = 0) (hw45 : w ≤ 4 / 5)
    (e : ℝ) (ξ : K) (hξS : ξ ∈ S) (hξ0 : ξ ≠ 0) (hξ : D ξ = (e : ℂ) • ξ) (he : e ≤ 4 / 5)
    (ς R μ m n : ℝ) (hς : 0 < ς) (hmn : 2 * m ≤ n) (hslope : ς * (n * |μ| - m * |μ|) - R ≤ w - e) :
    n * |μ| ≤ 2 / ς * (9 / 5 * ε + R) := by
  have hproj := sub_le_of_refinement_eigenvector D' hD' N hN ω hω hNω hN1 c hc S' w hw
    D U hU ε hε h S hUS hw45 e ξ hξS hξ0 hξ he
  exact mul_abs_le_of_slope w e (9 / 5 * ε) ς R μ m n hς hmn hproj hslope

end CftAnyons
