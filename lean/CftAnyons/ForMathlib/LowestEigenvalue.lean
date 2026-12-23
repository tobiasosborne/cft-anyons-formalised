/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The lowest eigenvalue of a self-adjoint operator

In finite dimension the form of a self-adjoint operator is bounded below by its lowest eigenvalue,
which has a unit eigenvector.
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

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

end CftAnyons
