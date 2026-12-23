/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HilbertBasisDiagonal
public import CftAnyons.ForMathlib.HilbertBasisSum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Unitaries that are diagonal in a Hilbert basis -/

@[expose] public section

open ContinuousLinearMap

/-- Every family of numbers of modulus one is the diagonal of a unitary. -/
theorem HilbertBasis.exists_unitary_apply_eq_smul {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ = 1) : ∃ U : unitary (H →L[ℂ] H), ∀ i, (U : H →L[ℂ] H) (b i) = a i • b i := by
  obtain ⟨A, hA⟩ := b.exists_apply_eq_smul zero_le_one fun i ↦ (ha i).le
  obtain ⟨B, hB⟩ := b.exists_apply_eq_smul (a := fun i ↦ star (a i)) zero_le_one
    fun i ↦ (norm_star _).trans_le (ha i).le
  have hAB : star A = B := b.ext_clm fun i ↦ b.ext_inner fun k ↦ by
    rw [star_eq_adjoint, adjoint_inner_right, hA, hB, inner_smul_left, inner_smul_right]
    obtain rfl | hk := eq_or_ne k i
    · rfl
    · simp [b.orthonormal.2 hk]
  refine ⟨⟨A, ?_⟩, hA⟩
  rw [Unitary.mem_iff, hAB]
  exact ⟨b.ext_clm fun i ↦ by simp [hA, hB, smul_smul, Complex.mul_conj', ha],
    b.ext_clm fun i ↦ by simp [hA, hB, smul_smul, Complex.conj_mul', ha]⟩
