/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HilbertBasisDiagonal
public import CftAnyons.ForMathlib.HilbertBasisEmbedding

/-!
# Weighted permutations of a Hilbert basis

A bounded family of weights and a permutation of the indices of a Hilbert basis define a bounded
operator. Symmetry of a bounded operator can be tested on a Hilbert basis.
-/

@[expose] public section

open scoped InnerProductSpace

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A permutation of the indices of a Hilbert basis, with a bounded family of weights, is a bounded
operator. -/
theorem exists_apply_eq_smul_perm (b : HilbertBasis ι ℂ H) (σ : Equiv.Perm ι) {a : ι → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) : ∃ A : H →L[ℂ] H, ∀ i, A (b i) = a i • b (σ i) := by
  obtain ⟨D, hD⟩ := b.exists_apply_eq_smul hC ha
  obtain ⟨J, hJ⟩ := b.exists_isometryEquiv_of_equiv b σ
  exact ⟨(J.toContinuousLinearEquiv : H →L[ℂ] H) ∘L D, fun i ↦ by simp [hD, hJ]⟩

/-- A bounded operator that is symmetric on a Hilbert basis is self-adjoint. -/
theorem isSelfAdjoint_of_inner_eq (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H}
    (h : ∀ i j, ⟪A (b i), b j⟫_ℂ = ⟪b i, A (b j)⟫_ℂ) : IsSelfAdjoint A := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine b.ext_clm fun j ↦ b.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, h]

end HilbertBasis
