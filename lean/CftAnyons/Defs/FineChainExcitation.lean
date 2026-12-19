/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FineChain

/-! # The excitation operator of a fine chain -/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace CftAnyons.FineChain

variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (c : FineChain N H)

/-- The Hamiltonian with the ground energy subtracted. `db: fine-chain-excitation` -/
noncomputable def G : H →L[ℂ] H := (c.a : ℂ) • (∑ r, c.U r) - (c.groundEnergy : ℂ) • 1

/-- The excitation operator in terms of the site operators. `db: fine-chain-excitation` -/
theorem G_eq : c.G = (c.a : ℂ) • (∑ r, c.U r) - (c.groundEnergy : ℂ) • 1 := rfl

/-- The excitation operator is positive. `db: fine-chain-excitation` -/
theorem G_nonneg : 0 ≤ c.G := c.excitation_nonneg

/-- The excitation operator annihilates the ground vector. `db: fine-chain-excitation` -/
@[simp] theorem G_apply_Ω : c.G c.Ω = 0 := c.excitation_apply_Ω

/-- The excitation operator is self-adjoint. `db: fine-chain-excitation` -/
theorem G_isSelfAdjoint : IsSelfAdjoint c.G := .of_nonneg c.G_nonneg

/-- A ground-vector double commutator is the sum of two excitation forms.
`db: fine-chain-excitation` -/
theorem inner_energy (X : H →L[ℂ] H) :
    ⟪c.Ω, ⁅star X, ⁅c.G, X⁆⁆ c.Ω⟫_ℂ =
      ⟪X c.Ω, c.G (X c.Ω)⟫_ℂ + ⟪star X c.Ω, c.G (star X c.Ω)⟫_ℂ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, sub_apply, mul_apply_eq_comp, inner_sub_right,
    c.G_apply_Ω, map_zero, sub_zero, star_eq_adjoint]
  rw [adjoint_inner_right]
  have hz : ⟪c.Ω, c.G (X (X.adjoint c.Ω))⟫_ℂ = 0 := by
    rw [← c.G_isSelfAdjoint.adjoint_eq, adjoint_inner_right, c.G_apply_Ω, inner_zero_left]
  rw [hz, zero_sub, sub_neg_eq_add]
  congr 1
  exact (adjoint_inner_left X _ _).symm

end CftAnyons.FineChain
