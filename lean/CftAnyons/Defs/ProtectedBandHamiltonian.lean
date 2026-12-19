/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ReturnRegister
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # The protected-band Hamiltonian -/

@[expose] public section

open scoped TensorProduct

namespace CftAnyons.ReturnRegister

/-- The Hamiltonian on the data space tensored with the register. The data Hamiltonian acts
against the distinguished register line. The register Hamiltonians act on the two data sectors.
`db: protected-band-hamiltonian` -/
noncomputable def hamiltonian {a b : ℝ} {φ : ℝ → ℂ} {n : ℕ} (S : ReturnRegister a b φ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (P D : E →L[ℂ] E) :
    (E ⊗[ℂ] S.space) →L[ℂ] (E ⊗[ℂ] S.space) :=
  TensorProduct.mapL D (ℂ ∙ S.e).starProjection +
    TensorProduct.mapL P S.L₁ + TensorProduct.mapL (1 - P) S.L₀

end CftAnyons.ReturnRegister
