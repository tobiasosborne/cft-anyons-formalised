/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Even algebras of the real free fermion

The even algebra of a set `V` of one-particle vectors is the von Neumann algebra that the products
`c f * c g` of two field operators with `f, g ∈ V` generate on the even part of a Fock
representation.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The even algebra of `V`: the bicommutant of the operators `j† (c f) (c g) j` with `f, g ∈ V`. It
is meant for an even part `j` of a Fock representation and a real subspace `V`; then `c f * c g`
maps the range of `j` into itself, and `j† (c f) (c g) j` is its restriction.
`StarSubalgebra.centralizer` is the commutant of the set together with its adjoints, so this is a
von Neumann algebra for every `c`. For self-adjoint `c f` the set contains its adjoints, and this is
its bicommutant. `db: even-algebra` -/
noncomputable def evenAlgebra (c : h →ₗ[ℝ] (F →L[ℂ] F)) (j : H →ₗᵢ[ℂ] F) (V : Set h) :
    VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ
    {T : H →L[ℂ] H | ∃ f ∈ V, ∃ g ∈ V,
      T = adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap} :
        Set (H →L[ℂ] H))
  centralizer_centralizer' := by
    let B := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ
      {T : H →L[ℂ] H | ∃ f ∈ V, ∃ g ∈ V,
        T = adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap} :
          Set (H →L[ℂ] H))
    change (B : Set (H →L[ℂ] H)).centralizer.centralizer = ↑B
    simp only [B, StarSubalgebra.coe_centralizer_centralizer,
      Set.centralizer_centralizer_centralizer]

end CftAnyons
