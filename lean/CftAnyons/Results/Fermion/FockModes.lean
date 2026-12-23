/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermionModes
public import CftAnyons.Defs.FockModes
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The modes of a Fock representation on the vectors of finite energy

In a Fock representation the modes along a Hilbert basis map the subspace of the vectors that all
modes of high energy map to zero into itself. There they are the modes of one real fermion with
half-integer energies. The subspace is dense. It is the linear span of the vectors that finitely
many creation operators make from the vacuum.
-/

@[expose] public section

open Submodule

namespace CftAnyons.IsFockRep

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- The modes of a Fock representation along an orthonormal sequence restrict to the subspace of the
vectors that the modes of high energy map to zero, and there they are the modes of one real fermion
with half-integer energies. The modes of opposite energy are adjoint to each other. The vacuum lies
in the subspace and the modes of positive energy map it to zero. `module: fock-modes.modes` -/
theorem exists_isFermionModes (hc : IsFockRep c Ω) {e : ℕ → h} (he : Orthonormal ℂ e) :
    ∃ ψ : ℤ → Module.End ℂ (finiteModeSpace (fieldMode c e)), IsFermionModes 1 ψ ∧
      (∀ k v, (ψ k v : F) = fieldMode c e k v) ∧
      (∀ k v w, inner ℂ (ψ k v) w = inner ℂ v (ψ (-k - 1) w)) ∧
      Ω ∈ finiteModeSpace (fieldMode c e) ∧ ∀ k : ℤ, 0 ≤ k → fieldMode c e k Ω = 0 := by
  sorry

/-- For the modes along a Hilbert basis the subspace is the linear span of the vectors
`a*(e n₁) ⋯ a*(e nₘ) Ω`. `module: fock-modes.span` -/
theorem finiteModeSpace_eq_span (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) :
    finiteModeSpace (fieldMode c e) =
      span ℂ (Set.range fun l : List ℕ ↦ (l.map fun n ↦ fieldCreation c (e n)).prod Ω) := by
  sorry

/-- For the modes along a Hilbert basis the subspace is dense. `module: fock-modes.dense` -/
theorem dense_finiteModeSpace (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) :
    Dense (finiteModeSpace (fieldMode c e) : Set F) := by
  sorry

end CftAnyons.IsFockRep
