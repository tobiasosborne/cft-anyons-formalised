/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LatticeMode
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Fine chains with a ground vector -/

@[expose] public section

open scoped ComplexOrder

namespace CftAnyons

/-- A nearest-neighbour self-adjoint density on a ring of `2 * N` sites with real coupling
`a`, ground energy `groundEnergy` and unit ground vector `Ω`. The shifted Hamiltonian is positive
and annihilates `Ω`. `db: fine-chain` -/
structure FineChain (N : ℕ) [NeZero N] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The operator at each fine site. -/
  U : ZMod (2 * N) → (H →L[ℂ] H)
  /-- Each site operator is self-adjoint. -/
  selfAdjoint_U : ∀ r, IsSelfAdjoint (U r)
  /-- Operators at sites separated by more than one commute. -/
  commRange : CommRange 1 U U
  /-- The real coupling. -/
  a : ℝ
  /-- The ground energy. -/
  groundEnergy : ℝ
  /-- The ground vector. -/
  Ω : H
  /-- The ground vector has unit norm. -/
  norm_Ω : ‖Ω‖ = 1
  /-- The shifted Hamiltonian is positive. -/
  excitation_nonneg : 0 ≤ (a : ℂ) • (∑ r, U r) - (groundEnergy : ℂ) • 1
  /-- The shifted Hamiltonian annihilates the ground vector. -/
  excitation_apply_Ω : ((a : ℂ) • (∑ r, U r) - (groundEnergy : ℂ) • 1) Ω = 0

example : ∃ c : FineChain 1 ℂ, c.U 0 ≠ 0 := by
  let c : FineChain 1 ℂ :=
    { U := fun _ ↦ 1
      selfAdjoint_U := fun _ ↦ IsSelfAdjoint.one _
      commRange := by intro r s _; simp [Ring.lie_def]
      a := 1
      groundEnergy := 2
      Ω := 1
      norm_Ω := norm_one
      excitation_nonneg := by simp [Finset.sum_const, two_smul]
      excitation_apply_Ω := by simp [Finset.sum_const, two_smul] }
  exact ⟨c, one_ne_zero⟩

end CftAnyons
