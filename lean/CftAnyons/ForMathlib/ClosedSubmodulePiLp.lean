/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Closed real subspaces of a finite Hilbert direct sum, component by component
-/

@[expose] public section

namespace ClosedSubmodule

/-- The vectors of the Hilbert direct sum of copies of `h` indexed by `ι` whose components all lie
in the closed real subspace `K`. -/
def piLp (ι : Type*) [Fintype ι] {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (K : ClosedSubmodule ℝ h) : ClosedSubmodule ℝ (PiLp 2 fun _ : ι ↦ h) where
  carrier := {x | ∀ i, x i ∈ K}
  add_mem' hx hy i := K.add_mem (hx i) (hy i)
  zero_mem' _ := K.zero_mem
  smul_mem' r _ hx i := K.smul_mem r (hx i)
  isClosed' := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ K.isClosed.preimage (PiLp.continuous_apply 2 _ i)

/-- A vector lies in `K.piLp ι` if and only if its components lie in `K`. -/
@[simp]
theorem mem_piLp {ι : Type*} [Fintype ι] {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    {K : ClosedSubmodule ℝ h} {x : PiLp 2 fun _ : ι ↦ h} : x ∈ K.piLp ι ↔ ∀ i, x i ∈ K :=
  Iff.rfl

end ClosedSubmodule
