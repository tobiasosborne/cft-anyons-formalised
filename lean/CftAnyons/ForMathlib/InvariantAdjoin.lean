/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Subspaces invariant under a set of operators are invariant under the generated algebra -/

public section

/-- A subspace that is invariant under a set of operators is invariant under the unital algebra that
the set generates. -/
theorem Submodule.apply_mem_of_mem_adjoin {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    {K : Submodule 𝕜 E} {S : Set (E →L[𝕜] E)} (hS : ∀ T ∈ S, ∀ x ∈ K, T x ∈ K) {T : E →L[𝕜] E}
    (hT : T ∈ Algebra.adjoin 𝕜 S) : ∀ x ∈ K, T x ∈ K := by
  induction hT using Algebra.adjoin_induction with
  | mem T hT => exact hS T hT
  | algebraMap z =>
    exact fun x hx ↦ by simpa [Algebra.algebraMap_eq_smul_one] using K.smul_mem z hx
  | add S T _ _ hS hT => exact fun x hx ↦ K.add_mem (hS x hx) (hT x hx)
  | mul S T _ _ hS hT => exact fun x hx ↦ hS _ (hT x hx)
