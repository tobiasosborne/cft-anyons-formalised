/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Topology.Algebra.Module.Basic

/-! # A set has dense span in its closed span -/

@[expose] public section

/-- The members of a set, as elements of the closed span of the set, have dense span there. -/
theorem Submodule.dense_span_preimage_topologicalClosure {R M : Type*} [Semiring R]
    [TopologicalSpace R] [AddCommMonoid M] [Module R M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul R M] (s : Set M) :
    Dense (span R (Subtype.val ⁻¹' s : Set (span R s).topologicalClosure) :
      Set (span R s).topologicalClosure) := by
  have h : (Subtype.val '' (span R (Subtype.val ⁻¹' s : Set (span R s).topologicalClosure) :
      Set (span R s).topologicalClosure) : Set M) = span R s := by
    change (map (span R s).topologicalClosure.subtype _ : Set M) = _
    rw [map_span]
    change (span R (Subtype.val '' (Subtype.val ⁻¹' s : Set (span R s).topologicalClosure)) :
      Set M) = _
    rw [Set.image_preimage_eq_of_subset fun x hx ↦
      ⟨⟨x, (span R s).le_topologicalClosure (subset_span hx)⟩, rfl⟩]
  exact Subtype.dense_iff.2 fun x hx ↦ h ▸ hx
