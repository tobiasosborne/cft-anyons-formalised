/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The projection onto the closure of a reducing subspace

If an operator and its adjoint map a subspace into itself, the operator commutes with the orthogonal
projection onto the closure of the subspace.
-/

@[expose] public section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- An operator that maps a subspace into itself, and whose adjoint does so too, commutes with the
orthogonal projection onto the closure of the subspace. -/
theorem Submodule.starProjection_topologicalClosure_apply_comm {U : Submodule 𝕜 E} {T : E →L[𝕜] E}
    (h : ∀ v ∈ U, T v ∈ U) (h' : ∀ v ∈ U, T.adjoint v ∈ U) (v : E) :
    U.topologicalClosure.starProjection (T v) = T (U.topologicalClosure.starProjection v) := by
  have hcl {S : E →L[𝕜] E} (hS : ∀ v ∈ U, S v ∈ U) {v : E} (hv : v ∈ U.topologicalClosure) :
      S v ∈ U.topologicalClosure := map_mem_closure S.continuous hv hS
  refine eq_starProjection_of_mem_orthogonal (hcl h (starProjection_apply_mem _ v))
    ((mem_orthogonal _ _).mpr fun u hu ↦ ?_)
  rw [← map_sub, ← T.adjoint_inner_left]
  exact inner_right_of_mem_orthogonal (hcl h' hu) (sub_starProjection_mem_orthogonal v)
