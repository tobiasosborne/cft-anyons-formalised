/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Topology.LocallyFinite

/-! # Interiors of locally finite unions -/

@[expose] public section

open Set Filter Function

namespace LocallyFinite

/-- The interior of a locally finite union of pairwise disjoint closed sets is the union of
their interiors. -/
theorem interior_iUnion_of_disjoint {ι X : Type*} [TopologicalSpace X] {f : ι → Set X}
    (hf : LocallyFinite f) (hc : ∀ i, IsClosed (f i)) (hd : Pairwise (Disjoint on f)) :
    interior (⋃ i, f i) = ⋃ i, interior (f i) := by
  apply subset_antisymm _ (iUnion_subset fun i ↦ interior_mono (subset_iUnion f i))
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (interior_subset hx)
  refine mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp hx)
    (hf.iInter_compl_mem_nhds hc x))
  rintro y ⟨hy, havoid⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  by_cases hji : j = i
  · exact hji ▸ hj
  · have hxj : x ∉ f j := fun hxj ↦ (disjoint_left.mp (hd hji) hxj hi)
    exact (mem_iInter₂.mp havoid j hxj hj).elim

end LocallyFinite
