/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Open sets between a compact set and an open set

Two ways to insert a set between a compact set and an open neighbourhood of it: a larger closed
thickening, and a finite union of members of a topological basis.
-/

@[expose] public section

open Set

/-- In a compact space, an open set that contains a closed thickening of a set contains a closed
thickening with a larger radius. -/
theorem Metric.exists_gt_cthickening_subset {α : Type*} [PseudoEMetricSpace α] [CompactSpace α]
    {δ : ℝ} {E U : Set α} (hU : IsOpen U) (h : cthickening δ E ⊆ U) :
    ∃ ε, δ < ε ∧ cthickening ε E ⊆ U := by
  have : Nonempty (Ioi δ) := ⟨⟨δ + 1, by simp⟩⟩
  obtain ⟨⟨ε, hε⟩, hεU⟩ := exists_subset_nhds_of_isCompact' (V := fun ε : Ioi δ ↦ cthickening ε E)
    (fun a b ↦ ⟨min a b, cthickening_mono (min_le_left _ _) E,
      cthickening_mono (min_le_right _ _) E⟩)
    (fun _ ↦ isClosed_cthickening.isCompact) (fun _ ↦ isClosed_cthickening)
    (hU.mem_nhdsSet.2 <| by
      rw [cthickening_eq_iInter_cthickening] at h
      simpa only [iInter_subtype, mem_Ioi] using h)
  exact ⟨ε, hε, hεU⟩

/-- Between a compact set and an open set that contains it there is a finite union of members of a
given topological basis. -/
theorem TopologicalSpace.IsTopologicalBasis.exists_finite_sUnion_between {α : Type*}
    [TopologicalSpace α] {B : Set (Set α)} (hB : IsTopologicalBasis B) {K U : Set α}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : Set (Set α), f.Finite ∧ f ⊆ B ∧ K ⊆ ⋃₀ f ∧ ⋃₀ f ⊆ U := by
  obtain ⟨S, hSB, rfl⟩ := hB.open_eq_sUnion hU
  obtain ⟨f, hfS, hf, hKf⟩ := hK.elim_finite_subcover_image (c := id)
    (fun s hs ↦ hB.isOpen (hSB hs)) (by simpa [sUnion_eq_biUnion] using hKU)
  exact ⟨f, hf, hfS.trans hSB, by simpa [sUnion_eq_biUnion] using hKf, sUnion_mono hfS⟩
