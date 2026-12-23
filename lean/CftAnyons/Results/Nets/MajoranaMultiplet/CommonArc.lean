/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleNet

/-!
# A common arc compactly inside a proper arc

## Main results

* `CftAnyons.ProperArc.exists_compactlyInside_of_isCompact`: a compact subset of a proper arc `I`
  lies in a proper arc compactly inside `I`.
* `CftAnyons.ProperArc.exists_compactlyInside_forall_le`: finitely many proper arcs compactly inside
  `I` lie in one proper arc compactly inside `I`. The family may be empty.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- A compact subset of a proper arc `I` lies in a proper arc compactly inside `I`. -/
theorem ProperArc.exists_compactlyInside_of_isCompact (I : ProperArc) {C : Set (OnePoint ℝ)}
    (hC : IsCompact C) (hCI : C ⊆ (I : Set (OnePoint ℝ))) :
    ∃ K : ProperArc, K.CompactlyInside I ∧ C ⊆ (K : Set (OnePoint ℝ)) := by
  obtain ⟨q, hq⟩ := I.property.2.2
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective q
  rw [interior_compl] at hq
  obtain ⟨a, b, hca, hab, hbc, hI⟩ := I.turnArc_of_cut hq
  -- The arcs `K δ` have the ends `a + δ` and `b - δ`. They form a directed open cover of `I`.
  let D := {δ : ℝ // 0 < δ ∧ δ ≤ (b - a) / 3}
  let K (δ : D) : ProperArc := .ofTurnIoo (a + δ) (b - δ) (by linarith [δ.2.2])
    (by linarith [δ.2.1])
  have : Nonempty D := ⟨⟨(b - a) / 3, by linarith, le_rfl⟩⟩
  have hdir : Directed (· ⊆ ·) fun δ ↦ (K δ : Set (OnePoint ℝ)) := fun δ η ↦
    ⟨⟨min δ.1 η.1, lt_min δ.2.1 η.2.1, (min_le_left _ _).trans δ.2.2⟩,
      image_mono (Ioo_subset_Ioo (add_le_add_right (min_le_left _ _) a)
        (sub_le_sub_left (min_le_left _ _) b)),
      image_mono (Ioo_subset_Ioo (add_le_add_right (min_le_right _ _) a)
        (sub_le_sub_left (min_le_right _ _) b))⟩
  obtain ⟨δ, hδ⟩ := hC.elim_directed_cover _ (fun δ ↦ (K δ).isOpen) (fun p hp ↦ by
    have hpI := hCI hp
    rw [hI] at hpI
    obtain ⟨s, hs, rfl⟩ := hpI
    have h₁ := sub_pos.mpr hs.1
    have h₂ := sub_pos.mpr hs.2
    let δ := min ((b - a) / 3) (min ((s - a) / 2) ((b - s) / 2))
    have hδ₁ : δ ≤ (s - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₂ : δ ≤ (b - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact mem_iUnion.mpr ⟨⟨δ, lt_min (by linarith) (lt_min (by linarith) (by linarith)),
      min_le_left _ _⟩, s, ⟨by linarith, by linarith⟩, rfl⟩) hdir
  refine ⟨K δ, ?_, hδ⟩
  rw [ProperArc.CompactlyInside, ProperArc.closure_ofTurnIoo, hI]
  exact image_mono (Icc_subset_Ioo (by linarith [δ.2.1]) (by linarith [δ.2.1]))

/-- Finitely many proper arcs compactly inside a proper arc `I` lie in one proper arc compactly
inside `I`. The family may be empty. -/
theorem ProperArc.exists_compactlyInside_forall_le {ι : Type*} [Finite ι] {I : ProperArc}
    {J : ι → ProperArc} (hJ : ∀ i, (J i).CompactlyInside I) :
    ∃ K : ProperArc, K.CompactlyInside I ∧ ∀ i, J i ≤ K := by
  obtain ⟨K, hKI, hK⟩ := I.exists_compactlyInside_of_isCompact
    (isCompact_iUnion fun i ↦ (isClosed_closure (s := (J i : Set (OnePoint ℝ)))).isCompact)
    (iUnion_subset hJ)
  exact ⟨K, hKI, fun i ↦ subset_closure.trans ((subset_iUnion _ i).trans hK)⟩

end CftAnyons
