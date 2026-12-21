/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ProperArc

/-! # Bounded arcs of the real chart -/

@[expose] public section

open Set Filter OnePoint Topology

namespace CftAnyons
namespace ProperArc

/-- An arc is bounded in the real chart when `∞` is not in its closure. `db: bounded-arc` -/
def IsBounded (I : ProperArc) : Prop :=
  (∞ : OnePoint ℝ) ∉ closure (I : Set (OnePoint ℝ))

/-- The image of a finite open interval is a bounded arc. `db: bounded-arc` -/
theorem isBounded_ofIoo (a b : ℝ) (hab : a < b) :
    (ProperArc.ofIoo a b hab).IsBounded := by
  rw [ProperArc.IsBounded, ProperArc.coe_ofIoo]
  have hclosed : IsClosed (OnePoint.some '' Icc a b) :=
    (isCompact_Icc.image OnePoint.continuous_coe).isClosed
  have hsub := hclosed.closure_subset_iff.mpr (Set.image_mono Ioo_subset_Icc_self)
  exact fun h ↦ by simpa using hsub h

/-- A bounded arc is the image of a finite open interval. `db: bounded-arc` -/
theorem IsBounded.eq_ofIoo {I : ProperArc} (hI : I.IsBounded) :
    ∃ (a b : ℝ) (hab : a < b), I = ProperArc.ofIoo a b hab := by
  apply I.eq_ofIoo_of_infty_mem_interior_compl
  rw [interior_compl]
  exact hI

/-- Two bounded arcs lie in a common bounded arc. `db: bounded-arc` -/
theorem exists_bounded_superarc {I J : ProperArc} (hI : I.IsBounded) (hJ : J.IsBounded) :
    ∃ L : ProperArc, L.IsBounded ∧ I ≤ L ∧ J ≤ L := by
  obtain ⟨a, b, hab, rfl⟩ := hI.eq_ofIoo
  obtain ⟨c, d, hcd, rfl⟩ := hJ.eq_ofIoo
  have h : min a c < max b d := (min_le_left a c).trans_lt (hab.trans_le (le_max_left b d))
  refine ⟨ProperArc.ofIoo (min a c) (max b d) h, isBounded_ofIoo _ _ h, ?_, ?_⟩
  · change (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) ⊆
      (ProperArc.ofIoo (min a c) (max b d) h : Set (OnePoint ℝ))
    simp only [ProperArc.coe_ofIoo]
    exact Set.image_mono (Ioo_subset_Ioo (min_le_left a c) (le_max_left b d))
  · change (ProperArc.ofIoo c d hcd : Set (OnePoint ℝ)) ⊆
      (ProperArc.ofIoo (min a c) (max b d) h : Set (OnePoint ℝ))
    simp only [ProperArc.coe_ofIoo]
    exact Set.image_mono (Ioo_subset_Ioo (min_le_right a c) (le_max_right b d))

/-- The positive half-line reaches infinity in its closure. `db: bounded-arc` -/
theorem not_isBounded_positiveHalfLine : ¬positiveHalfLine.IsBounded := by
  rw [IsBounded, coe_positiveHalfLine, not_not]
  exact mem_closure_of_tendsto
    (OnePoint.tendsto_coe_infty.mono_left (atTop_le_cocompact.trans cocompact_le_coclosedCompact))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ mem_image_of_mem _ h)

end ProperArc
end CftAnyons
