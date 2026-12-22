/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetCayley
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-! # Proper arcs in the real projective model of the circle -/

@[expose] public section

open Set Filter OnePoint Topology

namespace CftAnyons

/-- An open, connected, nonempty subset of the circle with nonempty complementary interior.
The circle is represented by the one-point compactification of the real line.
`db: proper-circle-arc` -/
def ProperArc :=
  {s : Set (OnePoint ℝ) // IsOpen s ∧ IsConnected s ∧ (interior sᶜ).Nonempty}

namespace ProperArc

/-- The order on arcs is inclusion. `db: proper-circle-arc` -/
instance : SetLike ProperArc (OnePoint ℝ) := ⟨Subtype.val, Subtype.val_injective⟩

/-- The partial order induced by the underlying subsets of the circle. `db: proper-circle-arc` -/
instance : PartialOrder ProperArc := .ofSetLike ProperArc

/-- The set coercion is injective. `db: proper-circle-arc` -/
@[ext] theorem ext {I J : ProperArc} (h : (I : Set (OnePoint ℝ)) = J) : I = J :=
  SetLike.coe_injective h

/-- The set coercion is monotone. `db: proper-circle-arc` -/
theorem coe_mono : Monotone ((↑) : ProperArc → Set (OnePoint ℝ)) := fun _ _ h ↦ h

/-- The region is open in the circle. `db: proper-circle-arc` -/
theorem isOpen (I : ProperArc) : IsOpen (I : Set (OnePoint ℝ)) := I.property.1

/-- The region is connected and nonempty. `db: proper-circle-arc` -/
theorem isConnected (I : ProperArc) : IsConnected (I : Set (OnePoint ℝ)) := I.property.2.1

/-- A homeomorphism sends an arc to its direct image. `db: proper-arc-image` -/
def map (e : OnePoint ℝ ≃ₜ OnePoint ℝ) (I : ProperArc) : ProperArc :=
  ⟨e '' (I : Set (OnePoint ℝ)), e.isOpenMap _ I.isOpen,
    I.isConnected.image _ e.continuous.continuousOn, by
      rw [← e.image_compl, ← e.image_interior]
      exact I.property.2.2.image _⟩

/-- The underlying set of a mapped arc. `db: proper-arc-image` -/
@[simp] theorem coe_map (e : OnePoint ℝ ≃ₜ OnePoint ℝ) (I : ProperArc) :
    (I.map e : Set (OnePoint ℝ)) = e '' (I : Set (OnePoint ℝ)) := rfl

private theorem coe_Iio_subset_interior_compl {a : ℝ} {s : Set ℝ} (hs : s ⊆ Ici a) :
    ((↑) : ℝ → OnePoint ℝ) '' Iio a ⊆ interior (((↑) : ℝ → OnePoint ℝ) '' s)ᶜ := by
  apply interior_maximal _ (OnePoint.isOpenMap_coe _ isOpen_Iio)
  exact ((Set.disjoint_image_iff OnePoint.coe_injective).mpr
    (Set.disjoint_left.mpr fun _ hl hr ↦ (not_lt_of_ge (hs hr)) hl)).subset_compl_right

/-- A bounded open real interval, viewed as an arc of the compactified line.
`db: net-affine-interval` -/
@[no_expose] def ofIoo (a b : ℝ) (h : a < b) : ProperArc :=
  ⟨((↑) : ℝ → OnePoint ℝ) '' Ioo a b, OnePoint.isOpenMap_coe _ isOpen_Ioo,
    (isConnected_Ioo h).image _ OnePoint.continuous_coe.continuousOn,
    ((nonempty_Iio (a := a)).image _).mono
      (coe_Iio_subset_interior_compl fun _ hx ↦ hx.1.le)⟩

/-- The underlying set of a bounded real interval arc. `db: net-affine-interval` -/
@[simp] theorem coe_ofIoo (a b : ℝ) (h : a < b) :
    (ofIoo a b h : Set (OnePoint ℝ)) = ((↑) : ℝ → OnePoint ℝ) '' Ioo a b := by
  unfold ofIoo
  rfl

/-- The positive half-line, identified with the upper semicircle by the Cayley map.
`db: net-positive-half-line` -/
@[no_expose] def positiveHalfLine : ProperArc :=
  ⟨((↑) : ℝ → OnePoint ℝ) '' Ioi 0, OnePoint.isOpenMap_coe _ isOpen_Ioi,
    isConnected_Ioi.image _ OnePoint.continuous_coe.continuousOn,
    ((nonempty_Iio (a := (0 : ℝ))).image _).mono
      (coe_Iio_subset_interior_compl Ioi_subset_Ici_self)⟩

/-- The underlying set of the positive half-line arc. `db: net-positive-half-line` -/
@[simp] theorem coe_positiveHalfLine :
    (positiveHalfLine : Set (OnePoint ℝ)) = ((↑) : ℝ → OnePoint ℝ) '' Ioi 0 := by
  unfold positiveHalfLine
  rfl

/-- Proper arcs exist, for example the positive half-line. `db: proper-circle-arc` -/
instance : Nonempty ProperArc := ⟨positiveHalfLine⟩

private theorem eq_boundedInterval_of_infty (I : ProperArc)
    (hinfty : ∞ ∈ interior ((I : Set (OnePoint ℝ))ᶜ)) :
    ∃ a b : ℝ, a < b ∧ (I : Set (OnePoint ℝ)) = ((↑) : ℝ → OnePoint ℝ) '' Ioo a b := by
  let s := ((↑) : ℝ → OnePoint ℝ) ⁻¹' (I : Set (OnePoint ℝ))
  have hs : IsOpen s := I.isOpen.preimage OnePoint.continuous_coe
  have hn : ∞ ∉ (I : Set (OnePoint ℝ)) := interior_subset hinfty
  have hsimage : ((↑) : ℝ → OnePoint ℝ) '' s = (I : Set (OnePoint ℝ)) := by
    rw [image_preimage_eq_inter_range, ← OnePoint.compl_infty, inter_eq_left]
    exact subset_compl_singleton_iff.mpr hn
  have hc : IsConnected s :=
    ⟨image_nonempty.mp (hsimage.symm ▸ I.isConnected.nonempty),
      OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
        (hsimage ▸ I.isConnected.isPreconnected)⟩
  have hk : IsCompact (((↑) : ℝ → OnePoint ℝ) ⁻¹' closure (I : Set (OnePoint ℝ))) := by
    apply OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr
    have hsub : closure (I : Set (OnePoint ℝ)) ⊆ ({∞} : Set (OnePoint ℝ))ᶜ :=
      subset_compl_singleton_iff.mpr (by simpa only [interior_compl, mem_compl_iff] using hinfty)
    rw [image_preimage_eq_inter_range, ← OnePoint.compl_infty, inter_eq_left.mpr hsub]
    exact isClosed_closure.isCompact
  have hb : BddBelow s := hk.bddBelow.mono (preimage_mono subset_closure)
  have ha : BddAbove s := hk.bddAbove.mono (preimage_mono subset_closure)
  have hsub : s ⊆ Ioo (sInf s) (sSup s) := by
    simpa only [interior_Icc] using interior_maximal (subset_Icc_csInf_csSup hb ha) hs
  have he : s = Ioo (sInf s) (sSup s) :=
    hsub.antisymm (hc.Ioo_csInf_csSup_subset hb ha)
  exact ⟨sInf s, sSup s, nonempty_Ioo.mp (he ▸ hc.nonempty), hsimage.symm.trans (congrArg _ he)⟩

/-- An arc with infinity in its complementary interior is a bounded real interval.
`db: net-affine-interval` -/
theorem eq_ofIoo_of_infty_mem_interior_compl (I : ProperArc)
    (hinfty : ∞ ∈ interior ((I : Set (OnePoint ℝ))ᶜ)) :
    ∃ (a b : ℝ) (h : a < b), I = ofIoo a b h := by
  obtain ⟨a, b, hab, h⟩ := eq_boundedInterval_of_infty I hinfty
  exact ⟨a, b, hab, ProperArc.ext (h.trans (coe_ofIoo a b hab).symm)⟩

/-- The closure of a bounded real interval in the circle is the closed interval.
`db: net-affine-interval` -/
theorem closure_image_coe_Ioo {a b : ℝ} (hab : a < b) :
    closure (((↑) : ℝ → OnePoint ℝ) '' Ioo a b) = ((↑) : ℝ → OnePoint ℝ) '' Icc a b := by
  rw [← closure_Ioo hab.ne]
  apply subset_antisymm _
    (image_closure_subset_closure_image OnePoint.continuous_coe)
  rw [closure_Ioo hab.ne]
  exact ((isCompact_Icc.image OnePoint.continuous_coe).isClosed.closure_subset_iff).mpr
    (image_mono Ioo_subset_Icc_self)

private theorem affineInterval_regular {a b : ℝ} (hab : a < b) :
    interior (closure (((↑) : ℝ → OnePoint ℝ) '' Ioo a b)) = ((↑) : ℝ → OnePoint ℝ) '' Ioo a b := by
  rw [closure_image_coe_Ioo hab, ← interior_Icc]
  apply subset_antisymm _ (OnePoint.isOpenMap_coe.image_interior_subset _)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := interior_subset hx
  refine ⟨y, ?_, rfl⟩
  have hh : y ∈ ((↑) : ℝ → OnePoint ℝ) ⁻¹' interior (((↑) : ℝ → OnePoint ℝ) '' Icc a b) := hx
  rwa [OnePoint.isOpenMap_coe.preimage_interior_eq_interior_preimage OnePoint.continuous_coe,
    preimage_image_eq _ OnePoint.coe_injective] at hh

private theorem affineInterval_compl_connected {a b : ℝ} (hab : a < b) :
    IsPreconnected (closure (((↑) : ℝ → OnePoint ℝ) '' Ioo a b))ᶜ := by
  let f : ℝ → OnePoint ℝ := (↑)
  have ht := OnePoint.tendsto_coe_infty (X := ℝ)
  have hL : (∞ : OnePoint ℝ) ∈ closure (f '' Iio a) :=
    mem_closure_of_tendsto
      (ht.mono_left (atBot_le_cocompact.trans cocompact_le_coclosedCompact))
      ((eventually_lt_atBot a).mono fun _ h ↦ mem_image_of_mem f h)
  have hR : (∞ : OnePoint ℝ) ∈ closure (f '' Ioi b) :=
    mem_closure_of_tendsto
      (ht.mono_left (atTop_le_cocompact.trans cocompact_le_coclosedCompact))
      ((eventually_gt_atTop b).mono fun _ h ↦ mem_image_of_mem f h)
  have h (s : Set ℝ) (hs : IsPreconnected s) (hinfty : (∞ : OnePoint ℝ) ∈ closure (f '' s)) :
      IsPreconnected (insert ∞ (f '' s)) :=
    (hs.image f OnePoint.continuous_coe.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset hinfty subset_closure)
  have he : (closure (f '' Ioo a b))ᶜ = insert ∞ (f '' Iio a) ∪ insert ∞ (f '' Ioi b) := by
    rw [closure_image_coe_Ioo hab]
    ext p
    induction p using OnePoint.rec with
    | infty => simp [f]
    | coe x => simp [f, not_le]; grind
  rw [he]
  exact (h _ isPreconnected_Iio hL).union ∞ (mem_insert _ _) (mem_insert _ _)
    (h _ isPreconnected_Ioi hR)

private theorem complement_properties (I : ProperArc) :
    IsPreconnected (interior ((I : Set (OnePoint ℝ))ᶜ)) ∧
      interior (closure (I : Set (OnePoint ℝ))) = I := by
  obtain ⟨p, hp⟩ := I.property.2.2
  let e := (netCayley.trans (Homeomorph.mulLeft (-((netCayley p)⁻¹)))).trans netCayley.symm
  have ep : e p = ∞ := by
    apply netCayley.injective
    simp [e]
  have hI : ∞ ∈ interior ((I.map e : Set (OnePoint ℝ))ᶜ) := by
    rw [coe_map, ← e.image_compl, ← e.image_interior, ← ep]
    exact mem_image_of_mem e hp
  obtain ⟨a, b, hab, h⟩ := eq_boundedInterval_of_infty (I.map e) hI
  constructor
  · have hc := affineInterval_compl_connected hab
    rw [← h, coe_map, ← e.image_closure, ← e.image_compl, ← interior_compl] at hc
    exact e.isPreconnected_image.mp hc
  · apply e.injective.image_injective
    rw [e.image_interior, e.image_closure, ← coe_map, h]
    exact affineInterval_regular hab

/-- The complementary arc is the interior of the set complement. `db: complementary-circle-arc` -/
@[no_expose] def compl (I : ProperArc) : ProperArc :=
  ⟨interior ((I : Set (OnePoint ℝ))ᶜ), isOpen_interior,
    ⟨I.property.2.2, (complement_properties I).1⟩, by
      rw [interior_compl (s := (I : Set (OnePoint ℝ))), _root_.compl_compl,
        (complement_properties I).2]
      exact I.isConnected.nonempty⟩

/-- The underlying set of the complementary arc. `db: complementary-circle-arc` -/
@[simp] theorem coe_compl (I : ProperArc) :
    (I.compl : Set (OnePoint ℝ)) = interior ((I : Set (OnePoint ℝ))ᶜ) := by
  unfold compl
  rfl

/-- The complementary arc operation is involutive. `db: complementary-circle-arc` -/
@[simp] theorem compl_compl (I : ProperArc) : I.compl.compl = I := by
  apply ProperArc.ext
  rw [coe_compl, coe_compl, interior_compl (s := (I : Set (OnePoint ℝ))), _root_.compl_compl,
    (complement_properties I).2]

/-- An arc and its complementary arc have disjoint underlying sets.
`db: complementary-circle-arc` -/
theorem disjoint_compl (I : ProperArc) :
    Disjoint (I : Set (OnePoint ℝ)) (I.compl : Set (OnePoint ℝ)) :=
  disjoint_compl_right.mono_right (show (I.compl : Set (OnePoint ℝ)) ⊆ _ from interior_subset)

end ProperArc

end CftAnyons
