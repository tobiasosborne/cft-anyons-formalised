/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleNet

/-! # Real turn coordinates for proper arcs -/

@[expose] public section

open Set OnePoint Topology

namespace CftAnyons

/-- Convert an angle in radians to the turn coordinate. `module: arc-lifts.radians` -/
theorem netCayley_symm_exp (x : ℝ) :
    netCayley.symm (Circle.exp x) = circleTurnPoint (x / (2 * Real.pi)) := by
  rw [circleTurnPoint, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]

private theorem turn_continuous : Continuous circleTurnPoint :=
  netCayley.symm.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))

private theorem turn_openMap : IsOpenMap circleTurnPoint :=
  netCayley.symm.isOpenMap.comp (Circle.isCoveringMap_exp.isOpenMap.comp
    (Homeomorph.mulLeft₀ _ (by positivity : 2 * Real.pi ≠ 0)).isOpenMap)

private theorem turn_periodic : Function.Periodic circleTurnPoint 1 := by
  intro t
  simp only [circleTurnPoint, mul_add, mul_one, Circle.exp_add_two_pi]

private theorem turn_surjective : Function.Surjective circleTurnPoint := by
  intro p
  obtain ⟨x, hx⟩ := Circle.exp_surjective (netCayley p)
  exact ⟨x / (2 * Real.pi), by rw [← netCayley_symm_exp, hx, netCayley.symm_apply_apply]⟩

private theorem turn_cut_injOn (c : ℝ) : InjOn circleTurnPoint (Ioo c (c + 1)) := by
  intro x hx y hy he
  have hT : 0 < 2 * Real.pi := by positivity
  have h := Circle.exp_injOn_Ioc (a := 2 * Real.pi * c) (b := 2 * Real.pi * (c + 1))
    (by ring_nf; rfl)
    ⟨mul_lt_mul_of_pos_left hx.1 hT, mul_le_mul_of_nonneg_left hx.2.le hT.le⟩
    ⟨mul_lt_mul_of_pos_left hy.1 hT, mul_le_mul_of_nonneg_left hy.2.le hT.le⟩
    (netCayley.symm.injective he)
  exact mul_left_cancel₀ hT.ne' h

private theorem exists_turn_endpoints_of_cut (I : ProperArc) {c : ℝ}
    (hc : circleTurnPoint c ∉ closure (I : Set (OnePoint ℝ))) :
    ∃ a b : ℝ, c < a ∧ a < b ∧ b < c + 1 ∧
      (I : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo a b := by
  let U := Ioo c (c + 1)
  let f : U → OnePoint ℝ := circleTurnPoint ∘ Subtype.val
  have he : IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (turn_continuous.comp continuous_subtype_val)
    (fun x y h ↦ Subtype.ext (turn_cut_injOn c x.property y.property h))
    (turn_openMap.comp isOpen_Ioo.isOpenMap_subtype_val)
  have hcover : (I : Set (OnePoint ℝ)) ⊆ range f := by
    intro p hp
    obtain ⟨t, ht, htp⟩ : p ∈ circleTurnPoint '' Ioc c (c + 1) := by
      rw [turn_periodic.image_Ioc zero_lt_one, turn_surjective.range_eq]
      trivial
    refine ⟨⟨t, ht.1, lt_of_le_of_ne ht.2 ?_⟩, htp⟩
    rintro rfl
    rw [turn_periodic c] at htp
    exact hc (subset_closure (htp.symm ▸ hp))
  have himage : f '' (f ⁻¹' (I : Set (OnePoint ℝ))) = (I : Set (OnePoint ℝ)) := by
    rw [image_preimage_eq_inter_range, inter_eq_left.mpr hcover]
  let V := Subtype.val '' (f ⁻¹' (I : Set (OnePoint ℝ)))
  have hVopen : IsOpen V :=
    isOpen_Ioo.isOpenMap_subtype_val _ (I.isOpen.preimage he.continuous)
  have hVconn : IsConnected V := by
    apply IsConnected.image _ _ continuous_subtype_val.continuousOn
    exact ⟨image_nonempty.mp (himage.symm ▸ I.isConnected.nonempty),
      he.isEmbedding.isInducing.isPreconnected_image.mp (by
        rw [himage]
        exact I.isConnected.isPreconnected)⟩
  have hVU : V ⊆ U := by rintro _ ⟨x, -, rfl⟩; exact x.property
  have hlo : BddBelow V := ⟨c, fun _ hx ↦ (hVU hx).1.le⟩
  have hhi : BddAbove V := ⟨c + 1, fun _ hx ↦ (hVU hx).2.le⟩
  have hV : V = Ioo (sInf V) (sSup V) := by
    refine le_antisymm ?_ (hVconn.Ioo_csInf_csSup_subset hlo hhi)
    simpa only [interior_Icc] using interior_maximal (subset_Icc_csInf_csSup hlo hhi) hVopen
  have hab : sInf V < sSup V := nonempty_Ioo.mp (hV ▸ hVconn.nonempty)
  have hIV : (I : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo (sInf V) (sSup V) := by
    rw [← hV, show V = _ from rfl, image_image]
    exact himage.symm
  have hclosed : closure (I : Set (OnePoint ℝ)) = circleTurnPoint '' Icc (sInf V) (sSup V) := by
    rw [hIV, closure_turnPoint_image_Ioo hab]
  refine ⟨sInf V, sSup V, lt_of_le_of_ne (le_csInf hVconn.nonempty (fun _ hx ↦ (hVU hx).1.le)) ?_,
    hab, lt_of_le_of_ne (csSup_le hVconn.nonempty (fun _ hx ↦ (hVU hx).2.le)) ?_, hIV⟩
  · intro h
    apply hc
    rw [hclosed, h]
    exact mem_image_of_mem _ (left_mem_Icc.mpr hab.le)
  · intro h
    apply hc
    rw [hclosed, ← turn_periodic c, ← h]
    exact mem_image_of_mem _ (right_mem_Icc.mpr hab.le)

/-- Every proper arc is the image of an open interval shorter than one turn.
`module: arc-lifts.exists_turn_arc` -/
theorem ProperArc.exists_eq_ofTurnIoo (I : ProperArc) :
    ∃ (a b : ℝ) (hab : a < b) (hb : b < a + 1), I = ProperArc.ofTurnIoo a b hab hb := by
  obtain ⟨p, hp⟩ := I.property.2.2
  obtain ⟨c, rfl⟩ := turn_surjective p
  rw [interior_compl] at hp
  obtain ⟨a, b, hca, hab, hbc, hI⟩ := exists_turn_endpoints_of_cut I hp
  exact ⟨a, b, hab, by linarith, ProperArc.ext hI⟩

/-- Compactly nested arcs admit strictly nested turn intervals. `module: arc-lifts.nested` -/
theorem ProperArc.exists_nested_ofTurnIoo {I J : ProperArc} (hJI : J.CompactlyInside I) :
    ∃ (a a' b' b : ℝ) (h₁ : a < a') (h₂ : a' < b') (h₃ : b' < b) (hb : b < a + 1),
      I = ProperArc.ofTurnIoo a b (h₁.trans (h₂.trans h₃)) hb ∧
        J = ProperArc.ofTurnIoo a' b' h₂ (h₃.trans (by linarith)) := by
  obtain ⟨p, hp⟩ := I.property.2.2
  obtain ⟨c, rfl⟩ := turn_surjective p
  rw [interior_compl] at hp
  obtain ⟨a, b, hca, _, hbc, hI⟩ := exists_turn_endpoints_of_cut I hp
  obtain ⟨a', b', hca', ha'b', hb'c, hJ⟩ :=
    exists_turn_endpoints_of_cut J (fun h ↦ hp (subset_closure (hJI h)))
  change closure (J : Set (OnePoint ℝ)) ⊆ (I : Set (OnePoint ℝ)) at hJI
  rw [hJ, closure_turnPoint_image_Ioo ha'b', hI] at hJI
  have hsub : Icc a' b' ⊆ Ioo a b := by
    intro t ht
    obtain ⟨s, hs, he⟩ := hJI (mem_image_of_mem _ ht)
    have hst := turn_cut_injOn c ⟨hca.trans hs.1, hs.2.trans hbc⟩
      ⟨hca'.trans_le ht.1, ht.2.trans_lt hb'c⟩ he
    exact hst ▸ hs
  exact ⟨a, a', b', b, (hsub (left_mem_Icc.mpr ha'b'.le)).1, ha'b',
    (hsub (right_mem_Icc.mpr ha'b'.le)).2, by linarith, ProperArc.ext hI, ProperArc.ext hJ⟩

end CftAnyons
