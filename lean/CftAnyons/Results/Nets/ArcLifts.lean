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

/-- Every proper arc is the image of an open interval shorter than one turn.
`module: arc-lifts.exists_turn_arc` -/
theorem ProperArc.exists_eq_ofTurnIoo (I : ProperArc) :
    ∃ (a b : ℝ) (hab : a < b) (hb : b < a + 1), I = ProperArc.ofTurnIoo a b hab hb := by
  obtain ⟨p, hp⟩ := I.property.2.2
  obtain ⟨c, rfl⟩ := turn_surjective p
  rw [interior_compl] at hp
  obtain ⟨a, b, hca, hab, hbc, hI⟩ := I.turnArc_of_cut hp
  exact ⟨a, b, hab, by linarith, ProperArc.ext hI⟩

/-- Compactly nested arcs admit strictly nested turn intervals. `module: arc-lifts.nested` -/
theorem ProperArc.exists_nested_ofTurnIoo {I J : ProperArc} (hJI : J.CompactlyInside I) :
    ∃ (a a' b' b : ℝ) (h₁ : a < a') (h₂ : a' < b') (h₃ : b' < b) (hb : b < a + 1),
      I = ProperArc.ofTurnIoo a b (h₁.trans (h₂.trans h₃)) hb ∧
        J = ProperArc.ofTurnIoo a' b' h₂ (h₃.trans (by linarith)) := by
  obtain ⟨p, hp⟩ := I.property.2.2
  obtain ⟨c, rfl⟩ := turn_surjective p
  rw [interior_compl] at hp
  obtain ⟨a, b, hca, _, hbc, hI⟩ := I.turnArc_of_cut hp
  obtain ⟨a', b', hca', ha'b', hb'c, hJ⟩ :=
    J.turnArc_of_cut (fun h ↦ hp (subset_closure (hJI h)))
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
