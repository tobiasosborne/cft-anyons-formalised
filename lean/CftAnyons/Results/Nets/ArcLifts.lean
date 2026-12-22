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

/-- Every proper arc is the image of an open interval shorter than one turn.
`module: arc-lifts.exists_turn_arc` -/
theorem ProperArc.exists_eq_ofTurnIoo (I : ProperArc) :
    ∃ (a b : ℝ) (hab : a < b) (hb : b < a + 1), I = ProperArc.ofTurnIoo a b hab hb := by
  obtain ⟨p, hp⟩ := I.property.2.2
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective p
  rw [interior_compl] at hp
  obtain ⟨a, b, hca, hab, hbc, hI⟩ := I.turnArc_of_cut hp
  exact ⟨a, b, hab, by linarith, ProperArc.ext hI⟩

/-- Compactly nested arcs admit strictly nested turn intervals. `module: arc-lifts.nested` -/
theorem ProperArc.exists_nested_ofTurnIoo {I J : ProperArc} (hJI : J.CompactlyInside I) :
    ∃ (a a' b' b : ℝ) (h₁ : a < a') (h₂ : a' < b') (h₃ : b' < b) (hb : b < a + 1),
      I = ProperArc.ofTurnIoo a b (h₁.trans (h₂.trans h₃)) hb ∧
        J = ProperArc.ofTurnIoo a' b' h₂ (h₃.trans (by linarith)) := by
  obtain ⟨a, a', b', b, h₁, h₂, h₃, hb, hJ, hI⟩ := hJI.exists_turns
  exact ⟨a, a', b', b, h₁, h₂, h₃, hb, ProperArc.ext hI, ProperArc.ext hJ⟩

end CftAnyons
