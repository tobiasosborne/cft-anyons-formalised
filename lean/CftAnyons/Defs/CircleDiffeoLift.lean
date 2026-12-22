/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
public import CftAnyons.ForMathlib.UnitAddCircleDiffeoLift
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Lifts of the diffeomorphisms of the circle in turns

Basic facts on `circleDiffeoGroup` and `circleTurnPoint`: the turns modulo one are homeomorphic to
the circle, every diffeomorphism of the circle has a lift in the group `UnitAddCircle.DiffeoLift`,
and two maps of the line that describe the same circle map differ by an integer. -/

@[expose] public section

open Filter Set Topology UnitAddCircle

namespace CftAnyons

/-- The turns modulo one are homeomorphic to the points of the circle. `db: circle-turn-point` -/
theorem isHomeomorph_lift_circleTurnPoint : IsHomeomorph circleTurnPoint_periodic.lift := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine isHomeomorph_iff_continuous_bijective.mpr
    ⟨continuous_circleTurnPoint.quotient_lift _, fun x y h ↦ ?_, fun p ↦ ?_⟩
  · induction x using QuotientAddGroup.induction_on with | _ s
    induction y using QuotientAddGroup.induction_on with | _ t
    obtain ⟨k, rfl⟩ := exists_int_of_circleTurnPoint_eq h
    simp
  · obtain ⟨t, rfl⟩ := circleTurnPoint_surjective p
    exact ⟨t, rfl⟩

/-- Every diffeomorphism of the circle has a lift. `db: circle-diffeo-group` -/
theorem exists_diffeoLift (g : circleDiffeoGroup) :
    ∃ φ : DiffeoLift, ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (φ.val t) := by
  obtain ⟨φ, hm, hs, hi, hp, h⟩ := g.2
  exact ⟨⟨φ, hm, hs, hi, hp⟩, h⟩

/-- Two continuous maps of the line that describe the same map of the circle differ by an integer.
`db: circle-turn-point` -/
theorem exists_int_of_circleTurnPoint_comp_eq {f f' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (h : ∀ t, circleTurnPoint (f t) = circleTurnPoint (f' t)) :
    ∃ k : ℤ, ∀ t, f t = f' t + k := by
  choose k hk using fun t ↦ exists_int_of_circleTurnPoint_eq (h t)
  have hc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    exact (hf.sub hf').congr fun t ↦ by simp [hk t]
  exact ⟨k 0, fun t ↦ by rw [hk t, hc.isConst_of_preconnectedSpace t 0]⟩

/-- Two maps of the line that describe the same map of the circle near a point have the same
derivative there. `db: circle-turn-point` -/
theorem deriv_eq_of_circleTurnPoint_comp_eq {f f' : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t)
    (hf' : ContinuousAt f' t)
    (h : ∀ᶠ s in 𝓝 t, circleTurnPoint (f s) = circleTurnPoint (f' s)) :
    deriv f t = deriv f' t := by
  obtain ⟨n, hn⟩ := exists_int_of_circleTurnPoint_eq h.self_of_nhds
  have hev : f =ᶠ[𝓝 t] fun s ↦ f' s + n := by
    filter_upwards [h, (hf.sub hf').eventually (Metric.ball_mem_nhds _ one_pos)] with s hs hd
    obtain ⟨m, hm⟩ := exists_int_of_circleTurnPoint_eq hs
    rw [Pi.sub_apply, Pi.sub_apply, hm, hn, add_sub_cancel_left, add_sub_cancel_left,
      Int.dist_cast_real, Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs,
      ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at hd
    rw [hm, hd]
  rw [hev.deriv_eq, deriv_add_const]

end CftAnyons
