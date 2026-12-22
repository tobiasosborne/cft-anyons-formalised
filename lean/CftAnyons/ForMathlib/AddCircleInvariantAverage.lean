/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Averages over the circle that are invariant under a grid

A finite average of the values of a function on the circle that does not change when all points
move by a multiple of `1 / n` is close to the integral, with the oscillation of the function over
the length `1 / n` as the error. -/

@[expose] public section

open MeasureTheory

/-- Every point of the circle is within `1 / n` of a multiple of `1 / n`. -/
theorem ZMod.exists_norm_sub_toAddCircle_le (n : ℕ) [NeZero n] (v : UnitAddCircle) :
    ∃ i : ZMod n, ‖v - toAddCircle i‖ ≤ 1 / n := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ⟨(round (n * t) : ℤ), ?_⟩
  rw [toAddCircle_intCast]
  refine (QuotientAddGroup.norm_mk_le_norm (m := t - round (n * t) / n)).trans ?_
  rw [Real.norm_eq_abs, show t - round (n * t) / n = (n * t - round (n * t)) / n by field_simp,
    abs_div, abs_of_pos hn]
  gcongr
  linarith [abs_sub_round (n * t)]

namespace UnitAddCircle

variable {X E : Type*} [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n : ℕ} [NeZero n]

/-- A finite average of a continuous function over points of the circle, invariant under the moves
of all points by multiples of `1 / n`, differs from the integral at most by the oscillation of the
function over the length `1 / n`. -/
theorem norm_sum_smul_sub_integral_le {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) (hc₁ : ∑ x, c x = 1)
    {p : X → UnitAddCircle} {e : ZMod n → Equiv.Perm X} (hce : ∀ i x, c (e i x) = c x)
    (hpe : ∀ i x, p (e i x) = p x + ZMod.toAddCircle i) {ψ : UnitAddCircle → E}
    (hψ : Continuous ψ) {ε : ℝ} (hε : ∀ u v, ‖u - v‖ ≤ 1 / n → ‖ψ u - ψ v‖ ≤ ε) :
    ‖∑ x, c x • ψ (p x) - ∫ v, ψ v‖ ≤ ε := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hint (x : X) : Integrable fun v ↦ c x • ψ (p x + v) :=
    ((hψ.comp (continuous_const.add
      continuous_id)).const_smul (c x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  -- The average of the translates of `ψ` is the integral.
  have h₁ : ∫ v, ∑ x, c x • ψ (p x + v) = ∫ v, ψ v := by
    rw [integral_finsetSum _ fun x _ ↦ hint x]
    simp only [integral_smul, integral_add_left_eq_self ψ]
    rw [← Finset.sum_smul, hc₁, one_smul]
  have h₂ : ∫ _ : UnitAddCircle, ∑ x, c x • ψ (p x) = ∑ x, c x • ψ (p x) := by simp
  -- Every translate is near a translate by the grid.
  have h₃ (v : UnitAddCircle) : ‖∑ x, c x • ψ (p x) - ∑ x, c x • ψ (p x + v)‖ ≤ ε := by
    obtain ⟨i, hi⟩ := ZMod.exists_norm_sub_toAddCircle_le n v
    rw [← Equiv.sum_comp (e i) fun x ↦ c x • ψ (p x), ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le (f := fun x ↦ c (e i x) • ψ (p (e i x)) - c x • ψ (p x + v)) _
      (n := fun x ↦ c x * ε) fun x _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hc₁, one_mul])
    rw [hce, hpe, ← smul_sub, norm_smul, Real.norm_of_nonneg (hc x)]
    refine mul_le_mul_of_nonneg_left (hε _ _ ?_) (hc x)
    rwa [add_sub_add_left_eq_sub, norm_sub_rev]
  rw [← h₁, ← h₂, ← integral_sub (integrable_const _) (integrable_finsetSum _ fun x _ ↦ hint x)]
  exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall h₃)).trans_eq (by simp)

end UnitAddCircle
