/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Riemann sums of continuous functions on the circle

The means of a continuous function on the circle `ℝ/ℤ` over the points `x / n` with `x < n` converge
to its integral. The means with alternating signs over an even number of points converge to zero.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology

namespace UnitAddCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The means of a continuous function on the circle over the multiples of `1 / n` converge to its
integral. -/
theorem tendsto_smul_sum_range [CompleteSpace E] {G : UnitAddCircle → E} (hG : Continuous G) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ x ∈ range n, G ((x / n : ℝ) : UnitAddCircle)) atTop
      (𝓝 (∫ t, G t)) := by
  have hg : Continuous fun t : ℝ ↦ G (t : UnitAddCircle) := hG.comp (AddCircle.continuous_mk' 1)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hG) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_pos N).trans_le hn
  have hnδ : (n : ℝ)⁻¹ < δ := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)).trans_lt hN
  -- Compare the integral over each step with the value at its left end.
  have hstep (x : ℕ) : ((x + 1 : ℕ) : ℝ) / n - x / n = (n : ℝ)⁻¹ := by push_cast; field_simp; ring
  have hint : ∑ x ∈ range n, ∫ t in (x / n : ℝ)..((x + 1 : ℕ) / n : ℝ), G (t : UnitAddCircle) =
      ∫ t, G t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k / n : ℝ))
      fun k _ ↦ hg.intervalIntegrable _ _, ← UnitAddCircle.intervalIntegral_preimage 0 G]
    simp [hn₀.ne']
  have hbound (x : ℕ) : ‖(n : ℝ)⁻¹ • G ((x / n : ℝ) : UnitAddCircle) -
      ∫ t in (x / n : ℝ)..((x + 1 : ℕ) / n : ℝ), G (t : UnitAddCircle)‖ ≤ ε / 2 * (n : ℝ)⁻¹ := by
    have hle : (x / n : ℝ) ≤ ((x + 1 : ℕ) / n : ℝ) := by
      rw [← sub_nonneg, hstep]; positivity
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (f := fun t : ℝ ↦ G ((x / n : ℝ) : UnitAddCircle) - G (t : UnitAddCircle))
      (a := (x / n : ℝ)) (b := ((x + 1 : ℕ) / n : ℝ)) fun t ht ↦ by
        rw [Set.uIoc_of_le hle] at ht
        rw [← dist_eq_norm]
        refine (hGδ ?_).le
        rw [dist_eq_norm, ← AddCircle.coe_sub]
        refine (QuotientAddGroup.norm_mk_le_norm).trans_lt ?_
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.1.le)]
        exact ((sub_le_sub_right ht.2 _).trans_eq (hstep x)).trans_lt hnδ
    rwa [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
      intervalIntegral.integral_const, hstep, abs_of_pos (inv_pos.2 hn₀)] at h
  rw [dist_eq_norm, ← hint, smul_sum, ← sum_sub_distrib]
  calc _ ≤ ∑ _x ∈ range n, ε / 2 * (n : ℝ)⁻¹ := norm_sum_le_of_le _ fun x _ ↦ hbound x
    _ = ε / 2 := by simp; field_simp
    _ < ε := half_lt_self hε

private theorem sum_range_two_mul_neg_one_pow_smul (a : ℕ → E) (k : ℕ) :
    ∑ x ∈ range (2 * k), (-1 : ℝ) ^ x • a x =
      (2 : ℝ) • ∑ y ∈ range k, a (2 * y) - ∑ x ∈ range (2 * k), a x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, sum_range_succ, sum_range_succ, ih, sum_range_succ _ k, sum_range_succ a,
      sum_range_succ a]
    have h : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [pow_succ, h, one_mul, one_smul, neg_one_smul, smul_add, two_smul ℝ (a (2 * k))]
    abel

/-- The means with alternating signs of a continuous function on the circle over the multiples of
`1 / (2 k)` converge to zero. -/
theorem tendsto_smul_sum_range_neg_one_pow [CompleteSpace E] {G : UnitAddCircle → E}
    (hG : Continuous G) :
    Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ)⁻¹ • ∑ x ∈ range (2 * k),
      (-1 : ℝ) ^ x • G ((x / (2 * k : ℕ) : ℝ) : UnitAddCircle)) atTop (𝓝 0) := by
  have h₁ := tendsto_smul_sum_range hG
  have h₂ := h₁.comp (tendsto_id.const_mul_atTop' (r := 2) two_pos)
  rw [← sub_self (∫ t, G t)]
  refine (h₁.sub h₂).congr fun k ↦ ?_
  rw [sum_range_two_mul_neg_one_pow_smul, smul_sub, smul_smul]
  congr 2
  · push_cast
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ two_ne_zero, one_mul]
  · refine sum_congr rfl fun y _ ↦ ?_
    push_cast
    rw [mul_div_mul_left _ _ two_ne_zero]

end UnitAddCircle
