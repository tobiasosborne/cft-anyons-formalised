/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Integrals of finite sums of unit translates -/

@[expose] public section

open MeasureTheory

namespace intervalIntegral

/-- Integrating the first `n` unit translates of a function over a unit interval gives its
integral over the corresponding interval of length `n`.
Used by `module: ratio-bank-kernel.coarse`. -/
theorem integral_sum_unit_translates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) (s : ℝ) (n : ℕ) :
    (∫ α in 0..1, ∑ i : Fin n, f (s + i + α)) = ∫ j in s..s + n, f j := by
  have hint (i : Fin n) : IntervalIntegrable (fun α ↦ f (s + i + α)) volume 0 1 := by
    have hi := hf.intervalIntegrable (μ := volume) (a := 0 + (s + i)) (b := 1 + (s + i))
    simpa only [add_comm (s + i), add_sub_cancel_right] using hi.comp_add_right (s + i)
  rw [integral_finsetSum (fun i _ ↦ hint i)]
  simp_rw [add_comm (s + (_ : Fin n)), integral_comp_add_right, zero_add]
  change (∑ i : Fin n, (fun k : ℕ ↦ ∫ x in s + k..1 + (s + k), f x) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∫ x in s + k..1 + (s + k), f x)]
  have he (k : ℕ) : 1 + (s + k) = s + ((k + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  simp_rw [he]
  simpa only [Nat.cast_zero, add_zero] using
    sum_integral_adjacent_intervals (n := n) (a := fun k ↦ s + (k : ℝ))
      (fun _ _ ↦ hf.intervalIntegrable (μ := volume))

/-- Integrating a sum of finite translate sums gives the sum of their interval integrals.
Used by `module: ratio-bank-kernel.coarse` and `module: ratio-bank-kernel.detail`. -/
theorem integral_sum_family_unit_translates {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (f : ι → ℝ → E) (hf : ∀ r, Integrable (f r))
    (s : ι → ℝ) (n : ℕ) :
    (∫ α in 0..1, ∑ i : Fin n, ∑ r, f r (s r + i + α)) =
      ∑ r, ∫ j in s r..s r + n, f r j := by
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin n))]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun r _ ↦ integral_sum_unit_translates (hf r) (s r) n
  · intro r _
    have hi (i : Fin n) : IntervalIntegrable (fun α ↦ f r (s r + i + α)) volume 0 1 := by
      have h := (hf r).intervalIntegrable (μ := volume)
        (a := 0 + (s r + i)) (b := 1 + (s r + i))
      simpa only [add_comm (s r + i), add_sub_cancel_right] using h.comp_add_right (s r + i)
    convert IntervalIntegrable.sum (s := Finset.univ) (fun i _ ↦ hi i) using 1
    funext α
    simp only [Finset.sum_apply]

end intervalIntegral
