/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # The Cauchy product formula in `ℝ≥0∞`

The generic Cauchy product formula `Summable.tsum_mul_tsum_eq_tsum_sum_range`
does not apply to `ℝ≥0∞`, which is not a topological semiring. For extended
nonnegative reals it follows instead from Tonelli-type rearrangements.
-/

@[expose] public section

open Finset

namespace ENNReal

/-- The **Cauchy product formula** for two series of extended nonnegative
real numbers, expressed by summing over `Finset.range`. -/
theorem tsum_mul_tsum_eq_tsum_sum_range (a b : ℕ → ℝ≥0∞) :
    (∑' k, a k) * (∑' l, b l)
      = ∑' n, ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
  have h1 : (∑' k, a k) * (∑' l, b l) = ∑' p : ℕ × ℕ, a p.1 * b p.2 := by
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
  rw [h1, ← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
    (fun p : ℕ × ℕ => a p.1 * b p.2), tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => a k * b l)]
  rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rfl

end ENNReal
