/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Values of a finite product of power series

If finitely many power series converge absolutely at a point of a commutative Banach ring, then so
does their product, and its value is the product of the values.
-/

@[expose] public section

open Finset

namespace PowerSeries

variable {R : Type*} [NormedCommRing R]

private theorem coeff_mul_mul_pow (p q : PowerSeries R) (z : R) (n : ℕ) :
    coeff n (p * q) * z ^ n =
      ∑ kl ∈ antidiagonal n, coeff kl.1 p * z ^ kl.1 * (coeff kl.2 q * z ^ kl.2) := by
  rw [coeff_mul, sum_mul]
  refine sum_congr rfl fun kl hkl ↦ ?_
  rw [← mem_antidiagonal.mp hkl, pow_add]
  ring

private theorem coeff_one_mul_pow (z : R) (n : ℕ) :
    coeff n (1 : PowerSeries R) * z ^ n = if n = 0 then 1 else 0 := by
  rw [coeff_one]
  split_ifs with h <;> simp [h]

/-- A finite product of power series that converge absolutely at `z` converges absolutely
at `z`. -/
theorem summable_norm_coeff_prod_mul_pow {ι : Type*} (s : Finset ι) (p : ι → PowerSeries R) (z : R)
    (hp : ∀ i ∈ s, Summable fun n ↦ ‖coeff n (p i) * z ^ n‖) :
    Summable fun n ↦ ‖coeff n (∏ i ∈ s, p i) * z ^ n‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [prod_empty, coeff_one_mul_pow, ite_eq_right (by simpa using hn), norm_zero]
  | insert a s ha ih =>
    simp only [prod_insert ha, coeff_mul_mul_pow]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n ↦ coeff n (p a) * z ^ n)
      (g := fun n ↦ coeff n (∏ i ∈ s, p i) * z ^ n) (hp a (mem_insert_self a s))
      (ih fun i hi ↦ hp i (mem_insert_of_mem hi))

/-- The value of a finite product of power series that converge absolutely at `z` is the product of
the values. -/
theorem tsum_coeff_prod_mul_pow [CompleteSpace R] {ι : Type*} (s : Finset ι)
    (p : ι → PowerSeries R) (z : R) (hp : ∀ i ∈ s, Summable fun n ↦ ‖coeff n (p i) * z ^ n‖) :
    ∑' n, coeff n (∏ i ∈ s, p i) * z ^ n = ∏ i ∈ s, ∑' n, coeff n (p i) * z ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, coeff_one_mul_pow, tsum_ite_eq]
  | insert a s ha ih =>
    have hs := fun i hi ↦ hp i (mem_insert_of_mem hi)
    simp only [prod_insert ha, coeff_mul_mul_pow]
    rw [← ih hs, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (hp a (mem_insert_self a s)) (summable_norm_coeff_prod_mul_pow s p z hs)]

end PowerSeries
