/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.NoZeroSMulDivisors.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Tactic.Ring

/-!
# Forward differences on the integers

A function with vanishing iterated forward difference has a finite Newton expansion about
any integer. Over a characteristic-zero field it has a power expansion of the same degree bound.
-/

@[expose] public section

open Finset Function fwdDiff

namespace CftAnyons

/-- Functions on `ℤ` with equal differences that agree at one point are equal. -/
private theorem eq_of_fwdDiff_eq {M : Type*} [AddCommGroup M] {f g : ℤ → M}
    (h : ∀ m, (Δ_[1] f) m = (Δ_[1] g) m) {m₀ : ℤ} (h₀ : f m₀ = g m₀) (m : ℤ) :
    f m = g m := by
  induction m using Int.inductionOn' (b := m₀) with
  | zero => exact h₀
  | succ k _ ih =>
    have hk := h k
    simp only [fwdDiff, ih, sub_left_inj] at hk
    exact hk
  | pred k _ ih =>
    have hk := h (k - 1)
    simpa [fwdDiff, ih] using hk

/-- The finite Newton expansion about an arbitrary integer. `module: int-newton.newton` -/
theorem fwdDiff_iter_eq_zero_newton {M : Type*} [AddCommGroup M] (f : ℤ → M) (n : ℕ)
    (hf : ∀ m, ((Δ_[1])^[n] f) m = 0) (m₀ m : ℤ) :
    f m = ∑ j ∈ range n, Ring.choose (m - m₀) j • ((Δ_[1])^[j] f) m₀ := by
  induction n generalizing f m with
  | zero => simpa using hf m
  | succ n ih =>
    apply eq_of_fwdDiff_eq ?_ (m₀ := m₀) ?_ m
    · intro k
      rw [ih (Δ_[1] f) (by simpa only [iterate_succ_apply]) (m := k)]
      simp only [fwdDiff, sum_range_succ', Ring.choose_zero_right,
        show k + 1 - m₀ = (k - m₀) + 1 by abel,
        Ring.choose_succ_succ, iterate_succ_apply, add_smul, sum_add_distrib]
      abel
    · simp [sum_range_succ']

/-- An integer binomial coefficient is a polynomial of degree `j` in its upper argument. -/
private theorem cast_choose_eq_sum {K : Type*} [Field K] [CharZero K] (m : ℤ)
    {j n : ℕ} (hj : j < n) :
    ((Ring.choose m j : ℤ) : K) =
      ∑ p : Fin n, ((m : K) ^ (p : ℕ)) *
        (((j.factorial : K)⁻¹) * (((descPochhammer ℤ j).coeff p : ℤ) : K)) := by
  have he := Ring.descPochhammer_eq_factorial_smul_choose m j
  rw [← Polynomial.eval_eq_smeval, nsmul_eq_mul] at he
  have heK : (((descPochhammer ℤ j).eval m : ℤ) : K) =
      (j.factorial : K) * ((Ring.choose m j : ℤ) : K) := by exact_mod_cast he
  have hjK : (j.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have heval := Polynomial.eval₂_eq_sum_range' (Int.castRingHom K)
    (p := descPochhammer ℤ j) (by simpa only [descPochhammer_natDegree] using hj) (m : K)
  rw [Polynomial.eval₂_at_intCast] at heval
  calc
    ((Ring.choose m j : ℤ) : K) = (j.factorial : K)⁻¹ *
        (((descPochhammer ℤ j).eval m : ℤ) : K) := by
      rw [heK, inv_mul_cancel_left₀ hjK]
    _ = _ := by
      rw [show (((descPochhammer ℤ j).eval m : ℤ) : K) =
          ∑ i ∈ range n, (((descPochhammer ℤ j).coeff i : ℤ) : K) * (m : K) ^ i from heval,
        Fin.sum_univ_eq_sum_range (fun i ↦ (m : K) ^ i *
          ((j.factorial : K)⁻¹ * (((descPochhammer ℤ j).coeff i : ℤ) : K))), mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring

/-- Iterated differences commute with multiplying a fixed vector by a scalar function. -/
private theorem fwdDiff_iter_smul_const {M : Type*} [AddCommGroup M] (f : ℤ → ℤ) (v : M) (n : ℕ) :
    (Δ_[1])^[n] (fun m ↦ f m • v) = fun m ↦ ((Δ_[1])^[n] f) m • v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, fwdDiff_smul_const, iterate_succ_apply']
    rfl

/-- Vanishing iterated differences characterize power expansions of degree below the order
of differentiation. `module: int-newton.iff_poly` -/
theorem fwdDiff_iter_eq_zero_iff_poly {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] (f : ℤ → M) (n : ℕ) :
    (∀ m, ((Δ_[1])^[n] f) m = 0) ↔
      ∃ a : Fin n → M, ∀ m : ℤ, f m = ∑ p : Fin n, ((m : K) ^ (p : ℕ)) • a p := by
  constructor
  · intro hf
    refine ⟨fun p ↦ ∑ j ∈ range n, ((j.factorial : K)⁻¹ *
      (((descPochhammer ℤ j).coeff p : ℤ) : K)) • ((Δ_[1])^[j] f) 0, fun m ↦ ?_⟩
    rw [fwdDiff_iter_eq_zero_newton f n hf 0 m, sub_zero]
    simp only [smul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [← Int.cast_smul_eq_zsmul K, cast_choose_eq_sum m (mem_range.mp hj), sum_smul]
    exact sum_congr rfl fun _ _ ↦ (smul_smul ..).symm
  · rintro ⟨a, ha⟩
    have hsum : f = ∑ p : Fin n, fun m : ℤ ↦ (m ^ (p : ℕ)) • a p := by
      funext m
      rw [Finset.sum_apply, ha m]
      exact sum_congr rfl fun p _ ↦ by rw [← Int.cast_pow, Int.cast_smul_eq_zsmul K]
    intro m
    rw [hsum, fwdDiff_iter_finsetSum]
    refine congrFun (sum_eq_zero fun p _ ↦ ?_) m
    rw [fwdDiff_iter_smul_const, fwdDiff_iter_pow_eq_zero_of_lt p.isLt]
    exact funext fun _ ↦ zero_smul _ _

/-- A cubic with roots at `-1`, `0` and `1` is determined by its third difference.
Over a torsion-free additive group, a fourth root forces it to vanish.
`module: int-newton.cubic_roots` -/
theorem fwdDiff_iter_four_eq_zero_cubic {M : Type*} [AddCommGroup M] [NoZeroSMulDivisors ℤ M]
    (f : ℤ → M) (hf : ∀ m, ((Δ_[1])^[4] f) m = 0) (hneg : f (-1) = 0)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    (∀ m : ℤ, (6 : ℤ) • f m = (m ^ 3 - m) • ((Δ_[1])^[3] f) (-1)) ∧
    (∀ r : ℤ, r ∉ ({-1, 0, 1} : Set ℤ) → f r = 0 → f = 0) := by
  have h (m : ℤ) : (6 : ℤ) • f m = (m ^ 3 - m) • ((Δ_[1])^[3] f) (-1) := by
    have hd₁ : (Δ_[1] f) (-1) = 0 := by simpa [fwdDiff, hneg] using h₀
    have hd₂ : ((Δ_[1])^[2] f) (-1) = 0 := by
      rw [iterate_succ_apply', iterate_one]
      norm_num [fwdDiff, hneg, h₀, h₁]
    have hn := fwdDiff_iter_eq_zero_newton f 4 hf (-1) m
    simp only [sum_range_succ, iterate_zero, id_eq, iterate_one, sub_neg_eq_add, hneg, hd₁,
      hd₂, smul_zero, sum_range_zero, zero_add] at hn
    rw [hn, smul_smul]
    have he : (6 : ℤ) * Ring.choose (m + 1) 3 = m ^ 3 - m := by
      have h₃ := Ring.descPochhammer_eq_factorial_smul_choose (m + 1) 3
      rw [← Polynomial.eval_eq_smeval, nsmul_eq_mul, descPochhammer_eval_eq_prod_range] at h₃
      refine h₃.symm.trans ?_
      simp only [prod_range_succ, prod_range_zero]
      push_cast
      ring
    rw [he]
  refine ⟨h, fun r hr hfr ↦ ?_⟩
  have hr' : r ^ 3 - r ≠ 0 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
    rw [show r ^ 3 - r = (r - 1) * r * (r + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by omega) hr.2.1) (by omega)
  have hd : ((Δ_[1])^[3] f) (-1) = 0 := by
    have hh := h r
    rw [hfr, smul_zero] at hh
    exact (eq_zero_or_eq_zero_of_smul_eq_zero hh.symm).resolve_left hr'
  funext m
  exact (eq_zero_or_eq_zero_of_smul_eq_zero (by simpa [hd] using h m)).resolve_left
    (by decide : (6 : ℤ) ≠ 0)

end CftAnyons
