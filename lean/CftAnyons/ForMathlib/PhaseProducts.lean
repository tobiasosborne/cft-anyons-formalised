/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-! # Products of real phases

Two computations with products of complex phases `exp (x * I)` for real `x`: the product of
the geometric phases `exp (2πi c y / (2n))` over `y < 2n`, and a product of phases
`exp (πi (-1)^(e+1) G j)` whose angles sum to a half-integer multiple of `π`.
-/

@[expose] public section

open scoped BigOperators

namespace Complex

/-- The product of two real phases is the phase of the sum of their angles. -/
theorem exp_ofReal_mul_I_mul (x y : ℝ) :
    Complex.exp (↑x * Complex.I) * Complex.exp (↑y * Complex.I) =
      Complex.exp (↑(x + y) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Conjugating a real phase negates its angle. -/
theorem star_exp_ofReal_mul_I (x : ℝ) :
    star (Complex.exp (↑x * Complex.I)) = Complex.exp (↑(-x) * Complex.I) := by
  simp [← Complex.exp_conj]

/-- The product of the geometric phases `exp (2πi c y / (2n))` over `y < 2n` is
`exp (πi c (2n - 1))`. -/
theorem prod_exp_two_pi_mul_div {n : ℕ} (hn : n ≠ 0) (c : ℝ) :
    ∏ y : Fin (2 * n), Complex.exp (↑(2 * Real.pi * c * (y : ℕ) / (2 * (n : ℝ))) *
        Complex.I) =
      Complex.exp (↑(Real.pi * c * (2 * (n : ℝ) - 1)) * Complex.I) := by
  have h1 : ∀ y : Fin (2 * n), Complex.exp
        (↑(2 * Real.pi * c * (y : ℕ) / (2 * (n : ℝ))) * Complex.I) =
      (Complex.exp (↑(2 * Real.pi * c / (2 * (n : ℝ))) * Complex.I)) ^ (y : ℕ) := by
    intro y
    have e : (↑(2 * Real.pi * c * (y : ℕ) / (2 * (n : ℝ))) : ℂ) * Complex.I =
        (y : ℕ) * ((↑(2 * Real.pi * c / (2 * (n : ℝ))) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_nat_mul]
  calc ∏ y : Fin (2 * n), Complex.exp (↑(2 * Real.pi * c * (y : ℕ) / (2 * (n : ℝ))) *
          Complex.I) =
      ∏ y : Fin (2 * n), (Complex.exp (↑(2 * Real.pi * c / (2 * (n : ℝ))) *
        Complex.I)) ^ (y : ℕ) :=
      Finset.prod_congr rfl (fun y _ ↦ h1 y)
    _ = (Complex.exp (↑(2 * Real.pi * c / (2 * (n : ℝ))) * Complex.I)) ^
        (n * (2 * n - 1)) := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) (2 * n), Finset.sum_range_id,
        show 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    _ = Complex.exp (↑(Real.pi * c * (2 * (n : ℝ) - 1)) * Complex.I) := by
      have hDne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have e : ((n * (2 * n - 1) : ℕ) : ℝ) * (2 * Real.pi * c / (2 * (n : ℝ))) =
          Real.pi * c * (2 * (n : ℝ) - 1) := by
        have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
          push_cast
          ring
        rw [Nat.cast_mul, hcast]
        field_simp
      rw [← Complex.exp_nat_mul]
      congr 1
      rw [← Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul, e]

/-- A product of phases `exp (πi (-1)^(e+1) G j)` over a finset, times `(-1)^m`, when the
numbers `G j` sum to `m + δ / 2`. -/
theorem prod_exp_pi_mul_mul_neg_one_pow {ι : Type*} (s : Finset ι) (G : ι → ℝ) (e m : ℕ)
    (δ : ℝ) (hsum : ∑ j ∈ s, G j = (m : ℝ) + δ / 2) :
    (∏ j ∈ s, Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * G j) * Complex.I)) *
        (-1 : ℂ) ^ m =
      Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * δ / 2) * Complex.I) := by
  have hexpm : Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * (m : ℝ)) * Complex.I) =
      (-1 : ℂ) ^ m := by
    have e' : (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * (m : ℝ)) : ℂ) * Complex.I =
        (m : ℕ) * ((↑(Real.pi * (-1 : ℝ) ^ (e + 1)) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [e', Complex.exp_nat_mul]
    congr 1
    rcases Nat.even_or_odd (e + 1) with h | h
    · rw [h.neg_one_pow]
      simp [Complex.exp_pi_mul_I]
    · rw [h.neg_one_pow,
        show (↑(Real.pi * (-1 : ℝ)) : ℂ) * Complex.I = -(↑Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      simp
  have hsum' : ∑ j ∈ s, Real.pi * (-1 : ℝ) ^ (e + 1) * G j =
      Real.pi * (-1 : ℝ) ^ (e + 1) * ((m : ℝ) + δ / 2) := by
    rw [← Finset.mul_sum, hsum]
  have hprod : (∏ j ∈ s, Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * G j) *
        Complex.I)) =
      Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * ((m : ℝ) + δ / 2)) * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum']
  calc (∏ j ∈ s, Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * G j) * Complex.I)) *
          (-1 : ℂ) ^ m =
      Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * ((m : ℝ) + δ / 2)) * Complex.I) *
        (-1 : ℂ) ^ m := by rw [hprod]
    _ = Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * δ / 2) * Complex.I) := by
      have hsplit : (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * ((m : ℝ) + δ / 2)) : ℂ) *
            Complex.I =
          (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * (m : ℝ)) : ℂ) * Complex.I +
            (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * δ / 2) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hsplit, Complex.exp_add, hexpm]
      calc ((-1 : ℂ) ^ m * Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * δ / 2) *
              Complex.I)) * (-1 : ℂ) ^ m =
          Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (e + 1) * δ / 2) * Complex.I) *
            ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) := by ring
        _ = _ := by rw [← mul_pow]; norm_num

/-- The phase factor `exp (-πi (α - D) (2D - 1)) * exp (πi (-1)^(D+1) [α = 1] / 2)` at
`α = 1` equals that at `α = 1 / 2`: the two angles differ by an integer multiple of `2π`. -/
theorem exp_seaPhase_one_eq_half (D : ℕ) :
    Complex.exp (↑(-(Real.pi * (1 - (D : ℝ)) * (2 * (D : ℝ) - 1))) * Complex.I) *
        Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (D + 1) * 1 / 2) * Complex.I) =
      Complex.exp (↑(-(Real.pi * (1 / 2 - (D : ℝ)) * (2 * (D : ℝ) - 1))) * Complex.I) *
        Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (D + 1) * 0 / 2) * Complex.I) := by
  have key : ∃ n : ℤ,
      -(Real.pi * (1 - (D : ℝ)) * (2 * (D : ℝ) - 1)) +
          Real.pi * (-1 : ℝ) ^ (D + 1) * 1 / 2 =
        -(Real.pi * (1 / 2 - (D : ℝ)) * (2 * (D : ℝ) - 1)) +
          Real.pi * (-1 : ℝ) ^ (D + 1) * 0 / 2 + 2 * Real.pi * n := by
    rcases Nat.even_or_odd D with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨-(t : ℤ), ?_⟩
      have hs : ((-1 : ℝ)) ^ (D + 1) = -1 := by
        have hodd : Odd (D + 1) := ⟨t, by omega⟩
        exact hodd.neg_one_pow
      rw [hs]
      have hD : (D : ℝ) = 2 * t := by
        have h2t : D = 2 * t := by omega
        exact_mod_cast h2t
      rw [hD]
      push_cast
      ring
    · refine ⟨-(t : ℤ), ?_⟩
      have hs : ((-1 : ℝ)) ^ (D + 1) = 1 := by
        have heven : Even (D + 1) := ⟨t + 1, by omega⟩
        exact heven.neg_one_pow
      rw [hs]
      have hD : (D : ℝ) = 2 * t + 1 := by exact_mod_cast ht
      rw [hD]
      push_cast
      ring
  obtain ⟨n, hn⟩ := key
  rw [Complex.exp_ofReal_mul_I_mul, Complex.exp_ofReal_mul_I_mul, hn]
  rw [show (↑(-(Real.pi * (1 / 2 - (D : ℝ)) * (2 * (D : ℝ) - 1)) +
        Real.pi * (-1 : ℝ) ^ (D + 1) * 0 / 2 + 2 * Real.pi * (n : ℝ)) * Complex.I) =
      (↑(-(Real.pi * (1 / 2 - (D : ℝ)) * (2 * (D : ℝ) - 1)) +
        Real.pi * (-1 : ℝ) ^ (D + 1) * 0 / 2) * Complex.I) +
        (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Complex
