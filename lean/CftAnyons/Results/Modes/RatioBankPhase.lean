/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Sea
public import CftAnyons.ForMathlib.ExteriorPowerInner
public import CftAnyons.ForMathlib.ExteriorPowerMap
public import CftAnyons.ForMathlib.ExteriorPowerMinors
public import CftAnyons.Results.Modes.PlaneWaves
public import CftAnyons.Results.Modes.RatioBankRouting
public import CftAnyons.Results.Modes.RatioBankRules
public import CftAnyons.Results.Modes.RatioBankUnitary

import CftAnyons.ForMathlib.ExteriorPowerDet
import CftAnyons.ForMathlib.GridInterval
import CftAnyons.ForMathlib.PermInversions

/-! # The bank of any ratio gives the Neveu–Schwarz and Ramond seas the same phase

For ratio bank data `d` and a twist `α ∈ {1/2, 1}`, the second quantisation of `d.map α`
sends the half-filled sea on the coarse ring, wedged with the filled detail ring `0` in the
site basis, to the half-filled sea on the fine ring times an explicit phase
(`RatioBank.extMap_sea`). The phase is the same at the two twists
(`RatioBank.seaPhase_one_eq_half`), and the same formula holds for excited occupation sets
whose changed labels are routed by the bank (`RatioBank.extMap_excited`).
-/

@[expose] public section

open scoped InnerProductSpace Real

namespace CftAnyons.RatioBank

variable (d : RatioBank)

/-- The numerical facts on ratio bank data used in this file. -/
private theorem basic_facts :
    (0 : ℝ) < d.a ∧ (0 : ℝ) < d.b ∧ (0 : ℝ) < d.shift ∧ (d.a : ℝ) + d.shift = d.b ∧
      (0 : ℝ) < d.width ∧ d.width < d.a ∧ d.width < d.shift ∧ (d.a : ℝ) < d.b := by
  have ha : (0 : ℝ) < d.a := by exact_mod_cast NeZero.pos d.a
  have hb : (0 : ℝ) < d.b := by exact_mod_cast NeZero.pos d.b
  have hD : (0 : ℝ) < d.shift := by exact_mod_cast NeZero.pos d.shift
  have hab : (d.a : ℝ) < d.b := by exact_mod_cast d.a_lt_b
  refine ⟨ha, hb, hD, by rw [d.cast_shift]; linarith, d.width_pos, ?_, ?_, hab⟩
  · have := d.width_lt_a; linarith
  · have := d.width_lt_shift; linarith

/-- The two twists `1/2` and `1` lie in `(0, 1]`. -/
private theorem alpha_facts {α : ℝ} (hα : α = 1 / 2 ∨ α = 1) : 0 < α ∧ α ≤ 1 := by
  rcases hα with rfl | rfl <;> norm_num

/-- Translating a label in `ℤ + α` by an integer stays in `ℤ + α`. -/
private theorem grid_add_int {α x : ℝ} (hx : ∃ k : ℤ, x = k + α) (m : ℤ) :
    ∃ k : ℤ, x + m = k + α := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k + m, by push_cast; ring⟩

/-- The phase at the Ramond twist equals the phase at the Neveu–Schwarz twist.
`module: ratio-bank-phase.one_phase` -/
theorem seaPhase_one_eq_half :
    let c : ℝ → ℂ := fun α ↦ (starRingEnd ℂ)
        (Matrix.det (Matrix.of fun y k : Fin (2 * d.shift) ↦
          planeWave (2 * d.shift) (k : ℕ) ((y : ℕ) : ℤ))) *
      Complex.exp (↑(-(Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1))) * Complex.I) *
      Complex.exp (↑(Real.pi * (-1) ^ (d.shift + 1) * (if α = 1 then (1 : ℝ) else 0) / 2) *
        Complex.I)
    c 1 = c (1 / 2) := by
  intro c
  have hexp : ∀ x y : ℝ, Complex.exp (↑x * Complex.I) * Complex.exp (↑y * Complex.I) =
      Complex.exp (↑(x + y) * Complex.I) := by
    intro x y
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : ∃ n : ℤ,
      -(Real.pi * (1 - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1)) +
          Real.pi * (-1) ^ (d.shift + 1) * 1 / 2 =
        -(Real.pi * (1 / 2 - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1)) +
          Real.pi * (-1) ^ (d.shift + 1) * 0 / 2 + 2 * Real.pi * n := by
    rcases Nat.even_or_odd d.shift with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨-(t : ℤ), ?_⟩
      have hs : ((-1 : ℝ)) ^ (d.shift + 1) = -1 := by
        have hodd : Odd (d.shift + 1) := ⟨t, by omega⟩
        exact hodd.neg_one_pow
      rw [hs]
      have hD : (d.shift : ℝ) = 2 * t := by
        have h2t : d.shift = 2 * t := by omega
        exact_mod_cast h2t
      rw [hD]
      push_cast
      ring
    · refine ⟨-(t : ℤ), ?_⟩
      have hs : ((-1 : ℝ)) ^ (d.shift + 1) = 1 := by
        have heven : Even (d.shift + 1) := ⟨t + 1, by omega⟩
        exact heven.neg_one_pow
      rw [hs]
      have hD : (d.shift : ℝ) = 2 * t + 1 := by exact_mod_cast ht
      rw [hD]
      push_cast
      ring
  obtain ⟨n, hn⟩ := key
  change (starRingEnd ℂ) _ * Complex.exp _ * Complex.exp _ =
    (starRingEnd ℂ) _ * Complex.exp _ * Complex.exp _
  rw [ite_eq_left rfl, ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) = 1)]
  conv_lhs => rw [mul_assoc, hexp]
  conv_rhs => rw [mul_assoc, hexp]
  rw [hn]
  congr 1
  rw [show (↑(-(Real.pi * (1 / 2 - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1)) +
        Real.pi * (-1) ^ (d.shift + 1) * 0 / 2 + 2 * Real.pi * (n : ℝ)) * Complex.I) =
      (↑(-(Real.pi * (1 / 2 - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1)) +
        Real.pi * (-1) ^ (d.shift + 1) * 0 / 2) * Complex.I) +
        (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end CftAnyons.RatioBank
