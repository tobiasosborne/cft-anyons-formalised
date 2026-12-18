/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Subadditivity of the power `t ↦ t ^ p` for `0 < p ≤ 1` -/

@[expose] public section

namespace Real

/-- For `0 < p ≤ 1` and nonnegative `t` and `w`, one has
`(t + w) ^ p ≤ t ^ p + w ^ p`. -/
theorem add_rpow_le_add_rpow_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) : (t + w) ^ p ≤ t ^ p + w ^ p := by
  by_cases hs : t + w = 0
  · have ht0 : t = 0 := by linarith
    have hw0 : w = 0 := by linarith
    simp [ht0, hw0, Real.zero_rpow hp0.ne']
  · have hspos : 0 < t + w := lt_of_le_of_ne (add_nonneg ht hw) (Ne.symm hs)
    have hle : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r ≤ r ^ p := by
      intro r hr0 hr1
      rcases eq_or_lt_of_le hr0 with rfl | hrpos
      · simp [Real.zero_rpow hp0.ne']
      · calc r = r ^ (1 : ℝ) := by simp
          _ ≤ r ^ p := Real.rpow_le_rpow_of_exponent_ge hrpos hr1 hp1
    have ht1 : t / (t + w) ≤ 1 := by
      rw [div_le_one hspos]
      linarith
    have hw1 : w / (t + w) ≤ 1 := by
      rw [div_le_one hspos]
      linarith
    have hsum : (1 : ℝ) ≤ (t / (t + w)) ^ p + (w / (t + w)) ^ p := by
      have h1 := hle _ (div_nonneg ht hspos.le) ht1
      have h2 := hle _ (div_nonneg hw hspos.le) hw1
      have he : t / (t + w) + w / (t + w) = 1 := by field_simp
      linarith
    rw [Real.div_rpow ht hspos.le, Real.div_rpow hw hspos.le] at hsum
    have hsp : 0 < (t + w) ^ p := Real.rpow_pos_of_pos hspos p
    have hdiv : (1 : ℝ) ≤ (t ^ p + w ^ p) / (t + w) ^ p := by
      rw [add_div]
      exact hsum
    have hle' := (le_div_iff₀ hsp).mp hdiv
    simpa using hle'

/-- If `exp c ≤ A₀`, `0 < c`, `0 ≤ p` and `|Δ| ≤ 1`, then
`1 ≤ A₀ * exp (-c * |Δ| ^ p)`. -/
theorem one_le_mul_exp_neg_mul_rpow_of_abs_le_one {A₀ c p Δ : ℝ} (hc : 0 < c)
    (hA₀ : Real.exp c ≤ A₀) (hp : 0 ≤ p) (hΔ : |Δ| ≤ 1) :
    (1 : ℝ) ≤ A₀ * Real.exp (-c * |Δ| ^ p) := by
  have hpow : |Δ| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg _) hΔ hp
  have hmul : c * |Δ| ^ p ≤ c := by
    have h := mul_le_mul_of_nonneg_left hpow hc.le
    simpa using h
  calc (1 : ℝ) = Real.exp c * Real.exp (-c) := by
        rw [← Real.exp_add]
        simp
    _ ≤ A₀ * Real.exp (-c * |Δ| ^ p) :=
        mul_le_mul hA₀ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
          (le_trans (Real.exp_pos c).le hA₀)

/-- Monotonicity of `w ↦ exp (-κ * w ^ p)` in the scaled form: if
`L * |Δ| ≤ w` and `c = κ * L ^ p`, then `exp (-κ * w ^ p) ≤ exp (-c * |Δ| ^ p)`. -/
theorem exp_neg_mul_rpow_le_of_le {κ L c p w Δ : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hp : 0 ≤ p) (hc : c = κ * L ^ p) (hw : L * |Δ| ≤ w) :
    Real.exp (-κ * w ^ p) ≤ Real.exp (-c * |Δ| ^ p) := by
  have h1 : (L * |Δ|) ^ p ≤ w ^ p :=
    Real.rpow_le_rpow (by positivity) hw hp
  have h2 : κ * (L * |Δ|) ^ p ≤ κ * w ^ p :=
    mul_le_mul_of_nonneg_left h1 hκ
  rw [Real.mul_rpow hL (abs_nonneg _)] at h2
  apply Real.exp_le_exp.mpr
  have he : κ * (L ^ p * |Δ| ^ p) = c * |Δ| ^ p := by
    rw [hc]
    ring
  linarith [h2, he]

end Real
