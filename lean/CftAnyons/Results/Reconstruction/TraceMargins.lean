/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Margins for ratios of traces with a common bulk factor

Module `trace-margins`. The numbers `Zp`, `Zm`, `ZR` stand for the partition sums of an interacting
chain in three sectors at one temperature, and `Yp`, `Ym`, `YR` for those of the free chain. The
primed numbers are the same at twice the parameter. If `Zp + Zm`, `Zp - Zm` and `ZR` agree with
their free values up to a common bulk factor `exp β` and an error factor between `exp (-c)` and
`exp c`, and the primed ones with the bulk factor `exp (2 * β)`, then the bulk factor cancels in the
purity `Zp' / Zp ^ 2` and in the sector ratios, and these are close to the free ones.

## Main results

* `CftAnyons.mul_exp_le_of_abs_log_div_sub_le`: from a bound on the logarithm of a ratio to
  two-sided multiplicative bounds.
* `CftAnyons.trace_ratio_margins`: the purity and the sector ratios with explicit margins.
-/

@[expose] public section

namespace CftAnyons

/-- If `log (F / F₀)` is within `c` of `β`, then `F` lies between `F₀ * exp (β - c)` and
`F₀ * exp (β + c)`. `module: trace-margins.of_log` -/
theorem mul_exp_le_of_abs_log_div_sub_le (F F₀ β c : ℝ) (hF : 0 < F) (hF₀ : 0 < F₀)
    (h : |Real.log (F / F₀) - β| ≤ c) :
    F₀ * Real.exp (β - c) ≤ F ∧ F ≤ F₀ * Real.exp (β + c) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have hpos : 0 < F / F₀ := div_pos hF hF₀
  constructor
  · rw [← le_div_iff₀' hF₀, ← Real.le_log_iff_exp_le hpos]
    linarith
  · rw [← div_le_iff₀' hF₀, ← Real.log_le_iff_le_exp hpos]
    linarith

/-- If the sum and the difference of `Zp` and `Zm` lie between `B * p` and `B * q` times the sum and
the difference of `Yp` and `Ym`, then `Zp` lies between `B * p` and `B * q` times `Yp`. -/
private theorem plus_bounds {Zp Zm Yp Ym B p q : ℝ}
    (hA : (Yp + Ym) * (B * p) ≤ Zp + Zm ∧ Zp + Zm ≤ (Yp + Ym) * (B * q))
    (hP : (Yp - Ym) * (B * p) ≤ Zp - Zm ∧ Zp - Zm ≤ (Yp - Ym) * (B * q)) :
    B * p * Yp ≤ Zp ∧ Zp ≤ B * q * Yp :=
  ⟨by linarith [hA.1, hP.1], by linarith [hA.2, hP.2]⟩

/-- Three traces that agree with their free values up to a common bulk factor and an error factor
between `exp (-c)` and `exp c`, at one temperature and at its double, give a purity and sector
ratios close to the free ones. `module: trace-margins.ratios` -/
theorem trace_ratio_margins (Zp Zm ZR Zp' Zm' ZR' Yp Ym YR Yp' Ym' YR' β c : ℝ)
    (hYm : 0 ≤ Ym) (hYmp : Ym ≤ Yp) (hYp : 0 < Yp) (hYR : 0 ≤ YR)
    (hYm' : 0 ≤ Ym') (hYp' : 0 < Yp') (hYR' : 0 ≤ YR')
    (hA : (Yp + Ym) * Real.exp (β - c) ≤ Zp + Zm ∧ Zp + Zm ≤ (Yp + Ym) * Real.exp (β + c))
    (hP : (Yp - Ym) * Real.exp (β - c) ≤ Zp - Zm ∧ Zp - Zm ≤ (Yp - Ym) * Real.exp (β + c))
    (hR : YR * Real.exp (β - c) ≤ ZR ∧ ZR ≤ YR * Real.exp (β + c))
    (hA' : (Yp' + Ym') * Real.exp (2 * β - c) ≤ Zp' + Zm' ∧
      Zp' + Zm' ≤ (Yp' + Ym') * Real.exp (2 * β + c))
    (hP' : (Yp' - Ym') * Real.exp (2 * β - c) ≤ Zp' - Zm' ∧
      Zp' - Zm' ≤ (Yp' - Ym') * Real.exp (2 * β + c))
    (hR' : YR' * Real.exp (2 * β - c) ≤ ZR' ∧ ZR' ≤ YR' * Real.exp (2 * β + c)) :
    0 < Zp ∧ 0 < Zp' ∧
      Real.exp (-(3 * c)) * (Yp' / Yp ^ 2) ≤ Zp' / Zp ^ 2 ∧
      Zm / Zp ≤ Real.exp c * (Ym / Yp + (Real.exp c - 1)) ∧
      ZR / Zp ≤ Real.exp (2 * c) * (YR / Yp) ∧
      Real.exp (-(2 * c)) * (YR' / Yp') ≤ ZR' / Zp' ∧
      ((Real.exp c - 1) * Yp' ≤ Ym' →
        Real.exp (-c) * (Ym' / Yp' - (Real.exp c - 1)) ≤ Zm' / Zp') := by
  have e₂ : Real.exp (2 * c) = Real.exp c ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e₃ : Real.exp (3 * c) = Real.exp c ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have e₂' : Real.exp (2 * β) = Real.exp β ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [sub_eq_add_neg β c, Real.exp_add, Real.exp_add, Real.exp_neg] at hA hP hR
  rw [sub_eq_add_neg (2 * β) c, Real.exp_add, Real.exp_add, Real.exp_neg, e₂'] at hA' hP' hR'
  rw [Real.exp_neg, Real.exp_neg, Real.exp_neg, e₂, e₃]
  have hb : 0 < Real.exp β := Real.exp_pos β
  have hq : 0 < Real.exp c := Real.exp_pos c
  generalize Real.exp β = b at *
  generalize Real.exp c = q at *
  clear e₂ e₃ e₂'
  obtain ⟨p, hp⟩ : ∃ p, p = q⁻¹ := ⟨_, rfl⟩
  have hp₀ : 0 < p := hp ▸ inv_pos.2 hq
  have hpq : p * q = 1 := by rw [hp, inv_mul_cancel₀ hq.ne']
  rw [← hp] at hA hP hR hA' hP' hR'
  have hpq₂ : 0 ≤ p + q - 2 := by
    have : 0 ≤ p * (q - 1) ^ 2 := by positivity
    linear_combination this + (q - 2) * hpq
  -- the plus sectors
  obtain ⟨hl, hu⟩ := plus_bounds hA hP
  obtain ⟨hl', hu'⟩ := plus_bounds hA' hP'
  have hL : 0 < b * p * Yp := by positivity
  have hZ : 0 < Zp := hL.trans_le hl
  have hZ' : 0 < Zp' := lt_of_lt_of_le (by positivity) hl'
  have hq₁ : 1 ≤ q := by
    have h : b * Yp * p ≤ b * Yp * q := by linarith
    have h' : p ≤ q := le_of_mul_le_mul_left h (by positivity)
    nlinarith
  -- the minus sectors
  have hm : Zm ≤ b * (Ym + (q - 1) * Yp) := by
    have h : 0 ≤ b * ((Yp - Ym) * (p + q - 2)) :=
      mul_nonneg hb.le (mul_nonneg (sub_nonneg.2 hYmp) hpq₂)
    linarith [hA.2, hP.1]
  have hm' : b ^ 2 * (Ym' - (q - 1) * Yp') ≤ Zm' := by
    have h : 0 ≤ b ^ 2 * ((Yp' + Ym') * (p + q - 2)) := by positivity
    linarith [hA'.1, hP'.2]
  refine ⟨hZ, hZ', ?_, ?_, ?_, ?_, fun hv ↦ ?_⟩
  · calc (q ^ 3)⁻¹ * (Yp' / Yp ^ 2) = b ^ 2 * p * Yp' / (b * q * Yp) ^ 2 := by
          rw [hp]; field_simp
      _ ≤ Zp' / Zp ^ 2 := div_le_div₀ hZ'.le hl' (by positivity) (by gcongr)
  · calc Zm / Zp ≤ b * (Ym + (q - 1) * Yp) / (b * p * Yp) :=
          div_le_div₀ (mul_nonneg hb.le
            (add_nonneg hYm (mul_nonneg (sub_nonneg.2 hq₁) hYp.le))) hm hL hl
      _ = q * (Ym / Yp + (q - 1)) := by rw [hp]; field_simp
  · calc ZR / Zp ≤ YR * (b * q) / (b * p * Yp) := div_le_div₀ (by positivity) hR.2 hL hl
      _ = q ^ 2 * (YR / Yp) := by rw [hp]; field_simp
  · calc (q ^ 2)⁻¹ * (YR' / Yp') = YR' * (b ^ 2 * p) / (b ^ 2 * q * Yp') := by
          rw [hp]; field_simp
      _ ≤ ZR' / Zp' := div_le_div₀ (le_trans (by positivity) hR'.1) hR'.1 hZ' hu'
  · have hx : 0 ≤ b ^ 2 * (Ym' - (q - 1) * Yp') := mul_nonneg (by positivity) (sub_nonneg.2 hv)
    calc q⁻¹ * (Ym' / Yp' - (q - 1)) = b ^ 2 * (Ym' - (q - 1) * Yp') / (b ^ 2 * q * Yp') := by
          field_simp
      _ ≤ Zm' / Zp' := div_le_div₀ (hx.trans hm') hm' hZ' hu'

end CftAnyons
