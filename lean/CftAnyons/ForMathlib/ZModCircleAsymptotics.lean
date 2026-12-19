/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ZModAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Limits of cyclic characters at fixed indices -/

@[expose] public section

open Filter
open scoped Topology

/-- Positive natural numbers, viewed as reals, tend to infinity. -/
theorem PNat.tendsto_coe_real_atTop : Tendsto (fun N : ℕ+ ↦ (N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

/-- The limit of the sine at a fixed argument divided by the size of the ring. -/
theorem Real.tendsto_pnat_mul_sin_div (x : ℝ) :
    Tendsto (fun N : ℕ+ ↦ (N : ℝ) * Real.sin (x / N)) atTop (𝓝 x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn (N : ℕ+) : (0 : ℝ) < N := by exact_mod_cast N.pos
  have ha : Tendsto (fun N : ℕ+ ↦ x / (N : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨PNat.tendsto_coe_real_atTop.const_div_atTop x,
      Eventually.of_forall fun N ↦ div_ne_zero hx (hn N).ne'⟩
  have h := (Real.tendsto_sin_div_nhdsNE_zero.comp ha).const_mul x
  refine (by simpa only [mul_one] using h : Tendsto _ _ (𝓝 x)).congr (fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  field_simp [hx, (hn N).ne']

namespace ZMod

local notation "t(" n "," k ")" =>
  (Circle.toUnits.compAddChar (ZMod.toCircle (N := 2 * (n : ℕ)))) (-(k : ZMod (2 * (n : ℕ))))

private theorem coe_unitChar_eq_exp (N : ℕ+) (k : ℤ) :
    (t(N,k) : ℂ) = Complex.exp (Complex.I * ((-(Real.pi * k) / (N : ℝ) : ℝ) : ℂ)) := by
  change ZMod.stdAddChar (N := 2 * (N : ℕ)) (-(k : ZMod (2 * (N : ℕ)))) = _
  rw [← Int.cast_neg, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The cyclic character at a fixed integer tends to one. -/
theorem tendsto_coe_unitChar (k : ℤ) :
    Tendsto (fun N : ℕ+ ↦ (t(N,k) : ℂ)) atTop (𝓝 1) := by
  simp_rw [coe_unitChar_eq_exp]
  have h := (Complex.continuous_ofReal.tendsto 0).comp
    (PNat.tendsto_coe_real_atTop.const_div_atTop (-(Real.pi * k)))
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Function.comp_def] using
    (Complex.continuous_exp.tendsto _).comp (h.const_mul Complex.I)

/-- The scaled distance of the cyclic character from one tends to the absolute angle. -/
theorem tendsto_mul_norm_one_sub_unitChar (k : ℤ) :
    Tendsto (fun N : ℕ+ ↦ (N : ℝ) * ‖1 - (t(N,k) : ℂ)‖) atTop (𝓝 |Real.pi * k|) := by
  have h := ((Real.tendsto_pnat_mul_sin_div (-(Real.pi * k) / 2)).abs).const_mul 2
  have he : 2 * |-(Real.pi * (k : ℝ)) / 2| = |Real.pi * (k : ℝ)| := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [he] at h
  refine h.congr (fun N ↦ ?_)
  have hN : (0 : ℝ) ≤ N := by positivity
  rw [coe_unitChar_eq_exp, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [abs_mul, abs_of_nonneg hN, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show -(Real.pi * (k : ℝ)) / (N : ℝ) / 2 = -(Real.pi * k) / 2 / N by ring]
  ring

end ZMod
