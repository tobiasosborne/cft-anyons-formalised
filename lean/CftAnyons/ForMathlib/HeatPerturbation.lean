/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HeatContraction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The heats of two nonnegative elements of a C⋆-algebra differ by at most `t ‖a - b‖` -/

@[expose] public section

namespace CStarAlgebra

open NormedSpace Set

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a b : A} {t : ℝ}

/-- **Duhamel estimate** for the heat of nonnegative elements: the norm of
`exp (-t a) - exp (-t b)` is at most `t ‖a - b‖` for `0 ≤ t`. -/
theorem norm_exp_neg_smul_sub_le (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ‖exp (-t • a) - exp (-t • b)‖ ≤ t * ‖a - b‖ := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ exp ((u - t) • a) * exp (-u • b))
      (exp ((s - t) • a) * (a - b) * exp (-s • b)) s := by
    have h₁ := (hasDerivAt_exp_smul_const a (s - t)).scomp s ((hasDerivAt_id s).sub_const t)
    have h₂ := (hasDerivAt_exp_smul_const' b (-s)).scomp s (hasDerivAt_neg s)
    refine (h₁.fun_mul h₂).congr_deriv ?_
    simp only [Function.comp_apply, id_eq, one_smul, neg_smul, mul_neg, sub_eq_add_neg,
      mul_add, add_mul, neg_mul, mul_assoc]
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := ‖a - b‖)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (fun s hs ↦ ?_) t ⟨ht, le_rfl⟩
  · rw [norm_sub_rev]
    simpa [mul_comm t] using h
  · have h₁ : ‖exp ((s - t) • a)‖ ≤ 1 := by
      simpa only [neg_sub] using norm_exp_neg_smul_le_one ha (sub_nonneg.2 hs.2.le)
    calc _ ≤ ‖exp ((s - t) • a)‖ * ‖a - b‖ * ‖exp (-s • b)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖a - b‖ * 1 := by
          gcongr
          exact norm_exp_neg_smul_le_one hb hs.1
      _ = _ := by ring

end CStarAlgebra
