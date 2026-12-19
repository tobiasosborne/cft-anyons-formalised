/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A quadratic bound for the exponential -/

@[expose] public section

open Set

/-- The quadratic Taylor polynomial is an upper bound for the exponential at nonpositive
arguments. -/
theorem Real.exp_neg_le_one_sub_add_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f := fun u : ℝ ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hd (u : ℝ) : HasDerivAt f (-1 + 2 * u / 2 + Real.exp (-u)) u := by
    convert (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
      (((hasDerivAt_id u).pow 2).div_const 2)).sub ((hasDerivAt_id u).neg.exp) using 1
    · rfl
    · simp [id]
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop)
    · exact fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt
    · intro u _
      rw [(hd u).deriv]
      linarith [Real.one_sub_le_exp_neg u]
  have h := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simpa [f, sub_nonneg] using h
