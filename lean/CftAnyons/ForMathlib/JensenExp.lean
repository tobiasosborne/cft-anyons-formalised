/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp

import CftAnyons.ForMathlib.LoewnerForm
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # Jensen's inequality for the exponential of a self-adjoint operator -/

@[expose] public section

open NormedSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Jensen's inequality for the exponential: `exp ⟪v, A v⟫ ≤ ⟪v, exp A v⟫` for a self-adjoint
`A` and a unit vector `v`. -/
theorem re_inner_exp_ge (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    {v : H} (hv : ‖v‖ = 1) :
    Real.exp (⟪v, A v⟫_ℂ).re ≤ (⟪v, exp A v⟫_ℂ).re := by
  let a := (⟪v, A v⟫_ℂ).re
  have ht : cfc (fun x : ℝ ↦ Real.exp a * (x + (1 - a))) A =
      Real.exp a • (A + (1 - a) • 1) := by
    rw [cfc_const_mul (Real.exp a) (fun x ↦ x + (1 - a)) A (by fun_prop)]
    change Real.exp a • cfc (fun x ↦ id x + (1 - a)) A = _
    rw [cfc_add_const (1 - a) id A continuousOn_id hA, cfc_id ℝ A hA,
      Algebra.algebraMap_eq_smul_one]
  have h : Real.exp a • (A + (1 - a) • 1) ≤ exp A := by
    rw [← CFC.real_exp_eq_normedSpace_exp hA, ← ht]
    refine cfc_mono (fun x _ ↦ ?_) (by fun_prop) (by fun_prop)
    have hx : Real.exp x = Real.exp a * Real.exp (x - a) := by rw [← Real.exp_add]; congr 1; ring
    rw [hx]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x - a)]) (by positivity)
  have he : (⟪v, (Real.exp a • (A + (1 - a) • 1)) v⟫_ℂ).re ≤ (⟪v, exp A v⟫_ℂ).re := by
    change RCLike.re ⟪v, _⟫_ℂ ≤ RCLike.re ⟪v, _⟫_ℂ
    simpa only [sub_apply, inner_sub_right, map_sub, sub_nonneg] using
      (le_def.mp h).re_inner_nonneg_right v
  have hinner : (⟪v, (Real.exp a • (A + (1 - a) • 1)) v⟫_ℂ).re = Real.exp a := by
    refine (re_inner_real_smul_apply _ _ v).trans ?_
    rw [add_apply, inner_add_right, map_add, re_inner_real_smul_one_apply, hv]
    change Real.exp a * (a + (1 - a) * 1 ^ 2) = _
    ring
  exact hinner.symm.trans_le he

end ContinuousLinearMap
