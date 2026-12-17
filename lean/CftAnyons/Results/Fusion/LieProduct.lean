/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
import CftAnyons.ForMathlib.TendstoPowExp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The Lie product formula for finitely many terms

The ordered product `exp (h • X₁) ⋯ exp (h • Xₚ)` has derivative `X₁ + ⋯ + Xₚ` at `h = 0`, and
powers of `1 + S / q + o(1 / q)` converge to `exp S`.
-/

@[expose] public section

open Filter NormedSpace Topology

namespace CftAnyons

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem hasDerivAt_listProd_exp (l : List A) :
    HasDerivAt (fun h : ℂ ↦ (l.map fun x ↦ exp (h • x)).prod) l.sum 0 := by
  induction l with
  | nil => simpa using hasDerivAt_const (0 : ℂ) (1 : A)
  | cons x l ih =>
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℂ) x (0 : ℂ)).mul ih
    simpa [Function.comp_def, Pi.mul_def] using h

/-- The Lie product formula: the `q`-th power of `exp (X₁ / q) ⋯ exp (Xₚ / q)` converges to the
exponential of the sum, in every complete normed algebra.
`module: lie-product.tendsto` -/
theorem tendsto_listProd_exp_pow {p : ℕ} (X : Fin p → A) :
    Tendsto (fun q : ℕ ↦ (List.ofFn fun r ↦ exp ((q : ℂ)⁻¹ • X r)).prod ^ q) atTop
      (𝓝 (exp (∑ r, X r))) := by
  refine tendsto_pow_exp_of_tendsto_smul_sub_one (𝕂 := ℂ) ?_
  have hinv : Tendsto (fun q : ℕ ↦ (q : ℂ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat, by
      filter_upwards [eventually_ne_atTop 0] with q hq
      simpa using hq⟩
  have h := (hasDerivAt_listProd_exp (List.ofFn X)).tendsto_slope_zero.comp hinv
  simpa [Function.comp_def, List.map_ofFn, List.sum_ofFn] using h

end CftAnyons
