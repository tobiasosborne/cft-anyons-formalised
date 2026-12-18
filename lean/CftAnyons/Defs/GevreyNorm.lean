/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The Gevrey norm -/

@[expose] public section

open scoped ENNReal

namespace CftAnyons

/-- The Gevrey norm of a function `f : ℝ → ℂ` on a set `J`, with Gevrey exponent
`s` and radius `R`: the sum over `n` of `R ^ n / (n!) ^ s` times the supremum
of `|f⁽ⁿ⁾|` on `J`, in `ℝ≥0∞`. It is total, defined for all real `s` and `R`.
`db: gevrey-norm` -/
noncomputable def gevreyNorm (s R : ℝ) (J : Set ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
    ⨆ x ∈ J, ‖iteratedDeriv n f x‖ₑ

end CftAnyons
