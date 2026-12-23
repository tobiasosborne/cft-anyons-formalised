/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SplitProperty
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The vacuum functional on two separated algebras as a pairing of two vectors -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For an arc `J` compactly inside an arc `I` the vacuum expectation of `a b`, `a` in the algebra
of `J` and `b` in the commutant of the algebra of `I`, is given by two square-integrable functions
with values in `H ⊗̂ H`, on which `a ⊗ b` acts pointwise. `module: vacuum-pairing.main` -/
theorem LocalMobiusNet.exists_vacuum_pairing (A : LocalMobiusNet H)
    (hh : HasTraceClassRotationHeat A.U) {J I : ProperArc} (hJI : J.CompactlyInside I) :
    ∃ (μ : Measure (ℝ × ℕ)) (χ₁ χ₂ : Lp (H ⊗̂ H) 2 μ),
      ∀ a ∈ A.algebras J, ∀ b ∈ (A.algebras I).commutant,
        inner ℂ A.vacuum (a (b A.vacuum)) =
          inner ℂ χ₁ ((HilbertTensor.map a b).compLpL 2 μ χ₂) +
            inner ℂ χ₂ ((HilbertTensor.map a b).compLpL 2 μ χ₁) := by
  sorry

end CftAnyons
