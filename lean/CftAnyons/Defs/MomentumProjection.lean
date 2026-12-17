/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Momentum projections of a rotation -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The average `(1 / M) ∑ exp (-2πi s l / M) U ^ l` over `0 ≤ l < M`. It projects onto the
eigenspace of `U` with eigenvalue `exp (2πi s / M)` when `U` is unitary and
`U ^ M = exp (2πi s)`.
`db: momentum-projection` -/
noncomputable def momentumProj (U : H →L[ℂ] H) (M : ℕ) (s : ℝ) : H →L[ℂ] H :=
  (M : ℂ)⁻¹ • ∑ l ∈ Finset.range M, Complex.exp (-2 * Real.pi * Complex.I * s * l / M) • U ^ l

/-- The momentum projection is the average of the powers of the normalised rotation
`exp (-2πi s / M) U`. `db: momentum-projection` -/
theorem momentumProj_eq_sum_pow (U : H →L[ℂ] H) (M : ℕ) (s : ℝ) :
    momentumProj U M s = (M : ℂ)⁻¹ •
      ∑ l ∈ Finset.range M, (Complex.exp (-(2 * Real.pi * Complex.I * s / M)) • U) ^ l := by
  refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [smul_pow, ← Complex.exp_nat_mul]
  congr 2
  ring

/-- An operator that commutes with the rotation commutes with its momentum projections.
`db: momentum-projection` -/
theorem _root_.Commute.momentumProj_right {T U : H →L[ℂ] H} (h : Commute T U) (M : ℕ) (s : ℝ) :
    Commute T (momentumProj U M s) :=
  (Commute.sum_right _ _ _ fun l _ ↦ (h.pow_right l).smul_right _).smul_right _

end CftAnyons
