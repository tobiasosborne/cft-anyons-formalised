/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FourierRealForm

/-!
# Fourier coefficients of real functions

A square integrable function on the circle is real almost everywhere if and only if its Fourier
coefficients satisfy `c (-n) = conj (c n)`.
-/

@[expose] public section

open AddCircle MeasureTheory
open scoped ComplexConjugate

variable {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}

/-- A square integrable function `f` is real almost everywhere if and only if its Fourier
coefficients satisfy `c (-n) = conj (c n)`. -/
theorem MeasureTheory.MemLp.conj_ae_eq_self_iff (hf : MemLp f 2 AddCircle.haarAddCircle) :
    (∀ᵐ t ∂AddCircle.haarAddCircle, conj (f t) = f t) ↔
      ∀ n : ℤ, fourierCoeff f (-n) = conj (fourierCoeff f n) := by
  have hcoeff : (∀ n : ℤ, fourierCoeff f (-n) = conj (fourierCoeff f n)) ↔
      ∀ n : ℤ, fourierCoeff (fun t ↦ conj (f t)) n = fourierCoeff f n := by
    simp only [fourierCoeff_conj]
    exact ⟨fun h n ↦ by rw [h, Complex.conj_conj], fun h n ↦ by rw [← h n, Complex.conj_conj]⟩
  rw [hcoeff]
  exact ⟨fun h ↦ congrFun (fourierCoeff_congr_ae h), fun h ↦ hf.star.ae_eq_of_fourierCoeff_eq hf h⟩
