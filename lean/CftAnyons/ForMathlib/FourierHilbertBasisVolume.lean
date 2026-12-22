/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FourierRealForm

/-! # The Fourier basis of the circle of length one, for the volume -/

@[expose] public section

open MeasureTheory

/-- On the circle of length one the characters are a Hilbert basis of the space of square integrable
functions for the volume, and the coordinates are the Fourier coefficients. -/
theorem AddCircle.exists_hilbertBasis_ae_eq_fourier :
    ∃ b : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))),
      (∀ f n, b.repr f n = fourierCoeff f n) ∧ ∀ n, b n =ᵐ[volume] fourier n := by
  rw [volume_eq_haarAddCircle_one]
  refine ⟨fourierBasis, fourierBasis_repr, fun n ↦ ?_⟩
  rw [coe_fourierBasis]
  exact coeFn_fourierLp 2 n
