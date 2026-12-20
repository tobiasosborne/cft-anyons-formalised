/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TimeTranslate
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The time smearing of an operator -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The time smearing of `B` against `f` under the unitary group of `X`: the bounded operator `W`
with `W ξ = ∫ t, f t • timeTranslate X t B ξ` for every `ξ`, if there is one, and `0` otherwise.
`db: smeared-probe` -/
noncomputable def smearedProbe (X B : H →L[ℂ] H) (f : ℝ → ℂ) : H →L[ℂ] H :=
  open Classical in
  if h : ∃ W : H →L[ℂ] H, ∀ ξ, W ξ = ∫ t, f t • timeTranslate X t B ξ then h.choose else 0

end CftAnyons
