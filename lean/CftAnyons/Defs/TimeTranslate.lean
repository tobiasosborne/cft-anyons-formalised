/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripUnitary

/-! # Time translates of an operator -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The time translate of `B` by `t` under the heat `X`: conjugation of `B` by the strip
unitary of `X` at time `t`. `db: time-translate` -/
noncomputable def timeTranslate (X : H →L[ℂ] H) (t : ℝ) (B : H →L[ℂ] H) : H →L[ℂ] H :=
  stripUnitary X t ∘L B ∘L stripUnitary X (-t)

end CftAnyons
