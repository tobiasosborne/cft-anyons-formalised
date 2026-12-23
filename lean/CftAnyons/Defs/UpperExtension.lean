/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Families of operators with a contractive extension to the upper half-plane

For a strongly continuous one-parameter unitary group this says that its generator is positive. No
generator is needed to state or to use it. -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The family `T` on the real line is the boundary value of a family of contractions on the closed
upper half-plane whose orbits are continuous there and holomorphic inside.
`db: upper-extension` -/
def HasUpperExtension (T : ℝ → H →L[ℂ] H) : Prop :=
  ∃ S : ℂ → H →L[ℂ] H, (∀ a : ℝ, S a = T a) ∧ (∀ z : ℂ, 0 ≤ z.im → ‖S z‖ ≤ 1) ∧
    ∀ ξ : H, DiffContOnCl ℂ (fun z ↦ S z ξ) {z | 0 < z.im}

end CftAnyons
