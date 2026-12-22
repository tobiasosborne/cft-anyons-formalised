/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Defs.NaturalFamily

/-! # Families of punctures with given spins -/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing

namespace CategoryTheory.Center

/-- Punctures for sectors with given spins: simple, pairwise not isomorphic, and the twist of the
puncture `ζ s` is `e^{2πi spin s}`, the full turn of the sector. The net, fusion and braiding do not
occur. The twist is the full turn of the ring, stated by the inverse twist of the library as
`θ • inverseTwist = 1`; that it is the ribbon twist is not proved in the library.
D6 of `briefs/l68.md`. `db: twist-matching` -/
structure IsTwistMatching {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] {ι : Type*} (ζ : ι → Puncture C) (spin : ι → ℝ) :
    Prop where
  /-- The punctures are simple: their endomorphisms are scalars, and they are not zero. -/
  simple : ∀ s, ∀ h : (ζ s).obj.obj ⟶ (ζ s).obj.obj, ∃ c : ℂ, h.f = c • 𝟙 (ζ s).obj.obj.1
  ne_zero : ∀ s, 𝟙 (ζ s).obj.obj.1 ≠ 0
  /-- Different members have no morphisms between them. -/
  disjoint : ∀ s t, s ≠ t → ∀ h : (ζ s).obj.obj ⟶ (ζ t).obj.obj, h.f = 0
  twist : ∀ s, Complex.exp (2 * Real.pi * spin s * Complex.I) •
    inverseTwist (ζ s).obj.obj (ζ s).dual = 𝟙 (ζ s).obj.obj.1

end CategoryTheory.Center
