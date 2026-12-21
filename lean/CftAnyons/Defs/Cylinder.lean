/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Double cones and spacelike separation on the cylinder cover -/

@[expose] public section

open Set

noncomputable section

namespace CftAnyons

/-- The deck transformation `δ^k (a_R, a_L) = (a_R - 2πk, a_L + 2πk)` of the cover `ℝ² → E`.
`db: cylinder-deck` -/
def cylinderDeck (k : ℤ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 - 2 * Real.pi * k, x.2 + 2 * Real.pi * k)

/-- The preimage in the cover of the image in `E` of a set `P ⊆ ℝ²`: the union of its deck
translates. For a box with both sides in `(0, 2π)` this is the lifted double cone.
`db: cylinder-double-cone` -/
def cylinderLift (P : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ k : ℤ, cylinderDeck k '' P

/-- The lifted time-zero diamond `(-β, -α) × (α, β)` of the lifted arc `(α, β)`.
`db: time-zero-diamond` -/
def timeZeroDiamond (α β : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-β) (-α) ×ˢ Ioo α β

/-- The causal complement on the cover: the interior of the set of points spacelike to every point
of `S`. For a deck-invariant `S` this is the preimage of the causal complement in `E`.
`db: cylinder-causal-complement` -/
def cylinderCausalCompl (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  interior {b | ∀ x ∈ S, (b.1 - x.1) * (b.2 - x.2) < 0}

/-- Composing deck transformations adds their indices. `db: cylinder-deck` -/
theorem cylinderDeck_add (k l : ℤ) :
    cylinderDeck (k + l) = cylinderDeck k ∘ cylinderDeck l := by
  funext x
  apply Prod.ext <;> simp [cylinderDeck] <;> ring

/-- The deck transformation of index zero is the identity. `db: cylinder-deck` -/
@[simp] theorem cylinderDeck_zero : cylinderDeck 0 = id := by
  funext x
  simp [cylinderDeck]

/-- The union of deck translates is invariant under every deck transformation.
`db: cylinder-double-cone` -/
theorem cylinderDeck_image_cylinderLift (k : ℤ) (P : Set (ℝ × ℝ)) :
    cylinderDeck k '' cylinderLift P = cylinderLift P := by
  simp only [cylinderLift, image_iUnion, ← image_comp, ← cylinderDeck_add]
  exact (Equiv.addLeft k).surjective.iUnion_comp (fun j ↦ cylinderDeck j '' P)

end CftAnyons
