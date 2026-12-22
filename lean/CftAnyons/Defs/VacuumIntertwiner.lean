/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet

/-! # Intertwiners from the vacuum

A bounded operator from the space of a net on the circle intertwines the net with a family of maps
if it does so for the algebra of every proper arc. It need not be an isometry, so that
differences of intertwiners are intertwiners. -/

@[expose] public section

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `S` intertwines the net `A` on its own space with the family `π` of maps.
`db: vacuum-intertwiner` -/
def CircleNet.IsVacuumIntertwiner (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (S : H →L[ℂ] K) : Prop :=
  ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L a

/-- The multiples of the identity intertwine a net with itself. -/
example (A : CircleNet H) (c : ℂ) : A.IsVacuumIntertwiner (fun _ a ↦ a) (c • .id ℂ H) :=
  fun _ _ _ ↦ by ext; simp

end CftAnyons
