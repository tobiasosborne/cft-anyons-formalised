/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.TypeIFactor

/-! # The split property of a net on the circle -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The split property: between the algebras of two compactly nested arcs lies a type I factor.
`db: split-property` -/
def CircleNet.HasSplitProperty (A : CircleNet H) : Prop :=
  ∀ J I : ProperArc, J.CompactlyInside I →
    ∃ F : VonNeumannAlgebra H, IsTypeIFactor F ∧ A.algebras J ≤ F ∧ F ≤ A.algebras I

/-- The trivial net has the split property. `db: split-property` -/
theorem trivialCircleNet_hasSplitProperty : trivialCircleNet.HasSplitProperty := fun J I h ↦
  ⟨trivialCircleNet.algebras J, isTypeIFactor_of_forall_scalar fun T _ ↦ ⟨T 1, by ext; simp⟩,
    le_rfl, trivialCircleNet.algebras.monotone (subset_closure.trans h)⟩

end CftAnyons
