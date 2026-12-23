/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalMobiusNet

/-! # The Reeh-Schlieder theorem for local Möbius covariant nets -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The Reeh-Schlieder theorem.** The vacuum of a local Möbius covariant net is cyclic for the
algebra of every arc. `module: reeh-schlieder.main` -/
theorem LocalMobiusNet.dense_algebras_vacuum (A : LocalMobiusNet H) (I : ProperArc) :
    Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))) := by
  sorry

end CftAnyons
