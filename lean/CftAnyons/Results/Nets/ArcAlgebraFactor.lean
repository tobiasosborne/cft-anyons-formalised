/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalMobiusNet

/-! # The algebras of arcs are factors

In a local Möbius covariant net whose vacuum is the only invariant vector up to scalars the centre of
the algebra of every arc consists of scalars. -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If the vacuum is the only invariant vector up to scalars, then the algebras of the arcs are
factors. `module: arc-algebra-factor.main` -/
theorem LocalMobiusNet.HasUniqueVacuum.exists_eq_smul_one {A : LocalMobiusNet H}
    (hA : A.HasUniqueVacuum) (I : ProperArc) {z : H →L[ℂ] H} (hz : z ∈ A.algebras I)
    (hz' : z ∈ (A.algebras I).commutant) : ∃ c : ℂ, z = c • 1 := by
  sorry

end CftAnyons
