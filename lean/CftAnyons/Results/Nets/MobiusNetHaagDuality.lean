/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet

/-!
# Haag duality of local Möbius covariant nets

The vacuum need not be unique, and strong additivity or the split property are not used.
-/

@[expose] public section

namespace CftAnyons

/-- **Haag duality on the circle.** In every local Möbius covariant net with positive energy and
cyclic vacuum the algebra of the complementary arc is the commutant of the algebra of the arc.
`module: mobius-net-haag-duality.main` -/
theorem LocalMobiusNet.isHaagDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : LocalMobiusNet H) : A.toCircleNet.IsHaagDual := by
  sorry

end CftAnyons
