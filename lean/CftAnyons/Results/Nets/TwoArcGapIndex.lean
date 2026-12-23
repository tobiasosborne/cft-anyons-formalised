/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet

/-! # Finite index of two arcs in the commutant of the two gaps -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- In a diffeomorphism covariant net with finite index for one pair of arcs, the algebra of any two
arcs with disjoint closures has finite index in the commutant of the algebra of the two gaps between
them. The gaps `K₁` and `K₂` are full arcs of the circle. `module: two-arc-gap-index.main` -/
theorem LocalMobiusNet.IsDiffeomorphismCovariant.hasFiniteIndex_gaps {A : LocalMobiusNet H}
    (hA : A.IsDiffeomorphismCovariant) (hi : A.toCircleNet.HasFiniteIndexPair)
    {I₁ I₂ K₁ K₂ : ProperArc}
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (hK : (K₁ ∪ K₂ : Set (OnePoint ℝ)) =
      (closure (I₁ : Set (OnePoint ℝ)) ∪ closure (I₂ : Set (OnePoint ℝ)))ᶜ) :
    HasFiniteIndex (A.toCircleNet.twoArcAlgebra I₁ I₂)
      (A.toCircleNet.twoArcAlgebra K₁ K₂).commutant := by
  sorry

end CftAnyons
