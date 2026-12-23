/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.TwoCopyTransition

/-! # A finite-dimensional space of charges at one point is trivial -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `J₁` and `J₂` be the two parts of the complement of the arc `I` without the point `p`. A
finite-dimensional space of operators that commute with the algebras of `J₁` and `J₂`, and that is
preserved by the unitaries which commute with the algebra of `I` and preserve those of `J₁` and
`J₂`, lies in the algebra of `I`. `module: point-charge-trivial.main` -/
theorem LocalMobiusNet.mem_algebras_of_finiteDimensional {A : LocalMobiusNet H}
    (hA : A.IsDiffeomorphismCovariant) (hHaag : A.toCircleNet.IsHaagDual)
    (hs : A.toCircleNet.HasSpatialSplit) (hi : A.toCircleNet.HasFiniteIndexPair)
    {I J₁ J₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I.compl)
    (hJ : (I.compl : Set (OnePoint ℝ)) \ {p} = (J₁ : Set (OnePoint ℝ)) ∪ J₂)
    (T : Submodule ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ T]
    (hT : ∀ x ∈ T, x ∈ (A.algebras J₁).commutant ∧ x ∈ (A.algebras J₂).commutant)
    (hinv : ∀ u : unitary (H →L[ℂ] H), (u : H →L[ℂ] H) ∈ (A.algebras I).commutant →
      (∀ K ∈ ({J₁, J₂} : Set ProperArc),
        (fun x : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) ''
          (A.algebras K : Set (H →L[ℂ] H)) = A.algebras K) →
      ∀ x ∈ T, (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H) ∈ T)
    {x : H →L[ℂ] H} (hx : x ∈ T) : x ∈ A.algebras I := by
  sorry

end CftAnyons
