/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DisjointRepresentations
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.Results.Fermion.EvenIndexFour
import CftAnyons.Results.Fermion.MajoranaSplit
import CftAnyons.Results.Fermion.MajoranaTwoInterval
import CftAnyons.Results.Nets.DisjointEndomorphismBound
import CftAnyons.Results.Nets.ExpectationBasis
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.MajoranaCompletelyRational
import CftAnyons.Results.Nets.MajoranaDuality
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SplitArcAlgebras
import CftAnyons.Results.Nets.SplitRotation
import CftAnyons.Results.Nets.TwoIntervalGrowth

/-!
# The best constant for two arcs of the even part of the real free fermion

For any two bounded arcs with disjoint closures the dual algebra has exactly one normal conditional
expectation `E` onto the algebra of the two arcs, and `1/4` is the best constant `t` in the bound
`t x ≤ E x`. So the two-interval index is four in the sense of the Pimsner-Popa bound, the sense in
which this library defines finite index. That the inverse of the best constant is the index of
Jones, Kosaki and Longo is a theorem of the literature on infinite factors. It is not claimed.
-/

@[expose] public section

open Set

universe u

namespace CftAnyons

variable {F H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {A : CircleNet H}

/-- For two bounded arcs with disjoint closures there is only one normal conditional expectation of
the dual algebra onto the algebra of the two arcs. `module: majorana-index-four.unique` -/
theorem eqOn_expectation_twoArcDual_majorana (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E E' : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E)
    (hE' : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E') :
    EqOn E E' (A.twoArcDual I₁ I₂) := by
  sorry

/-- **The best constant is one quarter.** For any two bounded arcs with disjoint closures `1/4` is the
best constant `t` such that a normal conditional expectation `E` of the dual algebra onto the
algebra of the two arcs satisfies `t x ≤ E x` for all `x ≥ 0`. `module: majorana-index-four.best` -/
theorem isGreatest_inv_four_majorana (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    IsGreatest {t : ℝ | ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E ∧
        ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → t • x ≤ E x} 4⁻¹ := by
  sorry

/-- At most four transportable endomorphisms of the even part of the real free fermion are pairwise
disjoint. This is a bound, and that there are four is not claimed.
`module: majorana-index-four.card` -/
theorem finite_and_card_le_four_majorana (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {ι : Type*} {ρ : ι → (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : ∀ i, A.IsTransportable (ρ i))
    (hd : Pairwise fun i j ↦ A.AreDisjoint (ρ i) (ρ j)) : Finite ι ∧ Nat.card ι ≤ 4 := by
  sorry

/-- Every bounded arc carries a transportable endomorphism that is localised in it and disjoint from
the identity. It is a copy of the odd part. `module: majorana-index-four.odd` -/
theorem exists_areDisjoint_id_majorana (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {I : ProperArc} (hI : I.IsBounded) :
    ∃ ρ : (H →L[ℂ] H) → (H →L[ℂ] H), A.IsLocalisedIn ρ I ∧ A.IsTransportable ρ ∧
      A.AreDisjoint id ρ := by
  sorry

end CftAnyons
