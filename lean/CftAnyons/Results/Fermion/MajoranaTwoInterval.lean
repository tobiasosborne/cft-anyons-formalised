/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.StandardSubspaceNonzero
import CftAnyons.Results.Nets.LocalisedEvenIndex
import CftAnyons.Results.Nets.MajoranaMultiplet
import CftAnyons.Results.Nets.SpinorMobius
import CftAnyons.Results.Nets.SplitRotation

/-!
# The even part of the real free fermion has finite two-interval index

The localised one-particle vectors of the real fermion form a fermionic standard localisation, the
Möbius maps act on it by unitaries, and there are real rotations that separate two arcs. So the
expectation of two arcs for the even algebras of such a localisation applies, with the constant
`1/4`. The constant is a bound. No value of an index is claimed.

## Main results

- `CftAnyons.exists_isNormalExpectation_twoArcDual`: the expectation and its bound.
- `CftAnyons.hasFiniteTwoIntervalIndex_of_evenAlgebra_majoranaSpace`: the finite index.
-/

@[expose] public section

namespace CftAnyons

/-- **The expectation of two arcs**: for a circle net whose arc algebras are the even algebras of
the localised one-particle vectors, the dual algebra of two bounded arcs with disjoint closures has
a normal conditional expectation onto the algebra of the two arcs, with the bound `1/4`.
`module: majorana-two-interval.bound` -/
theorem exists_isNormalExpectation_twoArcDual
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E ∧
        ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → (4⁻¹ : ℝ) • x ≤ E x := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := (ell2Basis ℕ).nontrivial
  obtain ⟨u, -, -, hu, -⟩ := exists_spinor_mobius
  exact isFermionicLocalisation_majoranaSpace.exists_isNormalExpectation_twoArcDual u hu
    (ell2Basis ℕ) (fun I J hJI ↦
      let ⟨R, hRI, hRJ, hR⟩ := exists_split_rotation hJI
      ⟨R, hRI, hRJ, hR ℕ (ell2Basis ℕ)⟩) hc hj hA h₁ h₂ h₁₂

/-- **Finite two-interval index**: a circle net whose arc algebras are the even algebras of the
localised one-particle vectors has finite two-interval index.
`module: majorana-two-interval.finite` -/
theorem hasFiniteTwoIntervalIndex_of_evenAlgebra_majoranaSpace
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    A.HasFiniteTwoIntervalIndex := by
  intro I₁ I₂ h₁ h₂ h₁₂
  obtain ⟨E, hE, hbound⟩ := exists_isNormalExpectation_twoArcDual hc hj hA h₁ h₂ h₁₂
  exact ⟨E, hE, 4⁻¹, by norm_num, hbound⟩

end CftAnyons
