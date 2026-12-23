/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.StandardSubspaceNonzero
import CftAnyons.Results.Nets.LocalisedEvenDuality
import CftAnyons.Results.Nets.MajoranaMultiplet
import CftAnyons.Results.Nets.SpinorMobius

/-!
# Duality and strong additivity of the even part of the real free fermion

Let `(c, Ω)` be a Fock representation of `ℓ²(ℕ)`, `j` an even part and `A` a net on the circle whose
algebra of an arc `I` is the even algebra of the one-particle vectors that are localised in `I`.
These vectors form a fermionic standard localisation, and the Möbius maps act on it by unitaries. So
the general results for such localisations apply.

* `CftAnyons.isHaagDual_of_algebras_eq`: `A` is Haag dual.
* `CftAnyons.isStronglyAdditive_of_algebras_eq`: `A` is strongly additive.
* `CftAnyons.exists_gaps_twoArcDual`: the dual algebra of two bounded arcs with disjoint closures is
  the commutant of the algebras of the two gaps.
-/

@[expose] public section

open OnePoint

namespace CftAnyons

/-- **Haag duality** of the even part of the real free fermion.
`module: majorana-duality.haag` -/
theorem isHaagDual_of_algebras_eq
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    A.IsHaagDual :=
  isFermionicLocalisation_majoranaSpace.isHaagDual hc hj hA

/-- **Strong additivity** of the even part of the real free fermion.
`module: majorana-duality.additive` -/
theorem isStronglyAdditive_of_algebras_eq
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    A.IsStronglyAdditive := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := (ell2Basis ℕ).nontrivial
  obtain ⟨u, -, -, hu, -⟩ := exists_spinor_mobius
  exact isFermionicLocalisation_majoranaSpace.isStronglyAdditive u hu hc hj hA

/-- **The dual algebra of two arcs**: the complement of two bounded arcs with disjoint closures
consists of two arcs with disjoint closures, and the dual algebra is the commutant of the algebras
of these two arcs. `module: majorana-duality.two_arcs` -/
theorem exists_gaps_twoArcDual
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ I₃ I₄ : ProperArc, I₃.IsBounded ∧
      (closure ((I₁ : Set (OnePoint ℝ)) ∪ I₂))ᶜ = (I₃ : Set (OnePoint ℝ)) ∪ I₄ ∧
      Disjoint (closure (I₃ : Set (OnePoint ℝ))) (closure (I₄ : Set (OnePoint ℝ))) ∧
      ∀ x, x ∈ A.twoArcDual I₁ I₂ ↔
        (∀ a ∈ A.algebras I₃, Commute a x) ∧ ∀ a ∈ A.algebras I₄, Commute a x := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := (ell2Basis ℕ).nontrivial
  obtain ⟨u, -, -, hu, -⟩ := exists_spinor_mobius
  exact isFermionicLocalisation_majoranaSpace.exists_gaps_twoArcDual u hu hc hj hA h₁ h₂ h

end CftAnyons
