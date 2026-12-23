/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.RotationWeightSpace
import CftAnyons.Results.Fusion.ConformalNetHypotheses
import CftAnyons.Results.Nets.HeatWeightSpaces
import CftAnyons.Results.Nets.MajoranaCompletelyRational

/-!
# The even part of the real free fermion as a conformal net

Module `conformal-net-example`. The even part of the real free fermion satisfies all hypotheses that
`CategoryTheory.Center.uniformInverse_conformalNet` makes on a net: it is a local conformal net in
the usual definition, completely rational and Haag dual on the circle, and its rotations have
trace-class heat. Its arc algebras do not commute, see `CftAnyons.exists_chiral_example`.

The net is the even part only, since the fermion itself is not local. Nothing is said on its sectors
or on the Virasoro algebra.

## Main results

* `CftAnyons.exists_conformalNet_majorana`: the net of a Fock representation and its properties.
-/

@[expose] public section

universe v u w

namespace CftAnyons

/-- The even part of the real free fermion is a local conformal net that satisfies all hypotheses of
`CategoryTheory.Center.uniformInverse_conformalNet` on a net: its vacuum is unique, it is
diffeomorphism covariant and completely rational, its rotations have trace-class heat, and it is
Haag dual on the circle. The algebra of an arc is the even algebra of its Majorana space. Nothing is
said on the sectors of the net.
`module: conformal-net-example.majorana` -/
theorem exists_conformalNet_majorana {F H : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ A : LocalMobiusNet H,
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      j A.vacuum = Ω ∧ A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
      HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual := by
  obtain ⟨A, X, hA, hΩ, -, hX, ht, hvac, hdiff⟩ :=
    exists_isCompletelyRationalVacuumNet_majorana hc hj
  exact ⟨A, hA, hΩ, hvac, hdiff, ⟨hX.additive, hX.split, hX.index.hasFiniteIndexPair⟩,
    hX.dynamics.hasTraceClassRotationHeat ht, hX.haag⟩

open CategoryTheory MonoidalCategory ExactPairing Center in
/- The five properties are the hypotheses of the common vacuum theorem on a net: it applies to the
net of `exists_conformalNet_majorana`. -/
example {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C)
    {F H : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P) (A : LocalMobiusNet H) (X : H →L[ℂ] H),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
        (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X := by
  obtain ⟨D', P, hP, -, h⟩ := uniformInverse_conformalNet.{v, u, w} u
  obtain ⟨A, hA, -, h₁, h₂, h₃, h₄, h₅⟩ := exists_conformalNet_majorana hc hj
  obtain ⟨X, -, -, hX⟩ := h A h₁ h₂ h₃ h₄ h₅
  exact ⟨D', P, hP, A, X, hA, hX⟩

end CftAnyons
