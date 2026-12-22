/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChiralCylinderNet
public import CftAnyons.Defs.CylinderNet
public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RationalVacuumNet
import CftAnyons.Results.Fusion.UniformInverseOfCode
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.CylinderGeneration
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.RigidityFromChargeCancellation

/-!
# The common vacuum theorem for rational vacuum nets

Every rational vacuum net on the circle is realised by local lattice models on the rings of every
unit site of every unitary fusion category. So is the time-zero net of a net on the cylinder, if it
is a rational vacuum net, the net is covariant under the lifted Möbius maps, and `stripUnitary X`
implements its time translations. Then the time translates of the realised algebras generate the
algebras of the double cones.

The hypotheses on the net are the fields of `IsRationalVacuumNet`. That the nets of L94 have a
spatial split and charge cancellation, the fields `split` and `rigid`, is not proved in this file.
The trivial net on `ℂ` is the only net known in Lean to satisfy all fields.
-/

@[expose] public section

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

/-- PLACEHOLDER for `cyclic-vector-code-exists.net`, in the form its orchestrator plans. -/
private theorem exists_code_placeholder {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    {R : ℝ → unitary (H →L[ℂ] H)} (_ : A.IsRotationCovariant R) (_ : A.IsStronglyAdditive)
    (_ : A.IsHaagDual) (_ : A.HasSpatialSplit)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (_ : LocalImplementers A circleDiffeoGroup U)
    (_ : IsProjectivelyContinuous U) (_ : A.HasLocalRigidity) :
    ∃ C : CyclicVectorCode A R, C.depth = 8 ∧ C.width = 4 ∧ ∀ k, C.n k = 8 * 2 ^ k := by
  sorry

private theorem nonempty_cyclicVectorCode {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hA : IsRationalVacuumNet A Rot X) : Nonempty (CyclicVectorCode A Rot) := by
  have := hA.dynamics.separableSpace
  have hin := hA.additive.isInnerContinuous hA.rotation
  obtain ⟨U, hU, hUc⟩ := hA.implementers
  obtain ⟨c, -⟩ := exists_code_placeholder A hA.rotation hA.additive hA.haag hA.split hU hUc
    ((CircleNet.hasLocalRigidity_iff_hasChargeCancellation hA.haag hA.additive hin).2 hA.rigid)
  exact ⟨c⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C)

/-- The common vacuum theorem for rational vacuum nets, on every unit site of every unitary fusion
category. The dual of the site is a dual in the centre and a standard dual of the underlying
objects, and is chosen before the net.

This is a theorem on nets with a spatial split and charge cancellation, the fields `split` and
`rigid` of `IsRationalVacuumNet`. That the nets of L94 have them rests on theorems of the literature
and on arguments that are not in Lean. The identification of the sectors of the net with `Z(𝒞)` is
not part of the statement, and on the site `1 ⊕ 1` the rings are tensor powers of a two-dimensional
space and do not see the category.

The heat `X` is any heat that commutes with the rotations. It need not be the heat of the
Hamiltonian of the net, so the field `dynamics` is no trace-class condition on that Hamiltonian.
`uniformInverse_chiral_and_full` ties `X` to the net. `module: uniform-inverse.main` -/
theorem uniformInverse :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H},
        IsRationalVacuumNet A Rot X →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X := by
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse_of_code u
  exact ⟨D', P, hP, hD, fun hA ↦ h hA.dynamics hA.rotation hA.haag
    (hA.additive.isInnerContinuous hA.rotation) (nonempty_cyclicVectorCode hA)⟩

/-- The chiral and the full case of the common vacuum theorem, with one site and one dual for both.
As `uniformInverse`, this is a theorem on nets with a spatial split and charge cancellation.

In the chiral case the dynamics is the rotation group: `stripUnitary X t` is the rotation through
the angle `t`, so `X` is the heat of the conformal Hamiltonian of the net. The proof does not use
this condition; it says which dynamics is realised.

In the full case the net on the cylinder is covariant under the lifted Möbius maps and
`stripUnitary X` implements its time translations. The time-zero net is realised, and the algebra of
every double cone is the von Neumann algebra generated by those time translates of the algebras of
the time-zero net whose translated cones have closure inside the double cone.
`module: uniform-inverse.chiral_and_full` -/
theorem uniformInverse_chiral_and_full :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      (∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X : H →L[ℂ] H),
        IsRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X →
        (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
          (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X) ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : CylinderNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
        IsRationalVacuumNet A.timeZeroNet Rot X → A.IsMobiusCovariant →
        A.IsTimeCovariant (stripUnitary X) →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A.timeZeroNet Rot X ∧
        ∀ O : DoubleCone, (A.algebras O : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
          (⋃ (s : ℝ) (I : ProperArc)
            (_ : closure ((· + (s, s)) '' (I.timeZeroCone : Set (ℝ × ℝ))) ⊆ O),
            (fun Z : H →L[ℂ] H ↦ stripUnitary X s * Z * star (stripUnitary X s)) ''
              (A.timeZeroNet.algebras I : Set (H →L[ℂ] H)))) := by
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse u
  exact ⟨D', P, hP, hD, ⟨fun A X hA _ ↦ h hA, fun A Rot X hA hcov hV ↦
    ⟨h hA, fun O ↦ A.generated_by_time_translates hcov
      (hA.additive.isInnerContinuous hA.rotation) hA.additive hV O⟩⟩⟩

end CategoryTheory.Center
