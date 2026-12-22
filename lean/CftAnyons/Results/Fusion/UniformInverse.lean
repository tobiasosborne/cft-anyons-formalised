/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChiralCylinderNet
public import CftAnyons.Defs.CylinderNet
public import CftAnyons.Defs.LatticeClauses
public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RationalVacuumNet
import CftAnyons.Results.Fusion.LatticeRealisationClauses
import CftAnyons.Results.Fusion.UniformInverseOfCode
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.CyclicVectorCodeExists
import CftAnyons.Results.Nets.CylinderGeneration
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.RigidityFromChargeCancellation
import CftAnyons.Results.Nets.SpatialSplit

/-!
# The common vacuum theorem for rational vacuum nets

Every rational vacuum net on the circle is realised by local lattice models on the rings of every
unit site of every unitary fusion category. So is the time-zero net of a net on the cylinder, if it
is a rational vacuum net, the net is covariant under the lifted Möbius maps, and `stripUnitary X`
implements its time translations. Then the time translates of the realised algebras generate the
algebras of the double cones.

The hypotheses on the net are the fields of `IsRationalVacuumNet`. They include the split property
and charge cancellation, the fields `split` and `rigid`. L94 assumes finite two-interval index in
place of charge cancellation. Under the other fields the index implies it, and the theorem for nets
with finite index is `CategoryTheory.Center.uniformInverse_completelyRational`. In Lean the trivial
net on `ℂ` and the ultralocal net of `exists_isRationalVacuumNet_code` satisfy all fields. The
second lives on an infinite-dimensional space and has non-commutative arc algebras. It is not a
conformal field theory and is no evidence for the theorem.

Each term of the Hamiltonian of a ring of `M` sites acts on two neighbouring blocks of `O(log M)`
sites. The coefficients are computed from the supplied energy `-log X`: one term contains the whole
matrix of its truncation to finitely many spins, which need not be local on them, and the couplings
grow with a power of the number of blocks. On every site the terms are built from copies of the unit
and identities only, so every rational vacuum net is realised on every unit site of every category.
The theorem selects no interaction from `𝒞` and says nothing on the locality of the dynamics.

Only the site and its dual are chosen before the net. Everything else depends on the net and the
heat: the sizes, the unit copies, the circuits, the embeddings and the Hamiltonians. Uniform means
one site and one form of the Hamiltonian.

`uniformInverse_clauses` is the closest form of L94 §1. It states in addition the real-time
evolutions, the products of representatives and the vacuum as limit of the ground states.
-/

@[expose] public section

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

private theorem nonempty_cyclicVectorCode {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hA : IsRationalVacuumNet A Rot X) : Nonempty (CyclicVectorCode A Rot) := by
  have := hA.dynamics.separableSpace
  have hin := hA.additive.isInnerContinuous hA.rotation
  obtain ⟨U, hU, hUc⟩ := hA.implementers
  have hsplit := hA.split.hasSpatialSplit A hA.rotation hA.additive hA.haag
  obtain ⟨c, -⟩ := A.exists_cyclicVectorCode hA.rotation hA.additive hA.haag hsplit hU hUc
    ((CircleNet.hasLocalRigidity_iff_hasChargeCancellation hA.haag hA.additive hin).2 hA.rigid)
  exact ⟨c⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C)

/-- The common vacuum theorem for rational vacuum nets, on every unit site of every unitary fusion
category. The dual of the site is a dual in the centre and a standard dual of the underlying
objects.

This is a theorem on nets with the split property and charge cancellation, the fields `split` and
`rigid` of `IsRationalVacuumNet`. The first is a hypothesis of L94, the second is not. Under
the other fields it follows from finite two-interval index, the hypothesis of L94, by
`IsCompletelyRationalVacuumNet.isRationalVacuumNet`, which is not used here. The identification of
the sectors of the net with `Z(𝒞)` is not part of the statement.

Each term of the Hamiltonian of a ring of `M` sites acts on two neighbouring blocks of `O(log M)`
sites. The coefficients are computed from the supplied energy `-log X`: one term contains the whole
matrix of its truncation to finitely many spins, which need not be local on them, and the couplings
grow with a power of the number of blocks. On every site the terms are built from copies of the unit
and identities only, so every rational vacuum net is realised on every unit site of every category.
The theorem selects no interaction from `𝒞` and says nothing on the locality of the dynamics.

Only the site and its dual are chosen before the net. Everything else depends on the net and the
heat: the sizes, the unit copies, the circuits, the embeddings and the Hamiltonians. Uniform means
one site and one form of the Hamiltonian.

The heat `X` is any heat that commutes with the rotations. It need not be the heat of the
Hamiltonian of the net, so the field `dynamics` is no trace-class condition on that Hamiltonian.
`uniformInverse_chiral_and_full` ties `X` to the net, and `uniformInverse_clauses` adds the other
clauses of L94 §1, with real time and the products of representatives.
`module: uniform-inverse.main` -/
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
As `uniformInverse`, this is a theorem on nets with the split property and charge cancellation.

In the chiral case the dynamics is the rotation group: `stripUnitary X t` is the rotation through
the angle `t`, so `X` is the heat of the conformal Hamiltonian of the net. The proof does not use
this condition; it says which dynamics is realised.

In the full case the net on the cylinder is covariant under the lifted Möbius maps and
`stripUnitary X` implements its time translations. The time-zero net is realised, and the algebra of
every double cone is the von Neumann algebra generated by those time translates of the algebras of
the time-zero net whose translated cones have closure inside the double cone. This last formula is a
statement on the supplied net alone, and its proof uses no lattice. That `Rot` acts as the space
translations of the cylinder net is not asked; on paper it follows, because `Rot` commutes with `X`
and the time translates generate.

Each term of the Hamiltonian of a ring of `M` sites acts on two neighbouring blocks of `O(log M)`
sites. The coefficients are computed from the supplied energy `-log X`: one term contains the whole
matrix of its truncation to finitely many spins, which need not be local on them, and the couplings
grow with a power of the number of blocks. On every site the terms are built from copies of the unit
and identities only, so every rational vacuum net is realised on every unit site of every category.
The theorem selects no interaction from `𝒞` and says nothing on the locality of the dynamics.

Only the site and its dual are chosen before the net. Everything else depends on the net and the
heat: the sizes, the unit copies, the circuits, the embeddings and the Hamiltonians. Uniform means
one site and one form of the Hamiltonian.

`uniformInverse_clauses` adds the other clauses of L94 §1.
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

/-- The common vacuum theorem with the clauses of L94 §1, for the chiral and the full case. It is
`uniformInverse_chiral_and_full` followed by `IsLatticeRealised.clauses`, and it is the closest form
of L94 §1 in Lean. `HasLatticeClauses` lists the clauses: one lattice model and one limit space have
both heats and the interval algebras, both real-time evolutions, the products of reducing and of
lattice representatives and of time averages, the vacuum as limit of the ground states, and the
rotations.

It assumes charge cancellation of the nets, where L94 §1 assumes finite two-interval index. Under
the other hypotheses the index implies charge cancellation. The headline theorem
`uniformInverse_completelyRational` is this theorem for nets with finite index. Everything said at
`uniformInverse` on the Hamiltonians, on the order of the choices and on the sectors holds here too.
`module: uniform-inverse.clauses` -/
theorem uniformInverse_clauses :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      (∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X : H →L[ℂ] H),
        IsRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X →
        (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) →
        HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
          (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X) ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : CylinderNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
        IsRationalVacuumNet A.timeZeroNet Rot X → A.IsMobiusCovariant →
        A.IsTimeCovariant (stripUnitary X) →
        HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.timeZeroNet Rot X ∧
        ∀ O : DoubleCone, (A.algebras O : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
          (⋃ (s : ℝ) (I : ProperArc)
            (_ : closure ((· + (s, s)) '' (I.timeZeroCone : Set (ℝ × ℝ))) ⊆ O),
            (fun Z : H →L[ℂ] H ↦ stripUnitary X s * Z * star (stripUnitary X s)) ''
              (A.timeZeroNet.algebras I : Set (H →L[ℂ] H)))) := by
  obtain ⟨D', P, hP, hD, h, h'⟩ := uniformInverse_chiral_and_full u
  exact ⟨D', P, hP, hD, fun A X hA hU ↦ (h A X hA hU).clauses hA.dynamics,
    fun A Rot X hA hcov hV ↦ ⟨(h' A Rot X hA hcov hV).1.clauses hA.dynamics,
      (h' A Rot X hA hcov hV).2⟩⟩

end CategoryTheory.Center
