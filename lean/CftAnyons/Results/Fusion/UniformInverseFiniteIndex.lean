/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChiralCylinderNet
public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.GeneratingSite
public import CftAnyons.Defs.LatticeClauses
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SectorsRealised
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TwistMatching
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Fusion.MobiusNetCorollaries
import CftAnyons.Results.Fusion.UniformInverseMobiusNet
import CftAnyons.Results.Nets.MobiusNetHaagDuality
import CftAnyons.Results.Nets.RotationWeights
import CftAnyons.Results.Nets.SplitFromTraceClass
import CftAnyons.Results.Nets.StrongAdditivityFromFiniteIndex

/-!
# The common vacuum theorem for conformal nets of finite index

Module `uniform-inverse-finite-index`. A local Möbius covariant net with a unique vacuum, with
trace-class heat of the rotations, diffeomorphism covariance and finite two-interval index for one
pair of arcs is completely rational. Haag duality is `LocalMobiusNet.isHaagDual`, the split property
follows from the heat, and strong additivity follows from the split property and the finite index.
So the theorems of the library on completely rational nets hold under these four assumptions, and
none of them rests on a theorem of the literature.

## Main results

* `CftAnyons.LocalMobiusNet.isCompletelyRational_of_heat`: complete rationality.
* `CategoryTheory.Center.uniformInverse_finiteIndex`: the common vacuum theorem.
* `CategoryTheory.Center.uniformInverse_sectors_finiteIndex` and
  `CategoryTheory.Center.uniformInverse_mobiusSectors_finiteIndex`: finitely many sectors.
-/

@[expose] public section

universe v u w

namespace CftAnyons

/-- The space of a net whose rotations have trace-class heat is separable: countably many weight
spaces of finite dimension span a dense subspace.
`module: uniform-inverse-finite-index.separable` -/
theorem LocalMobiusNet.separableSpace_of_heat
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : LocalMobiusNet H) (htr : HasTraceClassRotationHeat A.U) :
    TopologicalSpace.SeparableSpace H := by
  have h := topologicalClosure_iSup_rotationWeightSpace A.stronglyContinuous A.positiveEnergy
  have hs : TopologicalSpace.IsSeparable (⋃ n : ℕ, (rotationWeightSpace A.U n : Set H)) :=
    .iUnion fun n ↦ by
      have := htr.finiteDimensional n
      have := FiniteDimensional.proper ℂ (rotationWeightSpace A.U n)
      exact TopologicalSpace.IsSeparable.of_subtype _
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have := (hs.span (R := ℂ)).closure
  rwa [← Submodule.iSup_eq_span, ← Submodule.topologicalClosure_coe, h, Submodule.top_coe] at this

/-- **A conformal net of finite index is completely rational.** A local Möbius covariant net with a
unique vacuum, diffeomorphism covariance, finite two-interval index for one pair of arcs and
trace-class heat of the rotations is strongly additive and has the split property.
`module: uniform-inverse-finite-index.completely_rational` -/
theorem LocalMobiusNet.isCompletelyRational_of_heat
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} (hvac : A.HasUniqueVacuum) (hdiff : A.IsDiffeomorphismCovariant)
    (hind : A.toCircleNet.HasFiniteIndexPair) (htr : HasTraceClassRotationHeat A.U) :
    A.IsCompletelyRational := by
  have := A.separableSpace_of_heat htr
  exact ⟨hdiff.isStronglyAdditive hvac A.isHaagDual (A.hasSpatialSplit_of_heat hvac htr) hind,
    A.hasSplitProperty_of_heat hvac htr, hind⟩

end CftAnyons

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.mobiusCover

namespace CategoryTheory.Center

/-- **The common vacuum theorem for conformal nets of finite index.** For every unit site of a
unitary fusion category `𝒞` there is one dual of the site, which is a dual in the centre and a
standard dual of the underlying objects, such that the following holds for every net `A`.

*What is assumed of the net.* `A` is a local Möbius covariant net with four properties: its vacuum
is the only invariant vector up to scalars, it is diffeomorphism covariant, one pair of arcs with
disjoint closures has finite two-interval index, and its rotations have trace-class heat. Haag
duality, the split property and strong additivity are theorems and not hypotheses, and no theorem of
the literature is assumed.

*What follows.* With the heat `X = exp (-L₀)`, whose strip unitaries are the rotations, the net has
the lattice clauses on the site.

*What is not claimed.* The theorem is on chiral nets and on their vacuum. It does not say that the
sectors of the net realise `Z(𝒞)`: the category and the net are not related by any hypothesis, and
the sectors are not compared with the centre. Only the site and its dual are chosen before the net.
The lattice Hamiltonians are built from the net and its energies, and the limits stated at
`uniformInverse_completelyRational` stay. `module: uniform-inverse-finite-index.main` -/
theorem uniformInverse_finiteIndex
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.toCircleNet.HasFiniteIndexPair → HasTraceClassRotationHeat A.U →
        ∃ X : H →L[ℂ] H,
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
          HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
            (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X := by
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_mobiusNet.{v, u, w} u
  exact ⟨D', P, hP, hc, fun A h₁ h₂ h₃ h₄ ↦
    hA A h₁ h₂ (LocalMobiusNet.isCompletelyRational_of_heat h₁ h₂ h₃ h₄) h₄⟩

/-- **Finitely many sectors of a conformal net of finite index.** `uniformInverse_sectors_mobiusNet`
with complete rationality replaced by finite two-interval index for one pair of arcs. The four
assumptions on the net are those of `uniformInverse_finiteIndex`. The sectors, their rotations and
their heats are supplied. A sector is tied to its puncture only by the full turn of its rotations.
It is not claimed that the sectors of the net realise `Z(𝒞)`, and nothing is said on fusion or
braiding. `module: uniform-inverse-finite-index.sectors` -/
theorem uniformInverse_sectors_finiteIndex
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) (hu : IsGeneratingSite u.unitaryObj.obj.1) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.toCircleNet.HasFiniteIndexPair → HasTraceClassRotationHeat A.U →
        let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
        ∃ X₀ : H →L[ℂ] H,
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X₀ ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X₀ t) ∧
          ∀ {ι : Type*} [Fintype ι] (S : ι → SectorData H) (ζ : ι → Puncture C),
            (∀ s, (S s).IsSectorOf A.toCircleNet Rot) →
            (∀ s x, ((S s).U x : _ →L[ℂ] _) = stripUnitary (S s).X (2 * Real.pi * x)) →
            IsTwistMatching (fun o : Option ι ↦ o.elim Puncture.unit ζ)
              (fun o ↦ o.elim 0 fun s ↦ (S s).spin) →
            SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀ S ζ := by
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_sectors_mobiusNet.{v, u, w} u hu
  exact ⟨D', P, hP, hc, fun A h₁ h₂ h₃ h₄ ↦
    hA A h₁ h₂ (LocalMobiusNet.isCompletelyRational_of_heat h₁ h₂ h₃ h₄) h₄⟩

/-- **Finitely many Möbius covariant sectors of a conformal net of finite index.**
`uniformInverse_mobiusSectors_mobiusNet` with complete rationality replaced by finite two-interval
index for one pair of arcs. The four assumptions on the net are those of
`uniformInverse_finiteIndex`. The sectors are supplied, with trace-class heat and a conformal weight
each. A sector is tied to its puncture only by the twist, which fixes the conformal weight modulo
one. It is not claimed that the sectors of the net realise `Z(𝒞)`, and nothing is said on fusion or
braiding. `module: uniform-inverse-finite-index.mobius_sectors` -/
theorem uniformInverse_mobiusSectors_finiteIndex
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) (hu : IsGeneratingSite u.unitaryObj.obj.1) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.toCircleNet.HasFiniteIndexPair → HasTraceClassRotationHeat A.U →
        let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
        ∃ X₀ : H →L[ℂ] H,
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X₀ ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X₀ t) ∧
          ∀ {ι : Type*} [Fintype ι] (K : ι → Type w) [∀ i, NormedAddCommGroup (K i)]
            [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
            (π : ∀ i, ProperArc → (H →L[ℂ] H) → (K i →L[ℂ] K i))
            (V : ∀ i, mobiusCover →* unitary (K i →L[ℂ] K i)) (h : ι → ℝ) (ζ : ι → Puncture C),
            (∀ i, A.IsMobiusSector (π i) (V i)) → (∀ i, HasTraceClassHeat (V i)) →
            (∀ i, HasConformalWeight (V i) (h i)) →
            IsTwistMatching (fun o : Option ι ↦ o.elim Puncture.unit ζ) (fun o ↦ o.elim 0 h) →
            ∃ X : ∀ i, K i →L[ℂ] K i,
              (∀ i a, ∀ ξ ∈ coverWeightSpace (V i) a, X i ξ = (Real.exp (-a) : ℂ) • ξ) ∧
              (∀ i x, (V i (rot x) : K i →L[ℂ] K i) = stripUnitary (X i) (2 * Real.pi * x)) ∧
              SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀
                (fun i ↦ { K := K i, π := π i, U := fun x ↦ V i (rot x), X := X i, spin := h i })
                ζ := by
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_mobiusSectors_mobiusNet.{v, u, w} u hu
  exact ⟨D', P, hP, hc, fun A h₁ h₂ h₃ h₄ ↦
    hA A h₁ h₂ (LocalMobiusNet.isCompletelyRational_of_heat h₁ h₂ h₃ h₄) h₄⟩

end CategoryTheory.Center
