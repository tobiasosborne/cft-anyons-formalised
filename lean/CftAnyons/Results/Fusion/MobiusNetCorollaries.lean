/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChiralCylinderNet
public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.CylinderNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.GeneratingSite
public import CftAnyons.Defs.LatticeClauses
public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SectorsRealised
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TwistMatching
public import CftAnyons.Defs.TwoIntervalIndex
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Fusion.ConformalNetHypotheses
import CftAnyons.Results.Fusion.FixedPointNet
import CftAnyons.Results.Fusion.UniformInverseOfCode
import CftAnyons.Results.Nets.ConformalNetSectors
import CftAnyons.Results.Nets.FixedPointAdditive
import CftAnyons.Results.Nets.FixedPointIndex
import CftAnyons.Results.Nets.FixedPointSplit
import CftAnyons.Results.Nets.MobiusNetHaagDuality
import CftAnyons.Results.Nets.MobiusSectorsRealised

/-!
# Theorems on local Möbius covariant nets without the hypothesis of Haag duality

Module `mobius-net-corollaries`. Every local Möbius covariant net is Haag dual on the circle, by
`LocalMobiusNet.isHaagDual`. So the theorems on such nets that have Haag duality as a hypothesis
hold without it. The older theorems keep their names, and what their docstrings say is not claimed
is not claimed here either. The common vacuum theorem is in `uniformInverse_mobiusNet`.
-/

@[expose] public section

universe v u w

namespace CftAnyons

/-- A completely rational local conformal net with trace-class heat satisfies all hypotheses of
`IsCompletelyRationalVacuumNet`: `LocalMobiusNet.exists_isCompletelyRationalVacuumNet` without the
hypothesis of Haag duality. `module: mobius-net-corollaries.fields` -/
theorem LocalMobiusNet.IsCompletelyRational.exists_isCompletelyRationalVacuumNet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H}
    (hvac : A.HasUniqueVacuum) (hdiff : A.IsDiffeomorphismCovariant)
    (hrat : A.IsCompletelyRational) (htr : HasTraceClassRotationHeat A.U) :
    ∃ X : H →L[ℂ] H,
      (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X ξ = (Real.exp (-n) : ℂ) • ξ) ∧
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
      ∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t :=
  A.exists_isCompletelyRationalVacuumNet hvac hdiff hrat htr A.isHaagDual

/-- **Fixed points of a finite group.**
`LocalMobiusNet.IsSymmetryGroup.exists_isFixedPointNet_isCompletelyRational` without the hypothesis
that `A` is Haag dual. `module: mobius-net-corollaries.fixed_points` -/
theorem LocalMobiusNet.IsCompletelyRational.exists_isFixedPointNet
    {H K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H}
    (hvac : A.HasUniqueVacuum) (hrat : A.IsCompletelyRational)
    (htr : HasTraceClassRotationHeat A.U)
    {G : Subgroup (unitary (H →L[ℂ] H))} [Finite G] (hG : A.IsSymmetryGroup G)
    (hdiff : A.IsDiffeomorphismCovariantWith G)
    {j : K →ₗᵢ[ℂ] H} (hj : Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) :
    ∃ B : LocalMobiusNet K, IsFixedPointNet A G j B ∧
      B.HasUniqueVacuum ∧ B.IsDiffeomorphismCovariant ∧ B.IsCompletelyRational ∧
      HasTraceClassRotationHeat B.U ∧ B.toCircleNet.IsHaagDual ∧
      (Module.finrank ℂ H ≠ 1 →
        ∀ I : ProperArc, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b) :=
  hG.exists_isFixedPointNet_isCompletelyRational hvac hrat htr A.isHaagDual hdiff hj

/-- The net of fixed points of a finite group satisfies all hypotheses of
`IsCompletelyRationalVacuumNet`:
`LocalMobiusNet.IsSymmetryGroup.exists_isCompletelyRationalVacuumNet` without the hypothesis that
`A` is Haag dual. `module: mobius-net-corollaries.fixed_points_fields` -/
theorem LocalMobiusNet.IsCompletelyRational.exists_isFixedPointNet_vacuumNet
    {H K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H}
    (hvac : A.HasUniqueVacuum) (hrat : A.IsCompletelyRational)
    (htr : HasTraceClassRotationHeat A.U)
    {G : Subgroup (unitary (H →L[ℂ] H))} [Finite G] (hG : A.IsSymmetryGroup G)
    (hdiff : A.IsDiffeomorphismCovariantWith G)
    {j : K →ₗᵢ[ℂ] H} (hj : Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) :
    ∃ (B : LocalMobiusNet K) (Y : K →L[ℂ] K), IsFixedPointNet A G j B ∧
      (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace B.U n, Y ξ = (Real.exp (-n) : ℂ) • ξ) ∧
      IsCompletelyRationalVacuumNet B.toCircleNet (fun x ↦ B.U (mobiusRot (2 * Real.pi * x))) Y ∧
      ∀ t : ℝ, (B.U (mobiusRot t) : K →L[ℂ] K) = stripUnitary Y t :=
  hG.exists_isCompletelyRationalVacuumNet hvac hrat htr A.isHaagDual hdiff hj

/-- Dilated operators tend to their vacuum expectation: `LocalMobiusNet.exists_mobius_shrink`
without the hypothesis of Haag duality. `module: mobius-net-corollaries.shrink` -/
theorem LocalMobiusNet.exists_mobius_shrink_of_split
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} (hadd : A.toCircleNet.IsStronglyAdditive)
    (hs : A.toCircleNet.HasSplitProperty) [TopologicalSpace.SeparableSpace H]
    {I I₁ I₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I)
    (hI : (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂) :
    ∃ m : ℕ → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ,
      (∀ n, m n • I₁ ≤ I₁) ∧ (∀ n, m n • I₂ ≤ I₂) ∧
      ∀ z ∈ A.algebras I, ∀ ξ η : H, Filter.Tendsto
        (fun n ↦ inner ℂ ξ (((A.U (m n) : H →L[ℂ] H) * z * star (A.U (m n) : H →L[ℂ] H)) η))
        Filter.atTop (nhds (inner ℂ A.vacuum (z A.vacuum) * inner ℂ ξ η)) :=
  A.exists_mobius_shrink A.isHaagDual hadd hs hp hI

/-- The net of fixed points is strongly additive: `IsFixedPointNet.isStronglyAdditive` without the
hypothesis of Haag duality. `module: mobius-net-corollaries.fixed_points_additive` -/
theorem IsFixedPointNet.isStronglyAdditive_of_split
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty) :
    B.toCircleNet.IsStronglyAdditive :=
  IsFixedPointNet.isStronglyAdditive hG h A.isHaagDual hadd hs

/-- The net of fixed points has the split property: `IsFixedPointNet.hasSplitProperty` without the
hypothesis of Haag duality. `module: mobius-net-corollaries.fixed_points_split` -/
theorem IsFixedPointNet.hasSplitProperty_of_split
    {H K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty) :
    B.toCircleNet.HasSplitProperty :=
  IsFixedPointNet.hasSplitProperty hG h A.isHaagDual hadd hs

/-- Finite index for two arcs passes to the net of fixed points: `IsFixedPointNet.hasFiniteIndex`
without the hypothesis of Haag duality. `module: mobius-net-corollaries.fixed_points_index` -/
theorem IsFixedPointNet.hasFiniteIndex_of_split
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty)
    (hB : B.toCircleNet.IsStronglyAdditive) {I₁ I₂ : ProperArc}
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (hi : HasFiniteIndex (A.toCircleNet.twoArcAlgebra I₁ I₂) (A.toCircleNet.twoArcDual I₁ I₂)) :
    HasFiniteIndex (B.toCircleNet.twoArcAlgebra I₁ I₂) (B.toCircleNet.twoArcDual I₁ I₂) :=
  IsFixedPointNet.hasFiniteIndex hG h A.isHaagDual hadd hs hB hd hi

end CftAnyons

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.mobiusCover

namespace CategoryTheory.Center

/-- **Finitely many sectors of a conformal net.** `uniformInverse_sectors_conformalNet` without the
hypothesis of Haag duality. All that its docstring says is not claimed holds here too: a sector is
tied to its puncture only by the full turn of the supplied rotations, and nothing is said on fusion,
on braiding or on an identification of the sectors of the net with `Z(𝒞)`.
`module: mobius-net-corollaries.sectors` -/
theorem uniformInverse_sectors_mobiusNet
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) (hu : IsGeneratingSite u.unitaryObj.obj.1) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.IsCompletelyRational → HasTraceClassRotationHeat A.U →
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
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_sectors_conformalNet.{v, u, w} u hu
  exact ⟨D', P, hP, hc, fun A h₁ h₂ h₃ h₄ ↦ hA A h₁ h₂ h₃ h₄ A.isHaagDual⟩

/-- **Finitely many Möbius covariant sectors of a conformal net.** `uniformInverse_mobiusSectors`
without the hypothesis of Haag duality. All that its docstring says is not claimed holds here too: a
sector is tied to its puncture only by the twist, which fixes the conformal weight modulo one, and
nothing is said on fusion, on braiding or on an identification of the sectors of the net with
`Z(𝒞)`. `module: mobius-net-corollaries.mobius_sectors` -/
theorem uniformInverse_mobiusSectors_mobiusNet
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) (hu : IsGeneratingSite u.unitaryObj.obj.1) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.IsCompletelyRational → HasTraceClassRotationHeat A.U →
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
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_mobiusSectors.{v, u, w} u hu
  exact ⟨D', P, hP, hc, fun A h₁ h₂ h₃ h₄ ↦ hA A h₁ h₂ h₃ h₄ A.isHaagDual⟩

/-- **The common vacuum theorem for the fixed points of a finite group.**
`uniformInverse_fixedPointNet` without the hypothesis that `A` is Haag dual. The theorem is on the
vacuum of the net of fixed points. Its sectors are not compared with `Z(𝒞)`.
`module: mobius-net-corollaries.fixed_points_uniform` -/
theorem uniformInverse_fixedPoints_mobiusNet
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (s : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing s.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing s.unitaryObj D' ∧
      ∀ {H K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (A : LocalMobiusNet H)
        (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G] (j : K →ₗᵢ[ℂ] H),
        A.HasUniqueVacuum → A.IsCompletelyRational → HasTraceClassRotationHeat A.U →
        A.IsSymmetryGroup G → A.IsDiffeomorphismCovariantWith G →
        Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ} →
        ∃ (B : LocalMobiusNet K) (Y : K →L[ℂ] K), IsFixedPointNet A G j B ∧
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace B.U n, Y ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ t : ℝ, (B.U (mobiusRot t) : K →L[ℂ] K) = stripUnitary Y t) ∧
          HasLatticeClauses s.unitaryObj.obj.1 D'.obj.1 B.toCircleNet
            (fun x ↦ B.U (mobiusRot (2 * Real.pi * x))) Y := by
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_fixedPointNet.{v, u, w} s
  exact ⟨D', P, hP, hc, fun A G _ j h₁ h₂ h₃ ↦ hA A G j h₁ h₂ h₃ A.isHaagDual⟩

/-- The lattice realisation of a Möbius covariant net with a supplied cyclic vector code:
`uniformInverse_mobius_of_code` without the hypothesis of Haag duality. The code is assumed.
`module: mobius-net-corollaries.code` -/
theorem uniformInverse_mobiusNet_of_code
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X : H →L[ℂ] H),
        let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
        NetDynamics A.vacuum Rot X → A.toCircleNet.IsInnerContinuous →
        Nonempty (CyclicVectorCode A.toCircleNet Rot) →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X := by
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_mobius_of_code u
  exact ⟨D', P, hP, hc, fun A X hX ↦ hA A X hX A.isHaagDual⟩

end CategoryTheory.Center
