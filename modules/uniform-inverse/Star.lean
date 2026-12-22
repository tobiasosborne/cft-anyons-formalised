import CftAnyons.Results.Fusion.LatticeVacuumLimit
import CftAnyons.Results.Limits.ScalingLimitProducts
import CftAnyons.Results.Limits.ScalingLimitVacuum
import CftAnyons.Defs.SpatialArcRepresentations
import CftAnyons.Results.Nets.FiniteSpinTowerExists
import CftAnyons.Results.Nets.CylinderGeneration
import CftAnyons.Defs.CylinderNet
import CftAnyons.Defs.ChiralCylinderNet
import CftAnyons.Defs.LocalRigidity
import CftAnyons.Defs.LocalImplementers
import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Limits.HeatTrace

/-! Design of the star, L94 §1. The conditional theorems (`..._of_code`) take a supplied cyclic vector code and are proved. They do not prove L94.
The theorems on `IsRationalVacuumNet` rest on the open existence of the code; `split`, `spatial` and `rigid` are conclusions of literature theorems on the
nets of L94, taken as hypotheses on the net. The statements hold for every unit site; on the trivial site `1 ⊕ 1` the rings are tensor powers of a
two-dimensional space and do not see the category. -/

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped DaggerCategory InnerProductSpace

noncomputable section
universe v u w
namespace CftAnyons
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- All hypotheses of the star on the supplied vacuum net `A` with rotations `Rot` and heat `X = e^{-D}`.
`db: rational-vacuum-net` (proposed) -/
structure IsRationalVacuumNet (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H) : Prop where
  /-- `D ≥ 0`, `ker D = ℂ Ω`, trace-class heat, commuting with the rotations. -/
  dynamics : NetDynamics A.vacuum Rot X
  rotation : A.IsRotationCovariant Rot
  haag : A.IsHaagDual
  additive : A.IsStronglyAdditive
  /-- Local spatial implementers of the diffeomorphisms of the circle. -/
  implementers : ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
    LocalImplementers A circleDiffeoGroup U ∧ IsProjectivelyContinuous U
  /-- The split property with type III factors, in conclusion form. -/
  split : A.HasSpatialSplit
  /-- One instance of Tomita's commutation theorem. It restricts no net and disappears once Mathlib has it. -/
  tomita : A.HasTomitaAt (.ofTurnIoo (-(1 / 128)) (1 / 128) (by norm_num) (by norm_num))
  /-- The type III property, in conclusion form. -/
  spatial : A.HasSpatialArcRepresentations
  /-- Complete rationality, in conclusion form. -/
  rigid : A.HasLocalRigidity

/-- Example: the trivial net satisfies all hypotheses together. -/
theorem trivialCircleNet_isRationalVacuumNet : IsRationalVacuumNet trivialCircleNet (fun _ ↦ 1) 1 where
  dynamics :=
    { norm_vacuum := trivialCircleNet.vacuum_norm
      nonneg := zero_le_one
      le_one := le_rfl
      injective := Function.injective_id
      apply_vacuum := rfl
      eq_smul_vacuum_of_apply_eq := fun ξ _ ↦ by
        have h : trivialCircleNet.vacuum ≠ 0 := by
          rw [← norm_ne_zero_iff, trivialCircleNet.vacuum_norm]; exact one_ne_zero
        exact ⟨ξ / trivialCircleNet.vacuum, by rw [smul_eq_mul]; exact (div_mul_cancel₀ ξ h).symm⟩
      extendedTraceNorm_rpow_ne_top := fun t _ ↦ by
        rw [CFC.one_rpow]
        exact ne_top_of_le_ne_top (by simp) (extendedTraceNorm_le_finrank_mul _)
      rotation_comp := fun _ ↦ rfl }
  rotation := trivialCircleNet_isRotationCovariant
  haag := trivialCircleNet_isHaagDual
  additive := trivialCircleNet_isStronglyAdditive
  implementers := ⟨fun _ ↦ 1, trivialCircleNet_localImplementers _, trivialCircleNet_isProjectivelyContinuous⟩
  split := trivialCircleNet_hasSpatialSplit
  tomita := trivialCircleNet_hasTomitaAt _
  spatial := trivialCircleNet_hasSpatialArcRepresentations
  rigid := trivialCircleNet_hasLocalRigidity

/-- `circle-net-consequences.inner`. Strong additivity and rotation covariance give inner continuity: cut the arc at one
point and turn the two parts a little into the arc. -/
theorem CircleNet.IsStronglyAdditive.isInnerContinuous {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    (hA : A.IsStronglyAdditive) (hR : A.IsRotationCovariant Rot) : A.IsInnerContinuous := by
  sorry

/-- `circle-net-consequences.irreducible`. Haag duality and the spatial split give irreducibility: a global commutant
element lies in both algebras of a separated pair, so `Z ⊗ 1 = 1 ⊗ Z`. -/
theorem CircleNet.HasSpatialSplit.isIrreducible {A : CircleNet H}
    (hs : A.HasSpatialSplit) (hA : A.IsHaagDual) : A.IsIrreducible := by
  sorry

/-- `cyclic-vector-code-exists` (L38, L39, L76): the missing input. -/
theorem IsRationalVacuumNet.nonempty_cyclicVectorCode {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hA : IsRationalVacuumNet A Rot X) : Nonempty (CyclicVectorCode A Rot) := by
  sorry
end CftAnyons

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
  [IsUnitaryFusionCategory C] (u : UnitSite C)

/-- `code`. The lattice realisation of a net with a supplied cyclic vector code. The dual is a dual in the centre and a standard dual
of the underlying objects, and is chosen before the net. This does not prove L94: the code is assumed. -/
theorem uniformInverse_of_code :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}, NetDynamics A.vacuum Rot X →
        A.IsRotationCovariant Rot → A.IsHaagDual → A.IsInnerContinuous → Nonempty (CyclicVectorCode A Rot) →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X := by
  obtain ⟨D', P, hP, hD⟩ := u.exists_standardDual
  refine ⟨D', P, hP, hD, fun hX hR hH hi ⟨c⟩ ↦ ?_⟩
  obtain ⟨T, hn, hc, ⟨W⟩⟩ := u.exists_schedule_tower (nonempty_finiteSpinTower _ _ _ hX c)
  obtain ⟨𝓛, G, i1, i2, i3, j, J, σ, h1, h2, h, hr⟩ := exists_latticeVacuumLimit u.unitaryObj D' hD
    u.vacancy u.isCentralVacancy hX hR hH hi T hn W
  exact ⟨T, W, 𝓛, G, i1, i2, i3, j, J, σ, hn, hc, h1, h2, h, hr⟩

/-- `mobius_of_code`. A Möbius covariant net on the circle with a cyclic vector code for its rotations. The rotation
covariance is part of the net. The dynamics is any that commutes with the rotations, so this is not the chiral case of L94,
where the dynamics is the rotation group, `stripUnitary X t = A.U (mobiusRot t)`. -/
theorem uniformInverse_mobius_of_code :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X : H →L[ℂ] H),
        let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
        NetDynamics A.vacuum Rot X → A.toCircleNet.IsHaagDual → A.toCircleNet.IsInnerContinuous →
        Nonempty (CyclicVectorCode A.toCircleNet Rot) →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X := by
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse_of_code u
  exact ⟨D', P, hP, hD, fun A X hX hH hi hc ↦ h hX A.toCircleNet_isRotationCovariant hH hi hc⟩

/-- `full_of_code`. A net on the cylinder whose time-zero net has a cyclic vector code. The time-zero net is realised
and the algebra of every double cone is generated by the time translates of the recovered interval algebras. -/
theorem uniformInverse_full_of_code :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : CylinderNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
        NetDynamics A.vacuum Rot X → A.timeZeroNet.IsRotationCovariant Rot → A.timeZeroNet.IsHaagDual →
        A.timeZeroNet.IsStronglyAdditive → A.IsMobiusCovariant →
        A.IsTimeCovariant (stripUnitary X) → Nonempty (CyclicVectorCode A.timeZeroNet Rot) →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A.timeZeroNet Rot X ∧
        ∀ O : DoubleCone, (A.algebras O : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
          (⋃ (s : ℝ) (I : ProperArc) (_ : closure ((· + (s, s)) '' (I.timeZeroCone : Set (ℝ × ℝ))) ⊆ O),
            (fun Z : H →L[ℂ] H ↦ stripUnitary X s * Z * star (stripUnitary X s)) ''
              (A.timeZeroNet.algebras I : Set (H →L[ℂ] H)))) := by
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse_of_code u
  exact ⟨D', P, hP, hD, fun A Rot X hX hR hH hs hcov hV hc ↦
    ⟨h hX hR hH (hs.isInnerContinuous hR) hc, fun O ↦
      A.generated_by_time_translates hcov (hs.isInnerContinuous hR) hs hV O⟩⟩

/-- `main`. The common vacuum theorem for rational vacuum nets, on every unit site. It is a theorem about nets with the
properties `split`, `spatial` and `rigid` of `IsRationalVacuumNet`. That the nets of L94 have them rests on theorems of the
literature and on arguments on paper that are not in Lean. The identification of the sectors with `Z(𝒞)` is not part of the
statement, and on the site `1 ⊕ 1` the rings do not see the category. -/
theorem uniformInverse :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}, IsRationalVacuumNet A Rot X →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X := by
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse_of_code u
  exact ⟨D', P, hP, hD, fun hA ↦ h hA.dynamics hA.rotation hA.haag (hA.additive.isInnerContinuous hA.rotation) hA.nonempty_cyclicVectorCode⟩

/-- `cases`. The chiral and the full case with one site. In the chiral case the dynamics is the rotation group. In
the full case the time-zero net is realised, the dynamics implements cylinder time, and the algebra of every double
cone is generated by the time translates of the recovered algebras whose cones lie in it. -/
theorem uniformInverse_chiral_and_full :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      (∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X : H →L[ℂ] H),
        IsRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X →
        (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X) ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : CylinderNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
        IsRationalVacuumNet A.timeZeroNet Rot X → A.IsMobiusCovariant → A.IsTimeCovariant (stripUnitary X) →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A.timeZeroNet Rot X ∧
        ∀ O : DoubleCone, (A.algebras O : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
          (⋃ (s : ℝ) (I : ProperArc) (_ : closure ((· + (s, s)) '' (I.timeZeroCone : Set (ℝ × ℝ))) ⊆ O),
            (fun Z : H →L[ℂ] H ↦ stripUnitary X s * Z * star (stripUnitary X s)) ''
              (A.timeZeroNet.algebras I : Set (H →L[ℂ] H)))) := by
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse u
  exact ⟨D', P, hP, hD, ⟨fun A X hA _ ↦ h hA, fun A Rot X hA hcov hV ↦
    ⟨h hA, fun O ↦ A.generated_by_time_translates hcov (hA.additive.isInnerContinuous hA.rotation) hA.additive hV O⟩⟩⟩

end CategoryTheory.Center
#print axioms CategoryTheory.Center.uniformInverse_of_code
#print axioms CategoryTheory.Center.uniformInverse_chiral_and_full
#print axioms CftAnyons.trivialCircleNet_isRationalVacuumNet
#print axioms CategoryTheory.Center.uniformInverse_mobius_of_code
#print axioms CategoryTheory.Center.uniformInverse_full_of_code
