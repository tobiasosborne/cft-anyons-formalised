import LV
import CftAnyons.Results.Nets.FiniteSpinTowerExists
import CftAnyons.Results.Nets.CylinderGeneration
import CftAnyons.Defs.CylinderNet
import CftAnyons.Defs.ChiralCylinderNet
import CftAnyons.Defs.LocalRigidity
import CftAnyons.Defs.LocalImplementers
import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Limits.HeatTrace

/-! Design of the star `uniform-inverse`: L94 §1. The composition is proved from the lattice half and from a
cyclic vector code; the existence of the code is the one `sorry` of the unconditional form. -/

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped DaggerCategory InnerProductSpace

noncomputable section
universe v u w
namespace CftAnyons
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Copy of the definition ruled on 2026-12-22 (`circle-net-spatial-arc-representations`). -/
def CircleNet.HasSpatialArcRepresentations' (A : CircleNet H) : Prop :=
  ∀ (I : ProperArc) (π : (H →L[ℂ] H) → (H →L[ℂ] H)), A.IsLocallyNormalRep {I} π →
    ∃ V ∈ unitary (H →L[ℂ] H), ∀ a ∈ A.algebras I, π a = V * a * star V

/-- All hypotheses of the star on the supplied vacuum net `A` with rotations `Rot` and heat `X = e^{-D}`.
`db: rational-vacuum-net` (proposed) -/
structure IsRationalVacuumNet (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H) : Prop where
  /-- `D ≥ 0`, `ker D = ℂ Ω`, trace-class heat, commuting with the rotations. -/
  dynamics : NetDynamics A.vacuum Rot X
  rotation : A.IsRotationCovariant Rot
  irreducible : A.IsIrreducible
  haag : A.IsHaagDual
  inner : A.IsInnerContinuous
  additive : A.IsStronglyAdditive
  /-- Local spatial implementers of the diffeomorphisms of the circle. -/
  implementers : ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
    LocalImplementers A circleDiffeoGroup U ∧ IsProjectivelyContinuous U
  /-- The split property with type III factors, in conclusion form. -/
  split : A.HasSpatialSplit
  /-- One instance of Tomita's commutation theorem. It restricts no net and disappears once Mathlib has it. -/
  tomita : A.HasTomitaAt (.ofTurnIoo (-(1 / 128)) (1 / 128) (by norm_num) (by norm_num))
  /-- The type III property, in conclusion form. -/
  spatial : A.HasSpatialArcRepresentations'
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
  irreducible := trivialCircleNet_isIrreducible
  haag := trivialCircleNet_isHaagDual
  inner := trivialCircleNet_isInnerContinuous
  additive := trivialCircleNet_isStronglyAdditive
  implementers := ⟨fun _ ↦ 1, trivialCircleNet_localImplementers _, trivialCircleNet_isProjectivelyContinuous⟩
  split := trivialCircleNet_hasSpatialSplit
  tomita := trivialCircleNet_hasTomitaAt _
  spatial I π h := by
    refine ⟨1, one_mem _, fun a ha ↦ ?_⟩
    have hs : a = (a 1) • (1 : ℂ →L[ℂ] ℂ) := by ext; simp
    rw [one_mul, star_one, mul_one, hs, h.map_smul I rfl _ _ (one_mem _), h.map_one]
  rigid := trivialCircleNet_hasLocalRigidity

/-- `cyclic-vector-code-exists` (L38, L39, L76): the missing input. -/
theorem IsRationalVacuumNet.nonempty_cyclicVectorCode {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hA : IsRationalVacuumNet A Rot X) : Nonempty (CyclicVectorCode A Rot) := by
  sorry
end CftAnyons

namespace CategoryTheory.Center

/-- The conclusion of the star for one net and one site: a finite spin tower, a schedule and a lattice vacuum
model whose vacuum scaling limit is the net. `db: lattice-realisation` (proposed) -/
def IsLatticeRealised {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C] (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H) : Prop :=
  ∃ (T : FiniteSpinTower A Rot X) (W : LatticeSchedule Y T.n T.d T.c) (𝓛 : LatticeVacuumModel Y Y' T W)
    (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
    (σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
    2 ≤ T.n 0 ∧ (∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) ∧ 𝓛.loc.Represents A ∧
    (∀ k, Function.Surjective (𝓛.obs.π k)) ∧ IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
  [IsUnitaryFusionCategory C]

/-- `code`. The star for a net with a cyclic vector code. -/
theorem uniformInverse_of_code :
    ∃ (D D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing D.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P),
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}, NetDynamics A.vacuum Rot X →
        A.IsRotationCovariant Rot → A.IsHaagDual → A.IsInnerContinuous → Nonempty (CyclicVectorCode A Rot) →
        IsLatticeRealised D.obj.1 D'.obj.1 A Rot X := by
  obtain ⟨D, D', P, hP, h⟩ := exists_site_forall_vacuumLimit C
  exact ⟨D, D', P, hP, fun hX hR hH hi ⟨c⟩ ↦ h hX hR hH hi (nonempty_finiteSpinTower _ _ _ hX c)⟩

/-- `main`. The uniform inverse theorem for vacuum nets on the circle. -/
theorem uniformInverse :
    ∃ (D D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing D.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P),
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}, IsRationalVacuumNet A Rot X →
        IsLatticeRealised D.obj.1 D'.obj.1 A Rot X := by
  obtain ⟨D, D', P, hP, h⟩ := uniformInverse_of_code C
  exact ⟨D, D', P, hP, fun hA ↦ h hA.dynamics hA.rotation hA.haag hA.inner hA.nonempty_cyclicVectorCode⟩

/-- `cases`. The chiral and the full case with one site. In the chiral case the dynamics is the rotation group. In
the full case the time-zero net is realised, the dynamics implements cylinder time, and the algebra of every double
cone is generated by the time translates of the recovered algebras whose cones lie in it. -/
theorem uniformInverse_chiral_and_full :
    ∃ (D D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing D.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P),
      (∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X : H →L[ℂ] H),
        IsRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X →
        (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) →
        IsLatticeRealised D.obj.1 D'.obj.1 A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X) ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : CylinderNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
        IsRationalVacuumNet A.timeZeroNet Rot X → A.IsMobiusCovariant → A.IsTimeCovariant (stripUnitary X) →
        IsLatticeRealised D.obj.1 D'.obj.1 A.timeZeroNet Rot X ∧
        ∀ O : DoubleCone, (A.algebras O : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
          (⋃ (s : ℝ) (I : ProperArc) (_ : closure ((· + (s, s)) '' (I.timeZeroCone : Set (ℝ × ℝ))) ⊆ O),
            (fun Z : H →L[ℂ] H ↦ stripUnitary X s * Z * star (stripUnitary X s)) ''
              (A.timeZeroNet.algebras I : Set (H →L[ℂ] H)))) := by
  obtain ⟨D, D', P, hP, h⟩ := uniformInverse C
  exact ⟨D, D', P, hP, fun A X hA _ ↦ h hA, fun A Rot X hA hcov hV ↦
    ⟨h hA, fun O ↦ A.generated_by_time_translates hcov hA.inner hA.additive hV O⟩⟩

end CategoryTheory.Center
#print axioms CategoryTheory.Center.uniformInverse_of_code
#print axioms CategoryTheory.Center.uniformInverse_chiral_and_full
#print axioms CftAnyons.trivialCircleNet_isRationalVacuumNet
