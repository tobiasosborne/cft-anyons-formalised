import CftAnyons.Results.Fusion.UniformInverseCompletelyRational
import CftAnyons.Results.Nets.IndexFromOnePair
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.MobiusLift
import CftAnyons.Defs.CompletelyRationalNet
import CftAnyons.Defs.CompletelyRationalMobiusNet
import CftAnyons.Defs.DiffeomorphismCovariantNet
import CftAnyons.Defs.CylinderNet
import CftAnyons.Defs.LatticeClauses
import CftAnyons.Defs.PeriodicBank
import CftAnyons.Defs.RotationWeightSpace
import CftAnyons.Defs.SplitProperty
import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Defs.UpperExtension
import CftAnyons.Defs.TensorCylinderNet

open Set CategoryTheory MonoidalCategory ExactPairing
open scoped ContDiff
universe v u w

namespace CftAnyons
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## 1. Nets on the circle without positive energy (step 0) -/

/-- `U` is a strongly continuous representation of the Möbius group that fixes the vacuum and acts
covariantly. No sign of the rotation energy, no cyclicity. -/
structure CircleNet.IsMobiusCovariant (A : CircleNet H) (U : PSL →* unitary (H →L[ℂ] H)) : Prop where
  stronglyContinuous : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ
  covariance : ∀ (g : PSL) (I : ProperArc),
    (fun T : H →L[ℂ] H ↦ (U g : H →L[ℂ] H) * T * (U g⁻¹ : H →L[ℂ] H)) ''
      (A.algebras I : Set (H →L[ℂ] H)) = (A.algebras (g • I) : Set (H →L[ℂ] H))
  vacuum_invariant : ∀ g, (U g : H →L[ℂ] H) A.vacuum = A.vacuum

theorem LocalMobiusNet.isMobiusCovariant (A : LocalMobiusNet H) :
    A.toCircleNet.IsMobiusCovariant A.U :=
  ⟨A.stronglyContinuous, A.covariance, A.vacuum_invariant⟩

/-- The text of `LocalMobiusNet.IsDiffeomorphismCovariant` for a pair `(A, U₀)`. -/
def CircleNet.IsDiffeomorphismCovariant (A : CircleNet H) (U₀ : PSL →* unitary (H →L[ℂ] H)) : Prop :=
  ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
    LocalImplementers A circleDiffeoGroup U ∧ IsProjectivelyContinuous U ∧
    (∀ (g : circleDiffeoGroup) (I : ProperArc), (∀ p ∈ (I : Set (OnePoint ℝ)), g.val p = p) →
      (U g : H →L[ℂ] H) ∈ (A.algebras I).commutant) ∧
    ∀ m : PSL, ∃ g : circleDiffeoGroup, (∀ p, g.val p = m • p) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (U g : H →L[ℂ] H) = z • (U₀ m : H →L[ℂ] H)

theorem LocalMobiusNet.isDiffeomorphismCovariant_iff (A : LocalMobiusNet H) :
    A.IsDiffeomorphismCovariant ↔ A.toCircleNet.IsDiffeomorphismCovariant A.U := Iff.rfl

/-- G18 without positive energy. -/
theorem CircleNet.IsDiffeomorphismCovariant.isStronglyAdditive [TopologicalSpace.SeparableSpace H]
    {A : CircleNet H} {U : PSL →* unitary (H →L[ℂ] H)} (hU : A.IsMobiusCovariant U)
    (hA : A.IsDiffeomorphismCovariant U) (hd : A.IsHaagDual) (hc : A.HasCyclicSeparatingVacuum)
    (hf : ∀ (I : ProperArc), ∀ z ∈ A.algebras I, z ∈ (A.algebras I).commutant → ∃ c : ℂ, z = c • 1)
    (hs : A.HasSpatialSplit) (hi : A.HasFiniteIndexPair) : A.IsStronglyAdditive := sorry

/-! ## 2. Full nets -/

/-- The lifts of the Möbius maps of the circle to the line of angles: the universal cover. -/
def liftedMobiusGroup : Subgroup (ℝ ≃ₜ ℝ) where
  carrier := {φ | IsLiftedMobius φ}
  one_mem' := sorry
  mul_mem' := sorry
  inv_mem' := sorry

/-- Uniform convergence on compact sets. -/
instance : TopologicalSpace liftedMobiusGroup :=
  .induced (fun φ ↦ (⟨φ.val, φ.val.continuous⟩ : C(ℝ, ℝ))) inferInstance

/-- The rotation by `s`. -/
def liftedShift (s : ℝ) : liftedMobiusGroup := ⟨Homeomorph.addRight s, sorry⟩

/-- The lift of `x ↦ x + a` that fixes the angle `π`, which is the point at infinity. -/
theorem exists_liftedTranslate (a : ℝ) : ∃ φ : liftedMobiusGroup, φ.val Real.pi = Real.pi ∧
    ∀ θ, Circle.exp (φ.val θ) = netCayley (mobiusTranslate a • netCayley.symm (Circle.exp θ)) := sorry
noncomputable def liftedTranslate (a : ℝ) : liftedMobiusGroup := (exists_liftedTranslate a).choose

/-- A local Möbius-covariant net on the cylinder. A pair is (right light ray, left light ray). -/
structure MobiusCylinderNet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] extends CylinderNet H where
  U : liftedMobiusGroup × liftedMobiusGroup →* unitary (H →L[ℂ] H)
  stronglyContinuous : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ
  covariance : ∀ g, toCylinderNet.Implements (U g) g.1.val g.2.val
  /-- The spatial rotation by `2π` acts trivially. -/
  deck : U (liftedShift (-(2 * Real.pi)), liftedShift (2 * Real.pi)) = 1
  /-- The time translations of Minkowski space have a positive generator. -/
  positiveEnergy : HasUpperExtension fun a ↦ (U (liftedTranslate a, liftedTranslate a) : H →L[ℂ] H)
  vacuum_invariant : ∀ g, (U g : H →L[ℂ] H) vacuum = vacuum
  vacuum_cyclic : Dense ((fun T : H →L[ℂ] H ↦ T vacuum) ''
    Set.centralizer (Set.centralizer (⋃ O : DoubleCone, (algebras O : Set (H →L[ℂ] H)))))

namespace MobiusCylinderNet

def HasUniqueVacuum (A : MobiusCylinderNet H) : Prop :=
  ∀ ξ : H, (∀ g, (A.U g : H →L[ℂ] H) ξ = ξ) → ∃ z : ℂ, ξ = z • A.vacuum

/-- `X = exp(-(L₀ + L̄₀))` exists and all its positive powers have finite trace. -/
def HasTraceClassHeat (A : MobiusCylinderNet H) : Prop :=
  ∃ X : H →L[ℂ] H, 0 ≤ X ∧ X ≤ 1 ∧ Function.Injective X ∧
    (∀ s : ℝ, (A.U (liftedShift s, liftedShift s) : H →L[ℂ] H) = stripUnitary X s) ∧
    ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤

/-- The rotations of the time-zero circle, in turns. -/
noncomputable def spaceRotation (A : MobiusCylinderNet H) (x : ℝ) : unitary (H →L[ℂ] H) :=
  A.U (liftedShift (-(2 * Real.pi * x)), liftedShift (2 * Real.pi * x))

/-- The lifts of the smooth diffeomorphisms of the circle to the line of angles. -/
def _root_.CftAnyons.liftedDiffeoGroup : Subgroup (ℝ ≃ₜ ℝ) where
  carrier := {f | StrictMono f ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
    ∀ θ, f (θ + 2 * Real.pi) = f θ + 2 * Real.pi}
  one_mem' := sorry
  mul_mem' := sorry
  inv_mem' := sorry

/-- The representation extends to a projective one of the pairs of lifted diffeomorphisms, that is
continuous along smooth families, implements them, and is trivial where the pair is trivial. -/
def IsDiffeomorphismCovariant (A : MobiusCylinderNet H) : Prop :=
  ∃ V : liftedDiffeoGroup × liftedDiffeoGroup → unitary (H →L[ℂ] H),
    (∀ g, A.Implements (V g) g.1.val g.2.val) ∧
    (∀ g h, ∃ z : ℂ, ‖z‖ = 1 ∧ (V g : H →L[ℂ] H) * V h = z • (V (g * h) : H →L[ℂ] H)) ∧
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)) (F G : (Fin n → ℝ) → ℝ → ℝ)
        (h : S → liftedDiffeoGroup × liftedDiffeoGroup),
      (∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t) ∧
        ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ G p.1 p.2) (s, t)) →
      (∀ (s : S) (t : ℝ), (h s).1.val t = F s t ∧ (h s).2.val t = G s t) →
      ∀ ξ η : H, Continuous fun s : S ↦ ‖inner ℂ η ((V (h s) : H →L[ℂ] H) ξ)‖) ∧
    (∀ (g : liftedDiffeoGroup × liftedDiffeoGroup) (O : DoubleCone),
      (∀ x ∈ (O : Set (ℝ × ℝ)), (g.1.val x.1, g.2.val x.2) = x) →
      (V g : H →L[ℂ] H) ∈ (A.algebras O).commutant) ∧
    ∀ m : liftedMobiusGroup × liftedMobiusGroup, ∃ g : liftedDiffeoGroup × liftedDiffeoGroup,
      g.1.val = m.1.val ∧ g.2.val = m.2.val ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (V g : H →L[ℂ] H) = z • (A.U m : H →L[ℂ] H)

/-! ## 3. Statements -/

/-- Haag duality on the cylinder, seen at time zero. -/
theorem isHaagDual (A : MobiusCylinderNet H) : A.timeZeroNet.IsHaagDual := sorry

theorem hasCyclicSeparatingVacuum (A : MobiusCylinderNet H) :
    A.timeZeroNet.HasCyclicSeparatingVacuum := sorry

theorem HasUniqueVacuum.exists_eq_smul_one {A : MobiusCylinderNet H} (hA : A.HasUniqueVacuum)
    (O : DoubleCone) {z : H →L[ℂ] H} (hz : z ∈ A.algebras O) (hz' : z ∈ (A.algebras O).commutant) :
    ∃ c : ℂ, z = c • 1 := sorry

theorem hasSpatialSplit_of_heat (A : MobiusCylinderNet H) (hA : A.HasUniqueVacuum)
    (hh : A.HasTraceClassHeat) : A.timeZeroNet.HasSpatialSplit := sorry

theorem hasSplitProperty_of_heat (A : MobiusCylinderNet H) (hA : A.HasUniqueVacuum)
    (hh : A.HasTraceClassHeat) : A.timeZeroNet.HasSplitProperty := sorry

/-- The diagonal Möbius group and the diagonal diffeomorphisms at time zero. -/
theorem exists_timeZero_mobius (A : MobiusCylinderNet H) : ∃ U₀ : PSL →* unitary (H →L[ℂ] H),
    A.timeZeroNet.IsMobiusCovariant U₀ ∧ (∀ x : ℝ, U₀ (mobiusRot (2 * Real.pi * x)) = A.spaceRotation x) ∧
    (A.IsDiffeomorphismCovariant → A.timeZeroNet.IsDiffeomorphismCovariant U₀) := sorry

theorem exists_isCompletelyRationalVacuumNet (A : MobiusCylinderNet H) (hA : A.HasUniqueVacuum)
    (hd : A.IsDiffeomorphismCovariant) (hh : A.HasTraceClassHeat)
    (hi : A.timeZeroNet.HasFiniteIndexPair) :
    ∃ X : H →L[ℂ] H, IsCompletelyRationalVacuumNet A.timeZeroNet A.spaceRotation X ∧
      ∀ s : ℝ, (A.U (liftedShift s, liftedShift s) : H →L[ℂ] H) = stripUnitary X s := sorry


theorem heat_dynamics (A : MobiusCylinderNet H) (hA : A.HasUniqueVacuum)
    {X : H →L[ℂ] H} (hX : 0 ≤ X ∧ X ≤ 1 ∧ Function.Injective X ∧
    (∀ s : ℝ, (A.U (liftedShift s, liftedShift s) : H →L[ℂ] H) = stripUnitary X s) ∧
    ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤) : NetDynamics A.vacuum A.spaceRotation X := sorry
theorem rot (A : MobiusCylinderNet H) : A.timeZeroNet.IsRotationCovariant A.spaceRotation where
  map_zero := by
    have h : ((liftedShift (-(2 * Real.pi * 0)), liftedShift (2 * Real.pi * 0)) :
        liftedMobiusGroup × liftedMobiusGroup) = 1 := by
      refine Prod.ext ?_ ?_ <;> (apply Subtype.ext; ext x; simp [liftedShift])
    rw [spaceRotation, h, map_one]
  map_add x y := by
    rw [spaceRotation, spaceRotation, spaceRotation, ← map_mul]
    congr 1
    refine Prod.ext ?_ ?_ <;> (apply Subtype.ext; ext t; simp [liftedShift]; ring)
  map_one := by rw [spaceRotation, mul_one]; exact A.deck
  continuous ξ := sorry
  vacuum x := A.vacuum_invariant _
  covariant x I := by
    refine A.toCylinderNet.timeZeroNet_covariant_of_implements ?_ I
    have h := A.covariance (liftedShift (-(2 * Real.pi * x)), liftedShift (2 * Real.pi * x))
    have e : (fun θ : ℝ ↦ θ - 2 * Real.pi * x) = (liftedShift (-(2 * Real.pi * x))).val :=
      funext fun θ ↦ sub_eq_add_neg _ _
    rw [e]
    exact h

theorem parts (A : MobiusCylinderNet H) (hA : A.HasUniqueVacuum)
    (hd : A.IsDiffeomorphismCovariant) (hh : A.HasTraceClassHeat)
    (hi : A.timeZeroNet.HasFiniteIndexPair) :
    ∃ X : H →L[ℂ] H, IsCompletelyRationalVacuumNet A.timeZeroNet A.spaceRotation X ∧
      ∀ s : ℝ, (A.U (liftedShift s, liftedShift s) : H →L[ℂ] H) = stripUnitary X s := by
  obtain ⟨X, hX⟩ := id hh
  have dyn := heat_dynamics A hA hX
  have := dyn.separableSpace
  obtain ⟨U₀, hU, -, hD⟩ := A.exists_timeZero_mobius
  have hD := hD hd
  obtain ⟨V, hV, hVc, -⟩ := id hD
  obtain ⟨I₁, I₂, h₁, h₂, hdis, hfin⟩ := id hi
  refine ⟨X, ⟨dyn, rot A, A.isHaagDual, ?_, ⟨V, hV, hVc⟩, A.hasSplitProperty_of_heat hA hh, ?_⟩, hX.2.2.2.1⟩
  · exact CircleNet.IsDiffeomorphismCovariant.isStronglyAdditive hU hD A.isHaagDual A.hasCyclicSeparatingVacuum
      (fun I z hz hz' ↦ hA.exists_eq_smul_one I.timeZeroCone hz hz')
      (A.hasSpatialSplit_of_heat hA hh) hi
  · exact CircleNet.hasFiniteTwoIntervalIndex_of_pair hV h₁ h₂ hdis hfin

theorem cov (A : MobiusCylinderNet H) : A.toCylinderNet.IsMobiusCovariant := by
  intro φR φL hR hL
  have key {φ : ℝ → ℝ} (h : IsLiftedMobius φ) : ∃ f : liftedMobiusGroup, (f.val : ℝ → ℝ) = φ :=
    ⟨⟨(h.strictMono_and_periodic.1.orderIsoOfSurjective φ h.strictMono_and_periodic.2.1).toHomeomorph,
      show IsLiftedMobius _ from h⟩, rfl⟩
  obtain ⟨f, rfl⟩ := key hR
  obtain ⟨g, rfl⟩ := key hL
  exact ⟨A.U (f, g), A.covariance (f, g)⟩
end MobiusCylinderNet
end CftAnyons

namespace CategoryTheory.Center
open CftAnyons

/-- The full case. -/
theorem uniformInverse_full
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : MobiusCylinderNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.HasTraceClassHeat → A.timeZeroNet.HasFiniteIndexPair →
        ∃ X : H →L[ℂ] H,
          (∀ s : ℝ, (A.U (liftedShift s, liftedShift s) : H →L[ℂ] H) = stripUnitary X s) ∧
          HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.timeZeroNet A.spaceRotation X ∧
          ∀ O : DoubleCone, (A.algebras O : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
            (⋃ (s : ℝ) (I : ProperArc)
              (_ : closure ((· + (s, s)) '' (I.timeZeroCone : Set (ℝ × ℝ))) ⊆ O),
              (fun Z : H →L[ℂ] H ↦ stripUnitary X s * Z * star (stripUnitary X s)) ''
                (A.timeZeroNet.algebras I : Set (H →L[ℂ] H)))) := by
  obtain ⟨D', P, hP, hc, -, h⟩ := uniformInverse_completelyRational.{v, u, w} u
  refine ⟨D', P, hP, hc, fun {H} _ _ _ A hA hd hh hi ↦ ?_⟩
  obtain ⟨X, hX, hs⟩ := MobiusCylinderNet.parts A hA hd hh hi
  refine ⟨X, hs, h A.toCylinderNet A.spaceRotation X hX A.cov fun s ↦ ?_⟩
  rw [← hs s]
  exact A.covariance (liftedShift s, liftedShift s)
end CategoryTheory.Center
