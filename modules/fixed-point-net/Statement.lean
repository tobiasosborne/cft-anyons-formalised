module

public import CftAnyons.Results.Fusion.ConformalNetHypotheses
public import CftAnyons.Results.Nets.MajoranaCompletelyRational

/-!
# G10: the net of fixed points of a finite group. Draft of the statements.

Not part of the library. `exists_fixedPointNet` and `exists_multiplet_symmetries` are open (`sorry`).
Everything after them is derived.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ExactPairing Set

universe v u w

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- New entry `net-symmetry-group`. A group `G` of unitaries is a symmetry group of the net `A` if
its members fix the vacuum, map every arc algebra into itself and commute with the Möbius
representation. -/
structure LocalMobiusNet.IsSymmetryGroup (A : LocalMobiusNet H)
    (G : Subgroup (unitary (H →L[ℂ] H))) : Prop where
  vacuum : ∀ u ∈ G, (u : H →L[ℂ] H) A.vacuum = A.vacuum
  conj_mem : ∀ u ∈ G, ∀ I : ProperArc, ∀ a ∈ A.algebras I,
    (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ A.algebras I
  commute : ∀ u ∈ G, ∀ m : PSL, Commute (u : H →L[ℂ] H) (A.U m : H →L[ℂ] H)

/-- New entry `fixed-point-net`. `B` is the net of fixed points of `G` in `A`, on the space `K` of
the invariant vectors, which `j` includes in `H`: the algebra of an arc consists of the restrictions
to `K` of the operators of `A` that commute with `G`. -/
structure IsFixedPointNet (A : LocalMobiusNet H) (G : Subgroup (unitary (H →L[ℂ] H)))
    (j : K →ₗᵢ[ℂ] H) (B : LocalMobiusNet K) : Prop where
  range : Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}
  mem_algebras : ∀ (I : ProperArc) (T : K →L[ℂ] K), T ∈ B.algebras I ↔
    ∃ a ∈ A.algebras I, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = a (j ξ)
  map_U : ∀ (m : PSL) (ξ : K), j ((B.U m : K →L[ℂ] K) ξ) = (A.U m : H →L[ℂ] H) (j ξ)
  map_vacuum : j B.vacuum = A.vacuum

/-- New entry `equivariant-diffeomorphism-covariance`. The net is diffeomorphism covariant
(`IsDiffeomorphismCovariant`) with implementers that commute with every member of `G` up to a phase. -/
def LocalMobiusNet.IsDiffeomorphismCovariantWith (A : LocalMobiusNet H)
    (G : Subgroup (unitary (H →L[ℂ] H))) : Prop :=
  ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
    LocalImplementers A.toCircleNet circleDiffeoGroup U ∧ IsProjectivelyContinuous U ∧
    (∀ (g : circleDiffeoGroup) (I : ProperArc), (∀ p ∈ (I : Set (OnePoint ℝ)), g.val p = p) →
      (U g : H →L[ℂ] H) ∈ (A.algebras I).commutant) ∧
    (∀ m : PSL, ∃ g : circleDiffeoGroup, (∀ p, g.val p = m • p) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ (U g : H →L[ℂ] H) = z • (A.U m : H →L[ℂ] H)) ∧
    ∀ u ∈ G, ∀ g, ∃ z : ℂ, ‖z‖ = 1 ∧
      (u : H →L[ℂ] H) * (U g : H →L[ℂ] H) = z • ((U g : H →L[ℂ] H) * (u : H →L[ℂ] H))

/-- For the trivial group this is diffeomorphism covariance. -/
theorem LocalMobiusNet.isDiffeomorphismCovariantWith_bot {A : LocalMobiusNet H} :
    A.IsDiffeomorphismCovariantWith ⊥ ↔ A.IsDiffeomorphismCovariant := by
  refine exists_congr fun U ↦ ⟨fun ⟨h₁, h₂, h₃, h₄, _⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦
    ⟨h₁, h₂, h₃, h₄, fun u hu g ↦ ⟨1, by simp, ?_⟩⟩⟩
  rw [Subgroup.mem_bot.1 hu]
  simp

/-- **The theorem.** The fixed points of a finite group of symmetries of a completely rational
conformal net with trace-class heat form a net with the same properties. -/
theorem exists_fixedPointNet (A : LocalMobiusNet H)
    (hvac : A.HasUniqueVacuum) (hrat : A.IsCompletelyRational)
    (htr : HasTraceClassRotationHeat A.U) (hhaag : A.toCircleNet.IsHaagDual)
    (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G] (hG : A.IsSymmetryGroup G)
    (hdiff : A.IsDiffeomorphismCovariantWith G)
    (j : K →ₗᵢ[ℂ] H) (hj : Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) :
    ∃ B : LocalMobiusNet K, IsFixedPointNet A G j B ∧
      B.HasUniqueVacuum ∧ B.IsDiffeomorphismCovariant ∧ B.IsCompletelyRational ∧
      HasTraceClassRotationHeat B.U ∧ B.toCircleNet.IsHaagDual ∧
      (Module.finrank ℂ H ≠ 1 →
        ∀ I : ProperArc, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b) := by
  sorry

/-- Derived: the net of fixed points satisfies the hypotheses in the form of the list of L94. -/
theorem exists_fixedPointNet_isCompletelyRationalVacuumNet (A : LocalMobiusNet H)
    (hvac : A.HasUniqueVacuum) (hrat : A.IsCompletelyRational)
    (htr : HasTraceClassRotationHeat A.U) (hhaag : A.toCircleNet.IsHaagDual)
    (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G] (hG : A.IsSymmetryGroup G)
    (hdiff : A.IsDiffeomorphismCovariantWith G)
    (j : K →ₗᵢ[ℂ] H) (hj : Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) :
    ∃ (B : LocalMobiusNet K) (Y : K →L[ℂ] K), IsFixedPointNet A G j B ∧
      IsCompletelyRationalVacuumNet B.toCircleNet (fun x ↦ B.U (mobiusRot (2 * Real.pi * x))) Y ∧
      ∀ t : ℝ, (B.U (mobiusRot t) : K →L[ℂ] K) = stripUnitary Y t := by
  obtain ⟨B, hB, h₁, h₂, h₃, h₄, h₅, -⟩ :=
    exists_fixedPointNet A hvac hrat htr hhaag G hG hdiff j hj
  obtain ⟨Y, -, hY, hs⟩ := B.exists_isCompletelyRationalVacuumNet h₁ h₂ h₃ h₄ h₅
  exact ⟨B, Y, hB, hY, hs⟩

/-! ### Real fermions -/

/-- To be proved on top of G4 (*multiplet*): a finite group of orthogonal matrices acts on the net of
the even part of the real fermions indexed by `ι`. `V` stands for `majoranaMultipletSpace ι`. -/
theorem exists_multiplet_symmetries (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    (V : Set (OnePoint ℝ) → ClosedSubmodule ℝ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2))
    (hV : ∀ S x, x ∈ V S ↔ ∀ i, x i ∈ majoranaSpace S)
    (O : Subgroup (Matrix.orthogonalGroup ι ℝ)) [Finite O] :
    ∃ (A : LocalMobiusNet H) (G : Subgroup (unitary (H →L[ℂ] H))),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I)) ∧ j A.vacuum = Ω ∧
      A.HasUniqueVacuum ∧ A.IsCompletelyRational ∧ HasTraceClassRotationHeat A.U ∧
      A.toCircleNet.IsHaagDual ∧ (∀ I, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) ∧
      Finite G ∧ A.IsSymmetryGroup G ∧
      (∀ u : unitary (H →L[ℂ] H), u ∈ G ↔ ∃ M ∈ O, ∃ W : F →L[ℂ] F, W Ω = Ω ∧
        (∀ f f' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
          (∀ i, f' i = ∑ k, (M.val i k : ℂ) • f k) → W * c f = c f' * W) ∧
        ∀ x, j ((u : H →L[ℂ] H) x) = W (j x)) ∧
      A.IsDiffeomorphismCovariantWith G := by
  sorry

/-- Derived: for every finite group `O` of orthogonal matrices, the part of the even net of the real
fermions indexed by `ι` that is invariant under `O` is a conformal net with all hypotheses of the
uniform inverse theorem, and its arc algebras are not commutative. -/
theorem exists_orthogonal_fixedPoint_example (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    (V : Set (OnePoint ℝ) → ClosedSubmodule ℝ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2))
    (hV : ∀ S x, x ∈ V S ↔ ∀ i, x i ∈ majoranaSpace S)
    (O : Subgroup (Matrix.orthogonalGroup ι ℝ)) [Finite O] :
    ∃ (A : LocalMobiusNet H) (G : Subgroup (unitary (H →L[ℂ] H)))
      (K : Submodule ℂ H) (_ : CompleteSpace K) (B : LocalMobiusNet K),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I)) ∧
      (∀ u : unitary (H →L[ℂ] H), u ∈ G ↔ ∃ M ∈ O, ∃ W : F →L[ℂ] F, W Ω = Ω ∧
        (∀ f f' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
          (∀ i, f' i = ∑ k, (M.val i k : ℂ) • f k) → W * c f = c f' * W) ∧
        ∀ x, j ((u : H →L[ℂ] H) x) = W (j x)) ∧
      IsFixedPointNet A G K.subtypeₗᵢ B ∧
      B.HasUniqueVacuum ∧ B.IsDiffeomorphismCovariant ∧ B.IsCompletelyRational ∧
      HasTraceClassRotationHeat B.U ∧ B.toCircleNet.IsHaagDual ∧
      ∀ I : ProperArc, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b := by
  obtain ⟨A, G, hA, -, hvac, hrat, htr, hhaag, hns, hfin, hG, hmem, hdiff⟩ :=
    exists_multiplet_symmetries ι hc hj V hV O
  let K : Submodule ℂ H := ⨅ u : G, LinearMap.eqLocus ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H).toLinearMap
    LinearMap.id
  have hK : (K : Set H) = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ} := by
    ext ξ
    simp [K, LinearMap.mem_eqLocus]
  have hcl : IsClosed (K : Set H) := by
    rw [hK, Set.ofPred_forall]
    refine isClosed_iInter fun u ↦ ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_eq (u : H →L[ℂ] H).continuous continuous_id
  have : CompleteSpace K := hcl.completeSpace_coe
  obtain ⟨B, hB, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_fixedPointNet A hvac hrat htr hhaag G hG hdiff
    K.subtypeₗᵢ (by rw [← hK]; simp)
  refine ⟨A, G, K, this, B, hA, hmem, hB, h₁, h₂, h₃, h₄, h₅, h₆ fun h1 ↦ ?_⟩
  -- on a line every operator is a scalar
  obtain ⟨a, -, ha⟩ := hns (Classical.arbitrary ProperArc)
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨z, hz⟩ := hv (a v)
  refine ha z (ContinuousLinearMap.ext fun w ↦ ?_)
  obtain ⟨t, rfl⟩ := hv w
  simp [← hz]

end CftAnyons

namespace CategoryTheory.Center

open CftAnyons

/-- Derived: the uniform inverse theorem for the net of fixed points. The dual of the unit site does
not depend on the net or the group. -/
theorem uniformInverse_fixedPointNet
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (s : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing s.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing s.unitaryObj D' ∧
      ∀ {H K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (A : LocalMobiusNet H)
        (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G] (j : K →ₗᵢ[ℂ] H),
        A.HasUniqueVacuum → A.IsCompletelyRational → HasTraceClassRotationHeat A.U →
        A.toCircleNet.IsHaagDual → A.IsSymmetryGroup G → A.IsDiffeomorphismCovariantWith G →
        Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ} →
        ∃ (B : LocalMobiusNet K) (Y : K →L[ℂ] K), IsFixedPointNet A G j B ∧
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace B.U n, Y ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          HasLatticeClauses s.unitaryObj.obj.1 D'.obj.1 B.toCircleNet
            (fun x ↦ B.U (mobiusRot (2 * Real.pi * x))) Y := by
  obtain ⟨D', P, hP, hc, h⟩ := uniformInverse_conformalNet.{v, u, w} s
  refine ⟨D', P, hP, hc, fun A G _ j hvac hrat htr hhaag hG hdiff hj ↦ ?_⟩
  obtain ⟨B, hB, h₁, h₂, h₃, h₄, h₅, -⟩ :=
    exists_fixedPointNet A hvac hrat htr hhaag G hG hdiff j hj
  obtain ⟨Y, hw, -, hY⟩ := h B h₁ h₂ h₃ h₄ h₅
  exact ⟨B, Y, hB, hw, hY⟩

end CategoryTheory.Center
