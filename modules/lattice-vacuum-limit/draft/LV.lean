import VTF
import LimA

/-! Draft of `lattice-vacuum-limit`: the lattice half of L94 §1 on the actual rings. -/

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

noncomputable section
universe v u
namespace CategoryTheory.Center
open CftAnyons.UnitChart
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The number of sites of ring `k`: `n k` groups of `R k` blocks of `m k` sites. `db: lattice-schedule` -/
abbrev LatticeSchedule.size {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c) (k : ℕ) : ℕ :=
  n k * (W.R k * W.m k)

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
theorem LatticeSchedule.size_pos {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c) (k : ℕ)
    [NeZero (n k)] : 0 < W.size k :=
  Nat.mul_pos (NeZero.pos (n k)) (Nat.mul_pos (two_pos.trans_le (W.two_le_R k)) (W.m_pos k))

/-- The lattice models of L94 §1 for a finite spin tower: the neutral rings of a site `Y` with their stage
isometries, the unital embeddings of the stage algebras, the algebras of the arcs and one Hamiltonian for every
ring, which is the clock Hamiltonian of the spin energy at every puncture at once, a sum of self-adjoint terms on
two neighbouring blocks, and invariant under the rotation by one group.
`db: lattice-vacuum-model` (proposed) -/
structure LatticeVacuumModel (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (W : LatticeSchedule Y T.n T.d T.c) where
  /-- The rings with their stage isometries and the comparisons with the net. -/
  tower : StageTower (fun k ↦ NeutralRing C Y (W.size k)) H
  /-- The embeddings of the stage algebras. -/
  α : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] StageAlgebra C Y (W.size (k + 1))
  injective_α : ∀ k, Function.Injective (α k)
  /-- The stage isometries intertwine them. -/
  intertwine : ∀ k a, stageProjection Y _ (α k a) ∘L (tower.V k).toContinuousLinearMap =
    (tower.V k).toContinuousLinearMap ∘L stageProjection Y _ a
  /-- The algebras of the arcs, with eventual locality of the embeddings. -/
  loc : (stageObservables tower α injective_α intertwine).Local
  /-- The Hamiltonians. -/
  h : ∀ k, StageAlgebra C Y (W.size k)
  Λ_eq : ∀ k, tower.Λ k = siteCode (W.copies k) ∘L T.T k
  V_comp : ∀ k, (tower.V k).toContinuousLinearMap ∘L siteCode (W.copies k) =
    siteCode (W.copies (k + 1)) ∘L (T.circuit k).op
  arc_eq : ∀ k I, haveI : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
    loc.arc k I = latticeArc Y Y' (W.size k) I
  isSelfAdjoint : ∀ k, IsSelfAdjoint (h k)
  isSiteHamiltonian : ∀ k, IsSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
    (Nat.mul_assoc _ _ _) (W.copies k) (T.K k) (h k)
  /-- Locality: one self-adjoint term on every two neighbouring blocks. -/
  terms : ∀ k, haveI : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
    ∃ (h2 : 2 * W.m k + (W.size k - 2 * W.m k) = W.size k)
      (x : Fin (T.n k * W.R k) → StageAlgebra C Y (W.size k)), h k = ∑ i, x i ∧
      ∀ i, IsSelfAdjoint (x i) ∧ x i ∈ stageArc Y Y' h2 ((i.val * W.m k : ℕ) : ZMod (W.size k))
  /-- Period one group, at every puncture. -/
  period : ∀ k (p : Puncture C), Commute
    (ringOp p.dual (ringRotation p.obj.obj Y Y' (W.size k)).toLinearMap ^ (W.R k * W.m k))
    (block ((stageEquiv Y _ (h k) : naturalFamilyAlgebra C Y (W.size k)) : PunctureSum C Y _ →L[ℂ] _) p p)

/-- The observable tower of a lattice vacuum model. `db: lattice-vacuum-model` -/
abbrev LatticeVacuumModel.obs {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
    {W : LatticeSchedule Y T.n T.d T.c} (𝓛 : LatticeVacuumModel Y Y' T W) : 𝓛.tower.Observables :=
  stageObservables 𝓛.tower 𝓛.α 𝓛.injective_α 𝓛.intertwine

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- `sizes`. The rings grow, a term covers `2 m = O(log M)` sites and a vanishing part of the circle. -/
theorem LatticeSchedule.sizes {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c)
    (hn : 2 ≤ n 0) (hn2 : ∀ k, n (k + 1) = 2 * n k) :
    StrictMono W.size ∧ (∀ k, ((2 * W.m k : ℕ) : ℝ) ≤ 2 * W.logBound * (1 + Real.log (W.size k))) ∧
      Tendsto (fun k ↦ ((2 * W.m k : ℕ) : ℝ) / W.size k) atTop (𝓝 0) := by
  have hn0 (k) : k + 2 ≤ n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [hn2]; omega
  have hR (k) := W.two_le_R k
  have hm (k) := W.m_pos k
  refine ⟨strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · change n k * (W.R k * W.m k) < n (k + 1) * (W.R (k + 1) * W.m (k + 1))
    have h := Nat.mul_lt_mul_of_pos_left (W.size_lt k) (show 0 < n k by linarith [hn0 k])
    rw [hn2]
    nlinarith
  · have h1 : (0 : ℝ) < (n k * W.R k : ℕ) := by
      exact_mod_cast Nat.mul_pos (show 0 < n k by linarith [hn0 k]) (show 0 < W.R k by linarith [hR k])
    have h2 : ((n k * W.R k : ℕ) : ℝ) ≤ (W.size k : ℕ) := by
      exact_mod_cast show n k * W.R k ≤ n k * (W.R k * W.m k) by
        rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (hm k)
    have h3 := Real.log_le_log h1 h2
    have h4 := mul_le_mul_of_nonneg_left h3 W.logBound_pos.le
    have h5 := W.m_le k
    push_cast at *
    linarith
  · refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : 0 < W.size k := Nat.mul_pos (show 0 < n k by linarith [hn0 k])
      (Nat.mul_pos (show 0 < W.R k by linarith [hR k]) (hm k))
    rw [div_le_div_iff₀ (by exact_mod_cast h1) (by positivity)]
    have : 2 * W.m k * (k + 1) ≤ 1 * W.size k := by
      change _ ≤ 1 * (n k * (W.R k * W.m k))
      calc 2 * W.m k * (k + 1) ≤ (W.R k * W.m k) * n k :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (hR k)) (by linarith [hn0 k])
        _ = _ := by ring
    exact_mod_cast this

/-- An element of the stage algebra is the rotation of the ring by one site if it is the ring rotation at every
puncture. `db: stage-rotation` (proposed) -/
def IsStageRotation (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) (ρ : unitary (StageAlgebra C Y M)) :
    Prop :=
  ∀ p : Puncture C, block ((stageEquiv Y M (ρ : StageAlgebra C Y M) : naturalFamilyAlgebra C Y M) :
      PunctureSum C Y M →L[ℂ] PunctureSum C Y M) p p =
    ringOp p.dual (ringRotation p.obj.obj Y Y' M).toLinearMap

private theorem bend_source' {z₁ z₂ : Center C} (h : z₁ ⟶ z₂) (Y Y' V : C)
    [ExactPairing Y Y'] (f : z₂.1 ⟶ Y ⊗ V) :
    bend ℂ z₁ Y Y' V (h.f ≫ f) = h.f ≫ bend ℂ z₂ Y Y' V f := by
  calc
    _ = 𝟙 z₁.1 ⊗≫ z₁.1 ◁ (ε_ Y Y')† ⊗≫
        ((z₁.2.β Y').hom ≫ Y' ◁ h.f ≫ bendLeft Y' f) ▷ Y := by
      rw [← bendLeft_comp]
      rfl
    _ = 𝟙 z₁.1 ⊗≫ (z₁.1 ◁ (ε_ Y Y')† ≫ h.f ▷ (Y' ⊗ Y)) ⊗≫
        ((z₂.2.β Y').hom ≫ bendLeft Y' f) ▷ Y := by
      rw [← h.comm_assoc]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      change _ = h.f ≫ (𝟙 z₂.1 ⊗≫ z₂.1 ◁ (ε_ Y Y')† ⊗≫
        ((z₂.2.β Y').hom ≫ bendLeft Y' f) ▷ Y)
      monoidal

private theorem ringRotation_symm_source' {z₁ z₂ : Center C} (h : z₁ ⟶ z₂) (Y Y' : C)
    [ExactPairing Y Y'] (M : ℕ) (f : z₂.1 ⟶ tensorPow Y M) :
    (ringRotation z₁ Y Y' M).symm (h.f ≫ f) = h.f ≫ (ringRotation z₂ Y Y' M).symm f := by
  cases M with
  | zero => rfl
  | succ m =>
    rw [ringRotation_succ_symm_apply, ringRotation_succ_symm_apply]
    exact (congrArg (· ≫ _) (bend_source' h Y Y' (tensorPow Y m) f)).trans (Category.assoc ..)

private theorem ringRotation_source' {z₁ z₂ : Center C} (h : z₁ ⟶ z₂) (Y Y' : C)
    [ExactPairing Y Y'] (M : ℕ) (f : z₂.1 ⟶ tensorPow Y M) :
    ringRotation z₁ Y Y' M (h.f ≫ f) = h.f ≫ ringRotation z₂ Y Y' M f := by
  apply (ringRotation z₁ Y Y' M).symm.injective
  rw [LinearEquiv.symm_apply_apply, ringRotation_symm_source', LinearEquiv.symm_apply_apply]

private theorem stage_ext {Y : C} {M : ℕ} {S S' : StageAlgebra C Y M}
    (h : ∀ p : Puncture C, block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p =
      block ((stageEquiv Y M S' : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p) : S = S' := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine norm_le_of_blocks _ fun p ↦ (norm_le_zero_iff.2 ?_)
  rw [map_sub]
  change block ((stageEquiv Y M S : PunctureSum C Y M →L[ℂ] _) - (stageEquiv Y M S' : PunctureSum C Y M →L[ℂ] _)) p p = 0
  refine Eq.trans ?_ (sub_eq_zero.2 (h p))
  rfl

/-- `exists` (module `stage-rotation`). The rotation of the ring by one site is an element of the stage algebra: at every puncture
it is the ring rotation. -/
theorem exists_stageRotation (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) :
    ∃! ρ : unitary (StageAlgebra C Y M), IsStageRotation Y Y' M ρ := by
  let B (p : Puncture C) : RingSpace p.obj.obj p.dual Y M →L[ℂ] RingSpace p.obj.obj p.dual Y M :=
    ringOp p.dual (ringRotation p.obj.obj Y Y' M).toLinearMap
  have hB (p) : B p ∈ unitary _ := ringOp_ringRotation_mem_unitary p.obj.obj p.obj.property p.dual Y Y' M
  have hB1 (p) : ‖B p‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self (B p)).2 (hB p).1 x, one_mul]
  let A : PunctureSum C Y M →L[ℂ] PunctureSum C Y M := lp.diagonal B zero_le_one hB1
  have hs (p) : block A p p = B p := lp.operatorBlock_diagonal_same B zero_le_one hB1 p
  have hne (p q) (h : p ≠ q) : block A p q = 0 := lp.operatorBlock_diagonal_ne B zero_le_one hB1 h
  have hA : A ∈ naturalFamilyAlgebra C Y M := mem_naturalFamilyAlgebra_iff.2 ⟨hne, fun p q φ f ↦ by
    rw [hs, hs]
    exact ringRotation_source' φ.hom Y Y' M f⟩
  let S : StageAlgebra C Y M := (stageEquiv Y M).symm ⟨A, hA⟩
  have hS : stageEquiv Y M S = ⟨A, hA⟩ := (stageEquiv Y M).apply_symm_apply _
  have hstar (p q) (h : p ≠ q) : block (star A) p q = 0 := by
    rw [block_star, hne q p h.symm]; exact map_zero _
  have hSu : S ∈ unitary (StageAlgebra C Y M) := by
    rw [Unitary.mem_iff]
    constructor
    · refine stage_ext fun p ↦ ?_
      rw [map_mul, map_star, map_one, hS]
      change block (star A * A) p p = block 1 p p
      rw [block_mul _ _ _ _ hne, block_star, hs, block_one]
      exact (hB p).1
    · refine stage_ext fun p ↦ ?_
      rw [map_mul, map_star, map_one, hS]
      change block (A * star A) p p = block 1 p p
      rw [block_mul _ _ _ _ hstar, block_star, hs, block_one]
      exact (hB p).2
  refine ⟨⟨S, hSu⟩, fun p ↦ ?_, fun ρ hρ ↦ Subtype.ext (stage_ext fun p ↦ ?_)⟩
  · change block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p = _
    rw [hS]; exact hs p
  · rw [hρ p]
    change _ = block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p
    rw [hS]; exact (hs p).symm

/-- `limit`. The lattice half of the common vacuum theorem L94 §1. For a net with its rotations and heat, a finite
spin tower with at least two bins, a site in the unitary centre with a standard dual and a central vacancy, and a
schedule, there is a lattice vacuum model, and its Hamiltonians have the net as vacuum scaling limit. The rotations
by whole groups converge to the rotations of the net. -/
theorem exists_latticeVacuumLimit (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (hdyn : NetDynamics A.vacuum Rot X)
    (hRot : A.IsRotationCovariant Rot) (hHaag : A.IsHaagDual) (hinner : A.IsInnerContinuous)
    (T : FiniteSpinTower A Rot X) (hn : 2 ≤ T.n 0) (W : LatticeSchedule D.obj.1 T.n T.d T.c) :
    ∃ (𝓛 : LatticeVacuumModel D.obj.1 D'.obj.1 T W)
      (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (j : ∀ k, NeutralRing C D.obj.1 (W.size k) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
      (σ : ∀ k, StageAlgebra C D.obj.1 (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
      𝓛.loc.Represents A ∧ (∀ k, Function.Surjective (𝓛.obs.π k)) ∧
      IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ ∧
      ∃ ρ : ∀ k, unitary (StageAlgebra C D.obj.1 (W.size k)),
        (∀ k, IsStageRotation D.obj.1 D'.obj.1 (W.size k) (ρ k)) ∧
        ∀ (q : ℕ → ℤ) (u : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / T.n k)) atTop (𝓝 u) → ∀ ξ,
          let r := fun k ↦ (((ρ k ^ (W.R k * W.m k)) ^ q k : unitary (StageAlgebra C D.obj.1 (W.size k))) :
            StageAlgebra C D.obj.1 (W.size k))
          Tendsto (fun k ↦ j k (stageProjection D.obj.1 _ (r k) (adjoint (j k).toContinuousLinearMap (J ξ))))
            atTop (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) ∧
          Tendsto (fun k ↦ σ k (r k) (J ξ)) atTop (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) := by
  have hX := hdyn.extendedTraceNorm_rpow_ne_top
  obtain ⟨S, α, hα, hV, L, h, δ, hΛ, hVC, hsurj, hL, hrep, hs, hh, hterms, hper, hrot, hheat, -, -, hδ, hδ1, -⟩ :=
    exists_latticeVectorTower D D' hD i hi T hn hX W
  let 𝓛 : LatticeVacuumModel D.obj.1 D'.obj.1 T W := ⟨S, α, hα, hV, L, h, hΛ, hVC, hL, hs, hh, hterms, hper⟩
  obtain ⟨G, _, _, _, j, J, σ, Q⟩ := exists_isVacuumScalingLimit L h A hdyn hHaag hinner hrep
    hheat (fun t ht ↦ by
      obtain ⟨c, hc⟩ := hδ.bddAbove_range
      exact ⟨Real.exp (t * c), fun k ↦ (hδ1 k t ht.le).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hc ⟨k, rfl⟩) ht.le))⟩)
  have hex (k) := (exists_stageRotation D.obj.1 D'.obj.1 (W.size k)).exists
  choose ρ hρ using hex
  refine ⟨𝓛, G, _, _, _, j, J, σ, hrep, hsurj, Q, ρ, hρ, fun q u hq ξ ↦ ?_⟩
  refine Q.tendsto_rotation hRot (fun k ↦ ρ k ^ (W.R k * W.m k)) (fun k ↦ 1 / T.n k) (fun k ↦ ?_) q u hq ξ
  have h2 : stageProjection D.obj.1 (W.size k) (ρ k : StageAlgebra C D.obj.1 (W.size k)) =
      ringOp Puncture.unit.dual
        (ringRotation Puncture.unit.obj.obj D.obj.1 D'.obj.1 (W.size k)).toLinearMap := by
    rw [stageProjection_apply]
    exact hρ k Puncture.unit
  change stageProjection D.obj.1 _ ((ρ k ^ (W.R k * W.m k) : unitary _) : StageAlgebra C D.obj.1 _) ∘L S.Λ k =
    S.Λ k ∘L _
  rw [SubmonoidClass.coe_pow, map_pow, h2]
  exact (hrot k).2

/-- `site`. A unit site has a dual in the unitary centre, chosen before any net. -/
theorem UnitSite.exists_standardDual (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), letI := P; IsCentralPairing u.unitaryObj D' := by
  obtain ⟨E', P, hP⟩ := hasStandardDuals (C := C) u.obj.1
  let _ := P
  let _ := hP
  obtain ⟨e', he', -, Q, hQ1, hQ2⟩ := HalfBraiding.exists_dual (E := u.obj.1) (E' := E') u.obj.2 u.isUnitary
  exact ⟨⟨⟨E', e'⟩, he'⟩, P, hP, ⟨⟨Q.coevaluation.hom, hQ1⟩, ⟨Q.evaluation.hom, hQ2⟩⟩⟩

/-- `ready`. For a unit site, chosen before the net, every net with a finite spin tower has a finite spin tower
and a schedule to which `limit` applies, with `n² ≤ c` for the width of L57 §4. -/
theorem UnitSite.exists_schedule_tower (u : UnitSite C) {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hT : Nonempty (FiniteSpinTower A Rot X)) :
    ∃ T : FiniteSpinTower A Rot X, 2 ≤ T.n 0 ∧ (∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) ∧
      Nonempty (LatticeSchedule u.unitaryObj.obj.1 T.n T.d T.c) := by
  obtain ⟨T, hn, hc⟩ := hT.some.exists_ready
  have hn' (k : ℕ) : 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  exact ⟨T, hn, hc, u.nonempty_latticeSchedule T.n T.d hn' T.c⟩

/-- The lattice half of L94 §1 for one net `A` and one site `Y` with dual `Y'`: a finite spin tower with `n² ≤ c`, a
schedule and a lattice vacuum model that represents the net, whose vacuum scaling limit is the net, and whose
rotations by whole groups converge to those of the net, on the rings and in the representation.
`db: lattice-realisation` (proposed) -/
def IsLatticeRealised (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (A : CircleNet H)
    (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H) : Prop :=
  ∃ (T : FiniteSpinTower A Rot X) (W : LatticeSchedule Y T.n T.d T.c) (𝓛 : LatticeVacuumModel Y Y' T W)
    (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
    (σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
    2 ≤ T.n 0 ∧ (∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) ∧ 𝓛.loc.Represents A ∧
    (∀ k, Function.Surjective (𝓛.obs.π k)) ∧ IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ ∧
    ∃ ρ : ∀ k, unitary (StageAlgebra C Y (W.size k)), (∀ k, IsStageRotation Y Y' (W.size k) (ρ k)) ∧
      ∀ (q : ℕ → ℤ) (u : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / T.n k)) atTop (𝓝 u) → ∀ ξ,
        let r := fun k ↦ (((ρ k ^ (W.R k * W.m k)) ^ q k : unitary (StageAlgebra C Y (W.size k))) :
          StageAlgebra C Y (W.size k))
        Tendsto (fun k ↦ j k (stageProjection Y _ (r k) (adjoint (j k).toContinuousLinearMap (J ξ))))
          atTop (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) ∧
        Tendsto (fun k ↦ σ k (r k) (J ξ)) atTop (𝓝 (J ((Rot u : H →L[ℂ] H) ξ)))

/-- `uniform`. The lattice half with its order of choices: every unit site has a dual, chosen before any net, such
that every net with rotations, a heat, Haag duality, inner continuity and a finite spin tower is realised on that
site. Unit sites exist in every unitary fusion category (`UnitSite.exists_power_eq_one`). -/
theorem UnitSite.exists_dual_forall_isLatticeRealised (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P),
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}, NetDynamics A.vacuum Rot X →
        A.IsRotationCovariant Rot → A.IsHaagDual → A.IsInnerContinuous → Nonempty (FiniteSpinTower A Rot X) →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X := by
  obtain ⟨D', P, hP, hD⟩ := u.exists_standardDual
  refine ⟨D', P, hP, fun hdyn hRot hHaag hinner hT ↦ ?_⟩
  obtain ⟨T, hn, hc, ⟨W⟩⟩ := u.exists_schedule_tower hT
  obtain ⟨𝓛, G, i1, i2, i3, j, J, σ, h1, h2, h, hr⟩ := exists_latticeVacuumLimit u.unitaryObj D' hD
    u.vacancy u.isCentralVacancy hdyn hRot hHaag hinner T hn W
  exact ⟨T, W, 𝓛, G, i1, i2, i3, j, J, σ, hn, hc, h1, h2, h, hr⟩

end CategoryTheory.Center

#print axioms CategoryTheory.Center.UnitSite.exists_dual_forall_isLatticeRealised
#print axioms CftAnyons.exists_isVacuumScalingLimit
