/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BandApproximation
public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.StaticRing

/-!
# Static vacuum models

The lattice side of the common vacuum theorem without a clock: the neutral rings of a static
schedule with the stage algebras, their arcs, and one nonnegative static Hamiltonian for every ring.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Topology

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The alphabets of a finite spin tower are not empty. -/
instance _root_.CftAnyons.FiniteSpinTower.neZero_d {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) :
    NeZero (T.d k) := ⟨(T.d_pos k).ne'⟩

/-- The numbers of a static tower along rings of `n k` groups with `d k` letters: `R k` blocks for
each group, `m k` sites for each block, the parameter `τ k` of the links, and unit copies in a block
for the letters of the chain. `db: static-schedule` -/
structure StaticSchedule (Y : C) (n d : ℕ → ℕ) [∀ k, NeZero (n k)] where
  /-- The number of blocks of a group. -/
  R : ℕ → ℕ
  /-- The number of sites of a block. -/
  m : ℕ → ℕ
  /-- The parameter of the links. -/
  τ : ℕ → ℝ
  two_le_R : ∀ k, 2 ≤ R k
  m_pos : ∀ k, 0 < m k
  τ_pos : ∀ k, 0 < τ k
  size_lt : ∀ k, m k * R k < 2 * m (k + 1) * R (k + 1)
  /-- The constant of the logarithmic bound on the number of sites of a block. -/
  logBound : ℝ
  logBound_pos : 0 < logBound
  m_le : ∀ k, (m k : ℝ) ≤ logBound * (1 + Real.log (n k * R k : ℕ))
  /-- The unit copies in a block, one for each letter of the chain. -/
  copies : ∀ k, ChainLetter (LinkLetter (n k) (d k))
    (LinkLetter (n k) (d k) × LinkLetter (n k) (d k)) → (𝟙_ C ⟶ tensorPow Y (m k))
  isUnitCopies : ∀ k, IsUnitCopies (copies k)

section Schedule

variable {Y : C} {n d : ℕ → ℕ} [∀ k, NeZero (n k)] (W : StaticSchedule Y n d) (k : ℕ)

/-- The number of sites of the ring at stage `k`. `db: static-schedule-size` -/
abbrev StaticSchedule.size : ℕ := n k * (W.R k * W.m k)

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- The rings are not empty. -/
theorem StaticSchedule.size_pos : 0 < W.size k :=
  Nat.mul_pos (NeZero.pos (n k)) (Nat.mul_pos (two_pos.trans_le (W.two_le_R k)) (W.m_pos k))

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- A stage has at least two blocks. -/
theorem StaticSchedule.two_le : 2 ≤ n k * W.R k :=
  (W.two_le_R k).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (n k)))

end Schedule

/-- The static lattice models for a finite spin tower: the neutral rings of a site `Y` with their
stage isometries, the unital embeddings of the stage algebras, the algebras of the arcs and one
Hamiltonian for every ring. It is a static Hamiltonian of the spin energy at every puncture at once,
a sum of self-adjoint terms on two neighbouring blocks with norms at most `2 R ^ 36`, invariant
under the rotation by one group, and nonnegative, with ground energy zero on the unpunctured ring.
There is no clock. On every site it is built from copies of the unit and identities only, so the
model selects no interaction from `𝒞`. `db: static-vacuum-model` -/
structure StaticVacuumModel (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (W : StaticSchedule Y T.n T.d) where
  /-- The rings with their stage isometries and the comparisons with the net. -/
  tower : StageTower (fun k ↦ NeutralRing C Y (W.size k)) H
  /-- The embeddings of the stage algebras. -/
  α : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] StageAlgebra C Y (W.size (k + 1))
  /-- The embeddings are injective. -/
  injective_α : ∀ k, Function.Injective (α k)
  /-- The stage isometries intertwine them. -/
  intertwine : ∀ k a, stageProjection Y _ (α k a) ∘L (tower.V k).toContinuousLinearMap =
    (tower.V k).toContinuousLinearMap ∘L stageProjection Y _ a
  /-- The algebras of the arcs, with eventual locality of the embeddings. -/
  loc : (stageObservables tower α injective_α intertwine).Local
  /-- The Hamiltonians. -/
  h : ∀ k, StageAlgebra C Y (W.size k)
  /-- The comparisons are the spin encodings followed by the product codes. -/
  Λ_eq : ∀ k, tower.Λ k = staticCode (W.copies k) ∘L T.T k
  /-- The stage isometries refine the product codes by the bin circuits. -/
  V_comp : ∀ k, (tower.V k).toContinuousLinearMap ∘L staticCode (W.copies k) =
    staticCode (W.copies (k + 1)) ∘L (T.circuit k).op
  /-- The algebra of an arc is the lattice arc algebra, rounded inward to cells. -/
  arc_eq : ∀ k I, haveI : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
    loc.arc k I = latticeArc Y Y' (W.size k) I
  /-- The Hamiltonians are nonnegative at all punctures. -/
  nonneg : ∀ k, 0 ≤ ((stageEquiv Y _ (h k) : naturalFamilyAlgebra C Y (W.size k)) :
    PunctureSum C Y (W.size k) →L[ℂ] PunctureSum C Y (W.size k))
  /-- On the unpunctured ring the ground energy is zero. -/
  exists_ground : ∀ k, ∃ ω : NeutralRing C Y (W.size k), ‖ω‖ = 1 ∧ stageProjection Y _ (h k) ω = 0
  /-- They are static Hamiltonians of the spin energies, at every puncture at once. -/
  isStaticHamiltonian : ∀ k, IsStaticHamiltonian Y Y' (W.two_le k) (Nat.mul_assoc _ _ _)
    (W.copies k) (T.K k) (W.τ k) (h k)
  /-- Locality: one self-adjoint term on every two neighbouring blocks. -/
  terms : ∀ k, haveI : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
    ∃ (h2 : 2 * W.m k + (W.size k - 2 * W.m k) = W.size k)
      (x : Fin (T.n k * W.R k) → StageAlgebra C Y (W.size k)), h k = ∑ i, x i ∧
      ∀ i, IsSelfAdjoint (x i) ∧ ‖x i‖ ≤ 2 * (W.R k : ℝ) ^ 36 ∧
        x i ∈ stageArc Y Y' h2 ((i.val * W.m k : ℕ) : ZMod (W.size k))
  /-- Period one group, at every puncture. -/
  period : ∀ k (p : Puncture C), Commute
    (ringOp p.dual (ringRotation p.obj.obj Y Y' (W.size k)).toLinearMap ^ (W.R k * W.m k))
    (block ((stageEquiv Y _ (h k) : naturalFamilyAlgebra C Y (W.size k)) :
      PunctureSum C Y _ →L[ℂ] _) p p)

/-- On the unpunctured rings the Hamiltonians have the spin energies as low bands, with the product
codes as comparison maps, errors that tend to zero, and energies at least `c k` off the bands.
`db: static-bands` -/
def StaticVacuumModel.HasBands {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
    {W : StaticSchedule Y T.n T.d} (𝓛 : StaticVacuumModel Y Y' T W) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ k, IsBandApproximation (stageProjection Y _ (𝓛.h k))
    (T.K k) (staticCode (W.copies k)) (ε k) (ε k) (T.c k)

/-- The observable tower of the stage algebras of a static vacuum model.
`db: static-vacuum-model-observables` -/
abbrev StaticVacuumModel.obs {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
    {W : StaticSchedule Y T.n T.d} (𝓛 : StaticVacuumModel Y Y' T W) : 𝓛.tower.Observables :=
  stageObservables 𝓛.tower 𝓛.α 𝓛.injective_α 𝓛.intertwine

/-- A net is statically realised on the site `Y` with dual `Y'`: a finite spin tower, a static
schedule and a static vacuum model that has the spin energies as low bands and represents the net,
whose vacuum scaling limit is the net, and whose rotations by whole groups converge to those of the
net. `db: static-realisation` -/
def IsStaticallyRealised (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (A : CircleNet H)
    (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H) : Prop :=
  ∃ (T : FiniteSpinTower A Rot X) (W : StaticSchedule Y T.n T.d) (𝓛 : StaticVacuumModel Y Y' T W)
    (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
    (σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
    2 ≤ T.n 0 ∧ (∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) ∧ 𝓛.HasBands ∧ 𝓛.loc.Represents A ∧
    (∀ k, Function.Surjective (𝓛.obs.π k)) ∧ IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ ∧
    ∃ ρ : ∀ k, unitary (StageAlgebra C Y (W.size k)), (∀ k, IsStageRotation Y Y' (W.size k) (ρ k)) ∧
      ∀ (q : ℕ → ℤ) (u : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / T.n k)) atTop (𝓝 u) → ∀ ξ,
        let r := fun k ↦ (((ρ k ^ (W.R k * W.m k)) ^ q k : unitary (StageAlgebra C Y (W.size k))) :
          StageAlgebra C Y (W.size k))
        Tendsto (fun k ↦ j k
          (stageProjection Y _ (r k) (adjoint (j k).toContinuousLinearMap (J ξ)))) atTop
          (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) ∧
        Tendsto (fun k ↦ σ k (r k) (J ξ)) atTop (𝓝 (J ((Rot u : H →L[ℂ] H) ξ)))

end CategoryTheory.Center
