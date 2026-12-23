/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.LatticeArc
public import CftAnyons.Defs.LatticeSchedule
public import CftAnyons.Defs.LocalTower
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.NeutralRing
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.RingSpace
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.SiteHamiltonian
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.StageComparison
public import CftAnyons.Defs.StageObservables
public import CftAnyons.Defs.StageRotation
public import CftAnyons.Defs.VacuumScalingLimit

/-!
# Lattice vacuum models

The lattice side of L94 §1 for a net with a finite spin tower and one site: the neutral rings of a
lattice schedule with the stage algebras, their arcs and one local Hamiltonian for every ring. A net
is lattice realised on the site if such a model has the net as vacuum scaling limit.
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

/-- The number of sites of the ring at stage `k`: `n k` groups of `R k` blocks of `m k` sites.
`db: lattice-schedule-size` -/
abbrev LatticeSchedule.size {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c)
    (k : ℕ) : ℕ :=
  n k * (W.R k * W.m k)

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- The rings are not empty. -/
theorem LatticeSchedule.size_pos {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c)
    (k : ℕ) [NeZero (n k)] : 0 < W.size k :=
  Nat.mul_pos (NeZero.pos (n k)) (Nat.mul_pos (two_pos.trans_le (W.two_le_R k)) (W.m_pos k))

/-- The lattice models of L94 §1 for a finite spin tower: the neutral rings of a site `Y` with their
stage isometries, the unital embeddings of the stage algebras, the algebras of the arcs and one
Hamiltonian for every ring. It is the clock Hamiltonian of the spin energy at every puncture at
once, a sum of self-adjoint terms on two neighbouring blocks, and invariant under the rotation by
one group. It is not shifted. On every site it is built from copies of the unit and identities only,
so the model selects no interaction from `𝒞`.
`db: lattice-vacuum-model` -/
structure LatticeVacuumModel (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (W : LatticeSchedule Y T.n T.d T.c) where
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
  /-- The comparisons are the spin encodings followed by the site codes. -/
  Λ_eq : ∀ k, tower.Λ k = siteCode (W.copies k) ∘L T.T k
  /-- The stage isometries refine the site codes by the bin circuits. -/
  V_comp : ∀ k, (tower.V k).toContinuousLinearMap ∘L siteCode (W.copies k) =
    siteCode (W.copies (k + 1)) ∘L (T.circuit k).op
  /-- The algebra of an arc is the lattice arc algebra, rounded inward to cells. -/
  arc_eq : ∀ k I, haveI : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
    loc.arc k I = latticeArc Y Y' (W.size k) I
  /-- The Hamiltonians are self-adjoint. -/
  isSelfAdjoint : ∀ k, IsSelfAdjoint (h k)
  /-- They are the clock Hamiltonians of the spin energies, at every puncture at once. -/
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
    (block ((stageEquiv Y _ (h k) : naturalFamilyAlgebra C Y (W.size k)) :
      PunctureSum C Y _ →L[ℂ] _) p p)

/-- The observable tower of the stage algebras of a lattice vacuum model.
`db: lattice-vacuum-model-observables` -/
abbrev LatticeVacuumModel.obs {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
    {W : LatticeSchedule Y T.n T.d T.c} (𝓛 : LatticeVacuumModel Y Y' T W) : 𝓛.tower.Observables :=
  stageObservables 𝓛.tower 𝓛.α 𝓛.injective_α 𝓛.intertwine

/-- The lattice half of L94 §1 for one net `A` and one site `Y` with dual `Y'`: a finite spin tower
with `n² ≤ c`, a schedule and a lattice vacuum model that represents the net, whose vacuum scaling
limit is the net, and whose rotations by whole groups converge to those of the net, on the rings and
in the representation. In the library the trivial net and the ultralocal net (module
ultralocal-lattice-realised) are lattice realised. The second is not a conformal field theory. For
the even part of n real free fermions (module multiplet-completely-rational) and the tensor product
of two chiral halves of the real free fermion (module product-cylinder-example) the lattice clauses
(`HasLatticeClauses`) are proved.
`db: lattice-realisation` -/
def IsLatticeRealised (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (A : CircleNet H)
    (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H) : Prop :=
  ∃ (T : FiniteSpinTower A Rot X) (W : LatticeSchedule Y T.n T.d T.c)
    (𝓛 : LatticeVacuumModel Y Y' T W)
    (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
    (σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
    2 ≤ T.n 0 ∧ (∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) ∧ 𝓛.loc.Represents A ∧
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
