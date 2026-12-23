/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChargedGroupCode
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.LatticeArc
public import CftAnyons.Defs.LocalTower
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.PunctureProjection
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.SectorSpins
public import CftAnyons.Defs.StageComparison
public import CftAnyons.Defs.StageObservables
public import CftAnyons.Defs.TrialTest

/-!
# Lattice models of a finite list of sectors
One sequence of rings with one site, one embedding of the stage algebras, one Hamiltonian and one
set of letters serves finitely many representations of one net. A representation enters only through
the puncture at which the ring is read, through its own codes and energies of spins, and through its
trial in the Hamiltonian.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap Filter Topology
open NormedSpace (exp)
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The probe of a list of punctures: an object `c` with a dual `c'` and a dimension-weighted `κ`,
which make the trials `probeTrials ζ c c' κ` of the ring Hamiltonian. The isometry field is an
output of `centre-averaging`. The probe is the same for all sectors and at all stages.
`db: sector-probe` -/
structure SectorProbe {ι : Type*} (ζ : ι → Puncture C) where
  /-- The object that goes round the ring, and its dual. -/
  c : C
  c' : C
  [pairing : ExactPairing c c']
  [standard : IsStandard c c']
  /-- The weight. -/
  κ : c ⟶ c
  isWeighted : IsDimensionWeightedProbe c c' κ
  isometry : ∀ s, probeAfter (ζ s).obj.obj c c' κ ≫ (probeAfter (ζ s).obj.obj c c' κ)† = 𝟙 _ ∧
    probeBefore (ζ s).obj.obj c c' κ ≫ (probeBefore (ζ s).obj.obj c c' κ)† = 𝟙 _

/-- The trials of the ring Hamiltonian: the mark of `s` is the underlying object of `ζ s`.
`db: sector-probe-trials` -/
def SectorProbe.trials {ι : Type*} {ζ : ι → Puncture C} (P : SectorProbe ζ) : TrialObjects C ι :=
  letI := P.pairing
  probeTrials ζ P.c P.c' P.κ P.isometry

/-- The idle block letters among the letters of the clock: the empty block or the waiting mark of
a trial, with the datum `x.1`. `db: idle-letters` -/
def idleLetters {ι : Type*} {ζ : ι → Puncture C} (P : SectorProbe ζ) {n R d : ℕ} {X : C}
    (v : ∀ a : SectorLetter ι n R (Fin d), P.trials.obj a.1 ⟶ X) :
    ∀ x : Option (Fin d) × Option ι, markObj (fun s ↦ (ζ s).obj.obj.1) x.2 ⟶ X
  | (o, none) => v ⟨.R, ⟨fun _ ↦ o, trivial⟩⟩
  | (o, some s) => v ⟨.B0 s, ⟨fun _ ↦ o, trivial⟩⟩

/-- The numbers and the letters along a sequence of rings of `n k` groups with `d k` spin letters
and complementary energies `c k`: `R k` blocks for each group, `m k` sites for each block, and
orthonormal copies in a block of the objects of all letters of the clock with the trials of the
probe. As `LatticeSchedule`, with objects at the letters. No sector and no puncture except the
list `ζ` occurs. `db: sector-schedule` -/
structure SectorSchedule {ι : Type*} (Y : C) {ζ : ι → Puncture C} (P : SectorProbe ζ) (n d : ℕ → ℕ)
    (c : ℕ → ℝ) where
  /-- The number of blocks of a group. -/
  R : ℕ → ℕ
  /-- The number of sites of a block. -/
  m : ℕ → ℕ
  two_le_R : ∀ k, 2 ≤ R k
  m_pos : ∀ k, 0 < m k
  card_le : ∀ k, d k ^ n k ≤ n k * R k
  energy_lt : ∀ k, c k < (n k * R k : ℕ)
  R_dvd : ∀ k, R k ∣ R (k + 1)
  size_lt : ∀ k, m k * R k < 2 * m (k + 1) * R (k + 1)
  /-- The constant of the logarithmic bound on the number of sites of a block. -/
  logBound : ℝ
  logBound_pos : 0 < logBound
  m_le : ∀ k, (m k : ℝ) ≤ logBound * (1 + Real.log (n k * R k : ℕ))
  /-- The letters of the clock in a block, with the objects of the trials. -/
  letters : ∀ k, ∀ a : SectorLetter ι (n k) (R k) (Fin (d k)), P.trials.obj a.1 ⟶ tensorPow Y (m k)
  isObjectCopies : ∀ k, IsObjectCopies (letters k)

namespace SectorSchedule

variable {ι : Type*} {Y : C} {ζ : ι → Puncture C} {P : SectorProbe ζ} {n d : ℕ → ℕ} {c : ℕ → ℝ}

/-- The number of sites of the ring at stage `k`: `n k` groups of `R k` blocks of `m k` sites.
`db: sector-schedule-size` -/
abbrev size (W : SectorSchedule Y P n d c) (k : ℕ) : ℕ := n k * (W.R k * W.m k)

theorem size_pos (W : SectorSchedule Y P n d c) (k : ℕ) [NeZero (n k)] : 0 < W.size k :=
  Nat.mul_pos (NeZero.pos (n k)) (Nat.mul_pos (two_pos.trans_le (W.two_le_R k)) (W.m_pos k))

theorem two_le (W : SectorSchedule Y P n d c) (k : ℕ) [NeZero (n k)] : 2 ≤ n k * W.R k :=
  (W.two_le_R k).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (n k)))

/-- The code of the spin words on the ring at `ζ s`, with the waiting mark of `s` in the wave of
the phase `e^{-2πi spin s / (n k * R k)}`. `db: sector-schedule-code` -/
abbrev code (W : SectorSchedule Y P n d c) (spin : ι → ℝ) (k : ℕ) [NeZero (n k)] (s : ι) :
    SpinWords (n k) (d k) →L[ℂ] RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k) :=
  chargedSiteCode ζ spin (R := W.R k) (idleLetters P (W.letters k)) s

end SectorSchedule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
  [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]

/-- The lattice models of a finite list of representations `π s` of one net at their punctures `ζ
s`, for one finite spin tower `F` of the net and the spins `T s` of the representations on it.
Everything on the lattice that has no index `s` is common to all sectors. The stage isometries at
`ζ s` are given by one rule (`V_eq`). The rings of different `s` are not summed here.
`db: sector-model` -/
structure SectorModel (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {ζ : ι → Puncture C}
    (P : SectorProbe ζ) {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    (F : FiniteSpinTower A Rot X₀) {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)}
    {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s)) (W : SectorSchedule Y P F.n F.d F.c) where
  /-- The rings at the puncture `ζ s`, with their stage isometries and comparisons with `K s`. -/
  tower : ∀ s, StageTower (fun k ↦ RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k)) (K s)
  /-- The embeddings of the stage algebras. They do not depend on the puncture. -/
  α : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] StageAlgebra C Y (W.size (k + 1))
  injective_α : ∀ k, Function.Injective (α k)
  /-- The stage isometries intertwine them on the whole ring. -/
  intertwine : ∀ s k a, stagePunctureProjection (ζ s) Y _ (α k a) ∘L
      ((tower s).V k).toContinuousLinearMap =
    ((tower s).V k).toContinuousLinearMap ∘L stagePunctureProjection (ζ s) Y _ a
  /-- One rule for the stage isometries at all listed punctures: the same morphism of the sites,
  then the same unitary of the stage algebra. That `D` is the insertion of the vacancy, that `G`
  is a product of local gates and that `α` is conjugation by `G` after the bank embedding is how
  the model is built, and not part of this statement. For simple punctures without morphisms between
  them this is no tie between the sectors: the blocks of the stage algebra at such punctures are
  independent, so on paper such a `D` and `G` always exist. -/
  V_eq : ∀ k, ∃ (D : tensorPow Y (W.size k) ⟶ tensorPow Y (W.size (k + 1)))
    (G : unitary (StageAlgebra C Y (W.size (k + 1)))), ∀ s,
      ((tower s).V k).toContinuousLinearMap =
        stagePunctureProjection (ζ s) Y _ (G : StageAlgebra C Y (W.size (k + 1))) ∘L
          ringPostcomp (ζ s).obj.obj (ζ s).dual D
  /-- The algebras of the arcs, with eventual locality of the embeddings. By `arc_eq` the arcs do
  not depend on `s`. -/
  loc : ∀ s, StageTower.Observables.Local (T := tower s)
    { 𝔄 := fun k ↦ StageAlgebra C Y (W.size k), α := α, injective_α := injective_α,
      π := fun _ ↦ stagePunctureProjection (ζ s) Y _, π_α_comp_V := intertwine s }
  arc_eq : ∀ s k I, haveI : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
    (loc s).arc k I = latticeArc Y Y' (W.size k) I
  /-- The Hamiltonians, one for each ring. -/
  h : ∀ k, StageAlgebra C Y (W.size k)
  /-- The comparisons are the spin encodings of the sector followed by the code of its mark. -/
  Λ_eq : ∀ s k, (tower s).Λ k = W.code spin k s ∘L (T s).T k
  /-- The stage isometries refine the codes by the circuits of the net, the same for all sectors. -/
  V_comp : ∀ s k, ((tower s).V k).toContinuousLinearMap ∘L W.code spin k s =
    W.code spin (k + 1) s ∘L (F.circuit k).op
  isSelfAdjoint : ∀ k, IsSelfAdjoint (h k)
  /-- They are the ring Hamiltonians with charged letters, at every puncture at once, with the
  energies of all sectors as programs. -/
  isSiteHamiltonian : ∀ k, IsSectorSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le
      k)
    (Nat.mul_assoc _ _ _) (W.letters k) (fun s ↦ markPhase (spin s) (F.n k * W.R k))
    (fun s ↦ (T s).E k) (h k)
  /-- Locality: one self-adjoint term on every two neighbouring blocks. -/
  terms : ∀ k, haveI : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
    ∃ (h2 : 2 * W.m k + (W.size k - 2 * W.m k) = W.size k)
      (x : Fin (F.n k * W.R k) → StageAlgebra C Y (W.size k)), h k = ∑ i, x i ∧
      ∀ i, IsSelfAdjoint (x i) ∧ x i ∈ stageArc Y Y' h2 ((i.val * W.m k : ℕ) : ZMod (W.size k))
  /-- Period one group, at every puncture. -/
  period : ∀ k (p : Puncture C), Commute
    (ringOp p.dual (ringRotation p.obj.obj Y Y' (W.size k)).toLinearMap ^ (W.R k * W.m k))
    (stagePunctureProjection p Y _ (h k))

/-- The observables at the puncture `ζ s`. Only the representation depends on `s`.
`db: sector-model-observables` -/
abbrev SectorModel.obs {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {ζ : ι → Puncture C}
    {P : SectorProbe ζ} {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    {F : FiniteSpinTower A Rot X₀} {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)}
    {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    {T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s)} {W : SectorSchedule Y P F.n F.d F.c}
    (𝓛 : SectorModel Y Y' P F T W) (s : ι) : (𝓛.tower s).Observables where
  𝔄 k := StageAlgebra C Y (W.size k)
  α := 𝓛.α
  injective_α := 𝓛.injective_α
  π _ := stagePunctureProjection (ζ s) Y _
  π_α_comp_V := 𝓛.intertwine s

end CategoryTheory.Center
