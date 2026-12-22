import Hamiltonian
import CftAnyons.Defs.SectorSpins
import CftAnyons.Defs.TwistMatching
import CftAnyons.Defs.LatticeVacuumModel

/-! Draft of D10 of `briefs/l68.md`: the lattice models of a finite list of sectors at their
punctures. Not library code; it elaborates against `Hamiltonian.lean` in this folder
(`modules/sector-definitions/elaborate.sh`).

A model consists of one sequence of rings with one site `Y`, one embedding `α k` of the stage algebras,
one Hamiltonian `h k`, one circuit and one set of letters. The sector `s` enters only through the
puncture `ζ s` at which the ring is read, through its own codes `(T s).T k` and energies `(T s).E k`,
and through its trial, which is one of the finitely many trials in `h k`.
-/

universe w v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap Filter Topology
open NormedSpace (exp)
open scoped CategoryTheory.DaggerCategory InnerProductSpace

noncomputable section

/-! ### Copies from db/definitions/sector-tower.toml -/

namespace CategoryTheory

/-- The object of a letter: the unit for an unmarked one, `b s` for one with the mark `s`. -/
def markObj {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type*} (b : ι → C) : Option ι → C
  | none => 𝟙_ C
  | some s => b s

/-- The idle letters of a group of `R` blocks. The spin letter `a` sits at block `0`; the other
unmarked blocks are blank; the mark `s` at block `i`, if there is one. -/
def chargedCopies {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type*} {b : ι → C} {B : C} {d R : ℕ}
    (e : ∀ x : Option (Fin d) × Option ι, markObj b x.2 ⟶ B) :
    ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow B R
  | (a, none) => unitWord (fun o ↦ e (o, none)) R fun i ↦ if i.val = 0 then some a else none
  | (a, some (s, i)) => markWord (e (if i.val = 0 then some a else none, some s))
      (fun o ↦ e (o, none)) R i fun l ↦ if l.val = 0 then some a else none

end CategoryTheory

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- D9. The block of a natural family at one puncture. -/
def punctureProjection (p : Puncture C) (Y : C) (n : ℕ) : naturalFamilyAlgebra C Y n →⋆ₐ[ℂ]
    (RingSpace p.obj.obj p.dual Y n →L[ℂ] RingSpace p.obj.obj p.dual Y n) where
  toFun T := block (T : PunctureSum C Y n →L[ℂ] _) p p
  map_one' := block_one (Y := Y) (n := n) p
  map_mul' S T := by
    change block ((S : PunctureSum C Y n →L[ℂ] _) * (T : PunctureSum C Y n →L[ℂ] _)) p p = _
    exact block_mul _ _ p p T.property.1.1
  map_zero' := block_zero (Y := Y) (n := n) p p
  map_add' S T := by
    change block ((S : PunctureSum C Y n →L[ℂ] _) + (T : PunctureSum C Y n →L[ℂ] _)) p p = _
    rw [block_add]
  commutes' c := by
    change block (algebraMap ℂ (PunctureSum C Y n →L[ℂ] _) c) p p = _
    simp only [Algebra.algebraMap_eq_smul_one, block_smul, block_one]
  map_star' T := by
    change block (star (T : PunctureSum C Y n →L[ℂ] _)) p p =
      (block (T : PunctureSum C Y n →L[ℂ] _) p p).adjoint
    rw [block_star]

/-- The same on the stage algebra. -/
@[irreducible] def stagePunctureProjection (p : Puncture C) (Y : C) (M : ℕ) :
    StageAlgebra C Y M →⋆ₐ[ℂ] (RingSpace p.obj.obj p.dual Y M →L[ℂ] RingSpace p.obj.obj p.dual Y M) :=
  (punctureProjection p Y M).comp (StarAlgHom.ofClass (stageEquiv Y M))

/-- The code of the spin words on the ring at `z` with one mark `s` in the wave of the phase `p`:
the word `w` goes to `(nR)^(-1/2) ∑ p ^ (a R + i)` times `f` followed by the word with the marked letter
`(w a, s, i)` in group `a`. -/
def chargedCode {ι : Type*} {b : ι → C} (z : Center C) (a' : C) [ExactPairing z.1 a'] {Y : C}
    {t n d R : ℕ} [NeZero n]
    (g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y t)
    (s : ι) (f : z.1 ⟶ b s) (p : ℂ) : SpinWords n d →L[ℂ] RingSpace z a' Y (n * t) :=
  LinearMap.toContinuousLinearMap (F' := RingSpace z a' Y (n * t))
    ((EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.constr ℂ fun w ↦
      ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) • ∑ a : Fin n, ∑ i : Fin R, p ^ (a.val * R + i.val) •
        (f ≫ markWord (g (w (ZMod.finEquiv n a), some (s, i))) (fun x ↦ g (x, none)) n a
          (w ∘ ZMod.finEquiv n) ≫ (blockPowerIso Y t n).hom : z.1 ⟶ tensorPow Y (n * t)) :
        RingSpace z a' Y (n * t)))

/-- The phase of one step of the mark on a ring of `N` blocks. -/
def markPhase (spin : ℝ) (N : ℕ) : ℂ := Complex.exp (-(2 * Real.pi * (spin / N)) * Complex.I)

/-- The normalised identity of the object of a nonzero puncture. It is zero at the zero puncture. -/
def Puncture.unitVector (p : Puncture C) : p.obj.obj.1 ⟶ p.obj.obj.1 :=
  (((Real.sqrt (traceForm p.dual (𝟙 p.obj.obj.1) (𝟙 p.obj.obj.1)).re)⁻¹ : ℝ) : ℂ) • 𝟙 _

/-- The code on the ring of sites at a listed puncture. -/
def chargedSiteCode {ι : Type*} (ζ : ι → Puncture C) (spin : ι → ℝ) {Y : C} {n R m d : ℕ} [NeZero n]
    (e : ∀ x : Option (Fin d) × Option ι, markObj (fun s ↦ (ζ s).obj.obj.1) x.2 ⟶ tensorPow Y m)
    (s : ι) : SpinWords n d →L[ℂ] RingSpace (ζ s).obj.obj (ζ s).dual Y (n * (R * m)) :=
  chargedCode (b := fun s ↦ (ζ s).obj.obj.1) (ζ s).obj.obj (ζ s).dual
    (fun x ↦ chargedCopies (R := R) e x ≫ (blockPowerIso Y m R).hom) s (ζ s).unitVector
      (markPhase (spin s) (n * R))

/-! ### The model -/

/-- The probe of a list of punctures: an object `c` with a dual `c'` and a dimension-weighted `κ`, which
make the trials `probeTrials ζ c c' κ` of the ring Hamiltonian. The isometry field is an output of
`centre-averaging`. The probe is the same for all sectors and at all stages. -/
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

/-- The trials of the ring Hamiltonian: the mark of `s` is the underlying object of `ζ s`. -/
def SectorProbe.trials {ι : Type*} {ζ : ι → Puncture C} (P : SectorProbe ζ) : TrialObjects C ι :=
  letI := P.pairing
  probeTrials ζ P.c P.c' P.κ P.isometry

/-- The idle block letters among the letters of the clock: the empty block or the waiting mark of a
trial, with the datum `x.1`. -/
def idleLetters {ι : Type*} {ζ : ι → Puncture C} (P : SectorProbe ζ) {n R d : ℕ} {X : C}
    (v : ∀ a : SectorLetter ι n R (Fin d), P.trials.obj a.1 ⟶ X) :
    ∀ x : Option (Fin d) × Option ι, markObj (fun s ↦ (ζ s).obj.obj.1) x.2 ⟶ X
  | (o, none) => v ⟨.R, ⟨fun _ ↦ o, trivial⟩⟩
  | (o, some s) => v ⟨.B0 s, ⟨fun _ ↦ o, trivial⟩⟩

/-- The numbers and the letters along a sequence of rings of `n k` groups with `d k` spin letters and
complementary energies `c k`: `R k` blocks for each group, `m k` sites for each block, and orthonormal
copies in a block of the objects of all letters of the clock with the trials of the probe. As
`LatticeSchedule`, with objects at the letters. No sector and no puncture except the list `ζ`
occurs. -/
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

/-- The number of sites of the ring at stage `k`: `n k` groups of `R k` blocks of `m k` sites. -/
abbrev size (W : SectorSchedule Y P n d c) (k : ℕ) : ℕ := n k * (W.R k * W.m k)

theorem size_pos (W : SectorSchedule Y P n d c) (k : ℕ) [NeZero (n k)] : 0 < W.size k :=
  Nat.mul_pos (NeZero.pos (n k)) (Nat.mul_pos (two_pos.trans_le (W.two_le_R k)) (W.m_pos k))

theorem two_le (W : SectorSchedule Y P n d c) (k : ℕ) [NeZero (n k)] : 2 ≤ n k * W.R k :=
  (W.two_le_R k).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (n k)))

/-- The code of the spin words on the ring at `ζ s`, with the waiting mark of `s` in the wave of the
phase `e^{-2πi spin s / (n k * R k)}`. -/
abbrev code (W : SectorSchedule Y P n d c) (spin : ι → ℝ) (k : ℕ) [NeZero (n k)] (s : ι) :
    SpinWords (n k) (d k) →L[ℂ] RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k) :=
  chargedSiteCode ζ spin (R := W.R k) (idleLetters P (W.letters k)) s

end SectorSchedule

/-- `S` is the Hamiltonian with charged letters on the ring of `M = n R m` sites: at every puncture its
block is `sectorHamiltonian` on the ring of `n R` blocks of `m` sites, after the regrouping. The
analogue of `site-hamiltonian`; the form is that of the database entry `sector-site-hamiltonian`. -/
def IsSectorSiteHamiltonian {Q : Type*} [Fintype Q] {T : TrialObjects C Q} (Y Y' : C)
    [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ} [NeZero n] (hR : 0 < R) (h : 2 ≤ n * R)
    (e : n * R * m = M) (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ tensorPow Y m) (p : Q → ℂ)
    (K : Q → SpinWords n d →L[ℂ] SpinWords n d) (S : StageAlgebra C Y M) : Prop :=
  letI := tensorPowExactPairing Y Y' m
  ∀ P : Puncture C,
    block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) P P ∘L
      siteRegroup P.obj.obj P.dual Y m (n * R) e =
    siteRegroup P.obj.obj P.dual Y m (n * R) e ∘L
      sectorHamiltonian P.obj.obj P.dual (tensorPow Y m) (dualPow Y' m) v h p
        (fun q ↦ programOnData hR (K q))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
  [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]

/-- **D10.** The lattice models of a finite list of representations `π s` of one net at their punctures
`ζ s`, for one finite spin tower `F` of the net and the spins `T s` of the representations on it.
Everything on the lattice that has no index `s` is common to all sectors. The stage isometries at
`ζ s` are given by one rule (`V_eq`). The rings of different `s` are not summed here. -/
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
  /-- One rule for the stage isometries at all listed punctures: the same morphism of the sites, then
  the same unitary of the stage algebra. That `D` is the insertion of the vacancy, that `G` is a product
  of local gates and that `α` is conjugation by `G` after the bank embedding is how the model is built, and
  not part of this statement. -/
  V_eq : ∀ k, ∃ (D : tensorPow Y (W.size k) ⟶ tensorPow Y (W.size (k + 1)))
    (G : unitary (StageAlgebra C Y (W.size (k + 1)))), ∀ s,
      ((tower s).V k).toContinuousLinearMap =
        stagePunctureProjection (ζ s) Y _ (G : StageAlgebra C Y (W.size (k + 1))) ∘L
          ringPostcomp (ζ s).obj.obj (ζ s).dual D
  /-- The algebras of the arcs, with eventual locality of the embeddings. By `arc_eq` the arcs do not
  depend on `s`. -/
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
  /-- They are the ring Hamiltonians with charged letters, at every puncture at once, with the energies
  of all sectors as programs. -/
  isSiteHamiltonian : ∀ k, IsSectorSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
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

/-- The observables at the puncture `ζ s`. Only the representation depends on `s`. -/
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
