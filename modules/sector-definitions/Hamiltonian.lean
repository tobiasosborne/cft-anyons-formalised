import CftAnyons.Defs.RingClock
import CftAnyons.Defs.ArcOperator
import CftAnyons.Defs.MarkWord
import CftAnyons.Defs.InverseTwist
import CftAnyons.Defs.BendMap
import CftAnyons.Defs.NaturalFamily
import CftAnyons.Defs.BlockPower
import CftAnyons.Defs.DualPower
import CftAnyons.Defs.SiteHamiltonian
import CftAnyons.Defs.TraceNorm
import CftAnyons.Defs.TwistMatching
import CftAnyons.Results.Carrier.RingClockForm

/-! Draft of the ring Hamiltonian with charged letters (tranche L2 of `briefs/l68.md`), with the
idle comparison and the main statements. Not library code. Reader's guide: `Hamiltonian.md`.

The Hamiltonian is one sum over the cells `j` of a term on the cell `j` and a term on the cells
`j, j + 1`. It is defined at every puncture `z` by the same terms. The data are

* a finite list `Q` of trials, each with a mark object `mark q`, a swept mark `swept q`, a probe
  object `probe q`, and two isometries `after q : mark q ⟶ swept q ⊗ probe q` and
  `before q : mark q ⟶ probe q ⊗ swept q` (`TrialObjects`);
* a letter `v p : A_p ⟶ X` for every decorated clock letter `p` (`SectorLetter`): the marks carry
  `mark q` or `swept q`, the head of the sweep carries `probe q`, all other letters the unit;
* one phase `p q` and one energy `K q` on the data words for every trial.
-/

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap
open scoped CategoryTheory.DaggerCategory InnerProductSpace

noncomputable section

namespace CftAnyons

/-! ### Clock moves as data -/

/-- The clock letter without the label of its trial. -/
def ClockLetter.forget {Q : Type*} {n : ℕ} : ClockLetter Q n → ClockLetter Unit n
  | .B0 _ => .B0 ()
  | .A _ => .A ()
  | .B1 _ => .B1 ()
  | .P _ => .P ()
  | .R => .R
  | .L _ => .L ()
  | .H _ => .H ()
  | .D _ i hi hn => .D () i hi hn
  | .G _ i hi hn => .G () i hi hn

/-- The five kinds of clock moves of the trial `q`. -/
inductive ClockMove (Q : Type*) (n : ℕ)
  /-- `(B⁰, R) → (A, H)`: the idle mark sends out the probe. -/
  | emit (q : Q)
  /-- `(H, R) → (L, H)`: the probe moves one cell. -/
  | carry (q : Q)
  /-- `(L, B¹) → (H, A)`: the finished mark, compared with the probe that has come round. -/
  | absorb (q : Q)
  /-- `(B⁰, R) → (P, G₁)`: the idle mark starts to collect the data. -/
  | collect (q : Q) (hn : 2 ≤ n)
  /-- `(G_i, R) → (D_i, G_{i+1})`: the collecting head moves one cell. -/
  | extend (q : Q) (i : ℕ) (hi : 1 ≤ i) (hn : i + 2 ≤ n)

namespace ClockMove

variable {Q : Type*} {n : ℕ}

/-- The pair of letters before the move. -/
def src : ClockMove Q n → ClockLetter Q n × ClockLetter Q n
  | .emit q => (.B0 q, .R)
  | .carry q => (.H q, .R)
  | .absorb q => (.L q, .B1 q)
  | .collect q _ => (.B0 q, .R)
  | .extend q i hi hn => (.G q i hi (by omega), .R)

/-- The pair of letters after the move. -/
def tgt : ClockMove Q n → ClockLetter Q n × ClockLetter Q n
  | .emit q => (.A q, .H q)
  | .carry q => (.L q, .H q)
  | .absorb q => (.H q, .A q)
  | .collect q hn => (.P q, .G q 1 (by omega) hn)
  | .extend q i hi hn => (.D q i hi hn, .G q (i + 1) (by omega) (by omega))

/-- The weight is `δ` for the two moves out of the idle mark and one otherwise. -/
def weight (δ : ℝ) : ClockMove Q n → ℝ
  | .emit _ | .collect .. => δ
  | _ => 1

theorem move_iff (x y : ClockLetter Q n × ClockLetter Q n) :
    ClockLetter.Move x y ↔ ∃ μ : ClockMove Q n, μ.src = x ∧ μ.tgt = y := by
  constructor
  · rintro (q | q | q | ⟨q, hn⟩ | ⟨q, hi, hn⟩)
    exacts [⟨.emit q, rfl, rfl⟩, ⟨.carry q, rfl, rfl⟩, ⟨.absorb q, rfl, rfl⟩,
      ⟨.collect q hn, rfl, rfl⟩, ⟨.extend q _ hi hn, rfl, rfl⟩]
  · rintro ⟨μ, rfl, rfl⟩
    cases μ
    exacts [.b0r_ah _, .hr_lh _, .lb1_ha _, .b0r_pg _ _, .gr_dg _ _ _]

end ClockMove

/-- A decorated letter: a clock letter with candidates in `Q` and a payload, which does not depend on
the candidate. For `Q = Unit` this is `UnitChart.Letter`. -/
abbrev SectorLetter (Q : Type*) (n R : ℕ) (V : Type*) :=
  Σ a : ClockLetter Q (n * R), Payload n R V a.forget

/-- The data registers of a pair of payloads, in their order on the ring. -/
def pairData {n R : ℕ} {V : Type*} {a b : ClockLetter Unit (n * R)}
    (x : Payload n R V a × Payload n R V b) : List (Option V) :=
  List.ofFn x.1.1 ++ List.ofFn x.2.1

end CftAnyons

namespace CategoryTheory

/-! ### The objects of the letters -/

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- For every trial the objects of its mark, of its mark while the probe is away and of its probe,
and the two isometries by which the mark sends out the probe on one side and takes it back on the
other. No object of the centre occurs. -/
structure TrialObjects (C : Type u) [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
    (Q : Type*) where
  /-- The object of the idle mark, of the finished mark and of the collecting mark. -/
  mark : Q → C
  /-- The object of the mark while the probe is on its way. -/
  swept : Q → C
  /-- The object of the probe. -/
  probe : Q → C
  /-- The probe leaves into the cell after the mark. -/
  after : ∀ q, mark q ⟶ swept q ⊗ probe q
  /-- The probe comes back from the cell before the mark. -/
  before : ∀ q, mark q ⟶ probe q ⊗ swept q
  after_isometry : ∀ q, after q ≫ (after q)† = 𝟙 _
  before_isometry : ∀ q, before q ≫ (before q)† = 𝟙 _

namespace TrialObjects

variable {Q : Type*} (T : TrialObjects C Q) {n : ℕ}

/-- The object that a clock letter carries. -/
def obj : ClockLetter Q n → C
  | .B0 q | .B1 q | .P q => T.mark q
  | .A q => T.swept q
  | .H q => T.probe q
  | .R | .L _ | .D .. | .G .. => 𝟙_ C

/-- The isometry of the objects that belongs to a clock move. -/
def move : (μ : ClockMove Q n) →
    (T.obj μ.src.1 ⊗ T.obj μ.src.2 ⟶ T.obj μ.tgt.1 ⊗ T.obj μ.tgt.2)
  | .emit q => (ρ_ (T.mark q)).hom ≫ T.after q
  | .carry q => (ρ_ (T.probe q)).hom ≫ (λ_ (T.probe q)).inv
  | .absorb q => (λ_ (T.mark q)).hom ≫ T.before q
  | .collect q _ => 𝟙 (T.mark q ⊗ 𝟙_ C)
  | .extend .. => 𝟙 (𝟙_ C ⊗ 𝟙_ C)

end TrialObjects

/-- Copy of `letter-pair` in db/definitions/probe.toml. -/
def letterPair {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B X : C} (x : A ⟶ X) (y : B ⟶ X) :
    A ⊗ B ⟶ tensorPow X 2 := x ⊗ₘ (y ≫ (ρ_ X).inv)

/-! ### The gates on one cell and on two cells -/

section Gates

variable {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
  (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)

open Classical in
/-- The violation gate `∑ |a, b⟩⟨a, b|` over the pairs of letters that are not allowed. -/
def violationGate : tensorPow X 2 ⟶ tensorPow X 2 :=
  ∑ a : SectorLetter Q n R V, ∑ b : SectorLetter Q n R V,
    if a.1.Adj b.1 then 0 else (letterPair (v a) (v b))† ≫ letterPair (v a) (v b)

open Classical in
/-- The row of the move `μ` with the data `x` of the source: the component of a state on the target
letters with the same data, minus the weighted component on the source letters, carried to the
object of the target by the isometry of the move. -/
def moveRowGate (δ : ℝ) (μ : ClockMove Q (n * R))
    (x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget) :
    tensorPow X 2 ⟶ T.obj μ.tgt.1 ⊗ T.obj μ.tgt.2 :=
  (∑ y : Payload n R V μ.tgt.1.forget × Payload n R V μ.tgt.2.forget,
      if pairData y = pairData x then (letterPair (v ⟨μ.tgt.1, y.1⟩) (v ⟨μ.tgt.2, y.2⟩))† else 0) -
    (μ.weight δ : ℂ) • ((letterPair (v ⟨μ.src.1, x.1⟩) (v ⟨μ.src.2, x.2⟩))† ≫ T.move μ)

/-- The clock moves form a finite type. -/
instance : Finite (ClockMove Q n) := by
  classical
  refine Finite.of_injective
    (fun μ ↦ (μ.src, μ.tgt) : ClockMove Q n → _) fun μ ν h ↦ ?_
  cases μ <;> cases ν <;> simp_all [ClockMove.src, ClockMove.tgt]

instance : Fintype (ClockMove Q n) := Fintype.ofFinite _

/-- The selector gate: the violations plus the squares of all rows. -/
def selectorGate (δ : ℝ) : tensorPow X 2 ⟶ tensorPow X 2 :=
  violationGate v + ∑ μ : ClockMove Q (n * R), ∑ x, moveRowGate v δ μ x ≫ (moveRowGate v δ μ x)†

open Classical in
/-- The hop of the idle mark of the trial `q` into the next cell, which must carry `R`. The data
stay in place. -/
def hopGate (q : Q) : tensorPow X 2 ⟶ tensorPow X 2 :=
  ∑ x : Payload n R V (.B0 ()) × Payload n R V .R, ∑ y : Payload n R V .R × Payload n R V (.B0 ()),
    if pairData x = pairData y then
      (letterPair (v ⟨.B0 q, x.1⟩) (v ⟨.R, x.2⟩))† ≫ (ρ_ (T.mark q)).hom ≫ (λ_ (T.mark q)).inv ≫
        letterPair (v ⟨.R, y.1⟩) (v ⟨.B0 q, y.2⟩)
    else 0

/-- The hopping gate `-∑_q (p_q h_q + h.c.)`. -/
def sectorHoppingGate (p : Q → ℂ) : tensorPow X 2 ⟶ tensorPow X 2 :=
  -∑ q, (p q • hopGate v q + star (p q) • (hopGate v q)†)

/-- The projection onto the letters of a cell that satisfy a condition. -/
def letterProjection (s : SectorLetter Q n R V → Prop) [DecidablePred s] :
    tensorPow X 1 ⟶ tensorPow X 1 :=
  (∑ a, if s a then (v a)† ≫ v a else 0) ▷ 𝟙_ C

/-- The program at the cell `t`: a final collecting head of the trial `q`, which has read all data,
gets `Z / δ²` times the energy `K q` of the data, which are put back in their order on the ring.
The matrix is that of the clock with units (`programSite`). -/
def sectorProgramGate [DecidableEq V] (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) :
    tensorPow X 1 ⟶ tensorPow X 1 :=
  (∑ q, ∑ x : Payload n R V (.G () (n * R - 1) (by omega) (by omega)),
    ∑ y : Payload n R V (.G () (n * R - 1) (by omega) (by omega)),
      programSite (K q) t ![⟨_, x⟩] ![⟨_, y⟩] •
        ((v ⟨.G q (n * R - 1) (by omega) (by omega), x⟩)† ≫
          v ⟨.G q (n * R - 1) (by omega) (by omega), y⟩)) ▷ 𝟙_ C

open Classical in
/-- The term on the cell `t`. With `N = n R` cells, `s = N²`: the cost `s⁵⁴` of a state that is no
letter, the cost `s²⁰ (2 - N⁻²)` of a mark, a constant, and the program at `t`. -/
def sectorCellTerm [DecidableEq V] (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) :
    tensorPow X 1 ⟶ tensorPow X 1 :=
  let N : ℝ := (n * R : ℕ)
  let s := N ^ 2
  ((s ^ 54 : ℝ) : ℂ) • (𝟙 _ - letterProjection v fun _ ↦ True) +
    ((s ^ 20 : ℝ) : ℂ) • (((2 - s⁻¹ : ℝ) : ℂ) • letterProjection v (fun a ↦ a.1.IsMark) -
      (((2 * (1 - (clockNorm (n * R))⁻¹) - s⁻¹) / N : ℝ) : ℂ) • 𝟙 _) +
    sectorProgramGate v h K t

/-- The term on two neighbouring cells, the same for every bond: the selector at the weight `s⁵⁴`
and the hopping at the weight `s²⁰`. -/
def sectorBondTerm (p : Q → ℂ) : tensorPow X 2 ⟶ tensorPow X 2 :=
  let s := ((n * R : ℕ) : ℝ) ^ 2
  ((s ^ 54 : ℝ) : ℂ) • selectorGate v s⁻¹ + ((s ^ 20 : ℝ) : ℂ) • sectorHoppingGate v p

end Gates

namespace Center

section Ring

variable {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]

/-- The ring Hamiltonian with charged letters at the puncture `z`: the sum over the cells `j` of the
term on the cell `j` and the term on the cells `j, j + 1`. The last bond is the seam. The terms do
not depend on `z`. -/
def sectorHamiltonian [DecidableEq V] (z : Center C) (a' X X' : C) [ExactPairing z.1 a']
    [ExactPairing X X'] (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R) (p : Q → ℂ)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    RingSpace z a' X (n * R) →L[ℂ] RingSpace z a' X (n * R) :=
  ∑ j : Fin (n * R),
    (ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (j : ℤ)
        (sectorCellTerm v h K j)) +
      ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℤ)
        (sectorBondTerm v p)))

/-- The idle comparison of the trial `q` at the puncture `z`, for a morphism `f` from the puncture to
the mark. A spin word `w` goes to the wave `N^{-1/2} ∑_j p_q^j` of the idle words with the mark at the
cell `j` and the data of `w` at the offset `0`. -/
def sectorComparison {d : ℕ} [NeZero n] (z : Center C) (a' X : C) [ExactPairing z.1 a']
    (v : ∀ p : SectorLetter Q n R (Fin d), T.obj p.1 ⟶ X) (hR : 0 < R) (p : Q → ℂ) (q : Q)
    (f : z.1 ⟶ T.mark q) : SpinWords n d →L[ℂ] RingSpace z a' X (n * R) :=
  ∑ w : ZMod n → Fin d,
    let x (i : Fin (n * R)) : Payload n R (Fin d) (.R : ClockLetter Unit (n * R)) :=
      ⟨fun _ ↦ sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) i, trivial⟩
    let y (i : Fin (n * R)) : Payload n R (Fin d) (.B0 () : ClockLetter Unit (n * R)) :=
      ⟨fun _ ↦ sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) i, trivial⟩
    let vec : RingSpace z a' X (n * R) :=
      ∑ j : Fin (n * R), p q ^ (j : ℕ) •
        (f ≫ markWord (v ⟨.B0 q, y j⟩) (fun i ↦ v ⟨.R, x i⟩) (n * R) j id)
    toSpanSingleton ℂ (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) • vec) ∘L
      innerSL ℂ (EuclideanSpace.single w (1 : ℂ) : SpinWords n d)

end Ring

end Center

/-! ### The test of a puncture -/

/-- Copy of `object-copies` in db/definitions/object-words.toml: isometries with orthogonal ranges. -/
def IsObjectCopies {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] {ι : Type*}
    {A : ι → C} {X : C} (v : ∀ i, A i ⟶ X) : Prop :=
  (∀ i, v i ≫ (v i)† = 𝟙 (A i)) ∧ ∀ i j, i ≠ j → v i ≫ (v j)† = 0

namespace TrialObjects

variable {Q : Type*} (T : TrialObjects C Q)

/-- The start map `i_q f = K⁺_q f` on the morphisms from the puncture to the mark. -/
def start (z : Center C) (q : Q) : (z.1 ⟶ T.mark q) →ₗ[ℂ] (z.1 ⟶ T.swept q ⊗ T.probe q) :=
  Linear.rightComp ℂ z.1 (T.after q)

/-- The return map `j_q g = L (K⁻_q g)`, `L` the bend map of the puncture `z`, which carries the
probe round the puncture to the other side of the mark. -/
def back (z : Center C) (c' : Q → C) [∀ q, ExactPairing (T.probe q) (c' q)] (q : Q) :
    (z.1 ⟶ T.mark q) →ₗ[ℂ] (z.1 ⟶ T.swept q ⊗ T.probe q) :=
  Center.bend ℂ z (T.probe q) (c' q) (T.swept q) ∘ₗ Linear.rightComp ℂ z.1 (T.before q)

/-- The trials test the puncture `z` with the constant `σ`: every pair `(f, g)` is as close to a
pair with `i f' = j g'` as the difference `i f - j g` says. The solutions may form a space of any
dimension. This is `hi` of `selector-assembly.heat`. -/
def HasGap (z : Center C) (a' : C) [ExactPairing z.1 a'] (c' : Q → C)
    [∀ q, ExactPairing (T.probe q) (c' q)] (σ : ℝ) : Prop :=
  ∀ q (f g : z.1 ⟶ T.mark q), ∃ f' g', T.start z q f' = T.back z c' q g' ∧
    σ ^ 2 * ((traceForm a' (f - f') (f - f')).re + (traceForm a' (g - g') (g - g')).re) ≤
      (traceForm a' (T.start z q f - T.back z c' q g) (T.start z q f - T.back z c' q g)).re

/-- At the puncture `z` the trial `q₀` has the line of `f₀` as its solutions, and no other trial has
a solution. These are `hz` and `hq` of `selector-assembly.heat`. -/
structure Selects (z : Center C) (a' : C) [ExactPairing z.1 a'] (c' : Q → C)
    [∀ q, ExactPairing (T.probe q) (c' q)] (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) : Prop where
  norm : traceForm a' f₀ f₀ = 1
  solution : ∃ g₀, T.back z c' q₀ g₀ = T.start z q₀ f₀
  line : ∀ f g, T.start z q₀ f = T.back z c' q₀ g → ∃ t : ℂ, f = t • f₀
  empty : ∀ q, q ≠ q₀ → ∀ f g, T.start z q f = T.back z c' q g → f = 0

end TrialObjects

/-! ### Main statements -/

namespace Center

open Filter

section Terms

variable {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
  [DecidableEq V]

/-- The two terms are self-adjoint. No hypothesis on the letters. -/
theorem sectorTerms_selfAdjoint (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R)
    (p : Q → ℂ) {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : ∀ q, IsSelfAdjoint (K q)) (t : Fin (n * R)) :
    (sectorCellTerm v h K t)† = sectorCellTerm v h K t ∧
      (sectorBondTerm v p)† = sectorBondTerm v p := sorry

/-- The Hamiltonian has the period of one bin, at every puncture. -/
theorem sectorHamiltonian_period (z : Center C) (hz : z.2.IsUnitary) (a' X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R) (p : Q → ℂ)
    {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)}
    (hS : ∀ q x, (wordShift (n * R) (Option V) ^ R) (K q x) =
      K q ((wordShift (n * R) (Option V) ^ R) x)) :
    Commute (ringOp a' (ringRotation z X X' (n * R)).toLinearMap ^ R)
      (sectorHamiltonian z a' X X' v h p K) := sorry

/-- One self-adjoint element of the natural family algebra is the Hamiltonian at every puncture. -/
theorem sectorHamiltonian_member (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m : ℕ}
    (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ tensorPow Y m) (h : 2 ≤ n * R) (p : Q → ℂ)
    {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : ∀ q, IsSelfAdjoint (K q)) :
    letI := tensorPowExactPairing Y Y' m
    ∃ S : naturalFamilyAlgebra C Y (n * R * m), IsSelfAdjoint S ∧ ∀ (P : Puncture C)
      (f : RingSpace P.obj.obj P.dual (tensorPow Y m) (n * R)),
      block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) P P (f ≫ (blockPowerIso Y m (n * R)).hom) =
        (sectorHamiltonian P.obj.obj P.dual (tensorPow Y m) (dualPow Y' m) v h p K f ≫
          (blockPowerIso Y m (n * R)).hom : RingSpace P.obj.obj P.dual Y (n * R * m)) := sorry

end Terms

/-- **Lower bound at every puncture.** `N₀` depends only on `σ`, `c₀` and `ε`. The puncture need not
be simple and need not belong to a trial; only the gap constant of the test enters. -/
theorem sectorHamiltonian_lower {σ c₀ ε : ℝ} (hσ : 0 < σ) (hc₀ : 0 ≤ c₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ)) (_ : ∀ q, -c₀ • 1 ≤ K q)
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (x : RingSpace z a' X (n * R)),
      -(c₀ + ε) * ‖x‖ ^ 2 ≤
        (⟪x, sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q)) x⟫_ℂ).re :=
  sorry

/-- **The idle comparison.** It is an isometry, and the rotation by one bin is the shift of the bins
times the phase `p_q^{-R}`, if `p_q^N` is the inverse twist of the puncture. -/
theorem sectorComparison_rotation {Q : Type*} [Fintype Q] {T : TrialObjects C Q} (X X' : C)
    [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] (hR : 0 < R)
    {v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X} (hv : IsObjectCopies v)
    {p : Q → ℂ} (hp : ∀ q, ‖p q‖ = 1) (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] (q : Q) {f : z.1 ⟶ T.mark q}
    (hf : traceForm a' f f = 1) (hθ : p q ^ (n * R) • 𝟙 z.1 = inverseTwist z a')
    {S : SpinWords n d →L[ℂ] SpinWords n d} (hS : IsBinShift (spinWordBasis n d) S) :
    let D := sectorComparison z a' X v hR p q f
    adjoint D ∘L D = 1 ∧
      (ringOp a' (ringRotation z X X' (n * R)).toLinearMap ^ R) ∘L D = (p q ^ R)⁻¹ • (D ∘L S) :=
  sorry

/-- **Heat at a listed puncture.** If the trial `q₀` alone is selected at `z`, the heat of the
Hamiltonian at `z` is the heat of `K q₀` in trace norm. `N₀` depends only on the five numbers. -/
theorem sectorHamiltonian_heat {σ t c₀ Mtr ε : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a')
      (_ : Real.log (Module.finrank ℂ (RingSpace z a' X (n * R))) ≤ ((n * R : ℕ) : ℝ) ^ 2)
      (_ : -c₀ • 1 ≤ K q₀)
      (_ : (LinearMap.trace ℂ (SpinWords n d)
        (NormedSpace.exp (-(t / 2) • K q₀) : SpinWords n d →L[ℂ] SpinWords n d)).re ≤ Mtr),
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let D := sectorComparison z a' X v (by omega) p q₀ f₀
      traceNorm (NormedSpace.exp (-t • H) - D ∘L NormedSpace.exp (-t • K q₀) ∘L adjoint D) ≤ ε :=
  sorry

/-- **Real time at a listed puncture**, uniformly for `|t| ≤ T₀`. -/
theorem sectorHamiltonian_evolution {σ T₀ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a') (t : ℝ) (_ : |t| ≤ T₀),
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let D := sectorComparison z a' X v (by omega) p q₀ f₀
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) ∘L D -
        D ∘L NormedSpace.exp (((t : ℂ) * Complex.I) • K q₀)‖ ≤ ε := sorry

/-- **The low band at a listed puncture**: an invariant copy of the sparse code near the idle
comparison, with the program as its energy and a high floor on the complement. -/
theorem sectorHamiltonian_band {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a'),
      let B := programOnData (show 0 < R by omega) (K q₀)
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let E := sparsePrefixSpace n R (Fin d) (n * R)
      haveI : CompleteSpace E := FiniteDimensional.completeSpace ℂ _
      ∃ W : E →ₗᵢ[ℂ] RingSpace z a' X (n * R),
        (∀ x, H (W x) ∈ LinearMap.range W.toLinearMap) ∧
        ‖W.toContinuousLinearMap ∘L E.orthogonalProjectionOnto ∘L sparseInsert n R d ⟨0, by omega⟩ -
          sectorComparison z a' X v (by omega) p q₀ f₀‖ ≤ ε ∧
        (∀ x y : E, ‖⟪W x, H (W y)⟫_ℂ -
          ⟪(x : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))), B y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) ∧
        ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ,
          ((n * R : ℕ) : ℝ) ^ 36 / 4 * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := sorry

/-- `S` is the Hamiltonian with charged letters on the ring of `M = n R m` sites: at every puncture its
block is `sectorHamiltonian` on the ring of `n R` blocks of `m` sites, after the regrouping. The
analogue of `site-hamiltonian`. -/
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

/-! ### The trials of a list of punctures

The hypotheses of the main statements for a twist matching (`IsTwistMatching`) and the
dimension-weighted probe. The first three definitions are copies from db/definitions/probe.toml. -/

/-- Copy of `dimension-weighted-probe`. -/
def IsDimensionWeightedProbe (c c' : C) [ExactPairing c c'] (κ : c ⟶ c) : Prop :=
  ∃ (n : ℕ) (S : Fin n → C) (v : ∀ i, S i ⟶ c),
    (∀ i, Simple (S i)) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
    (∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) ∧
    (∀ i, v i ≫ (v i)† = 𝟙 _) ∧ (∀ i j, i ≠ j → v i ≫ (v j)† = 0) ∧
    ∑ i, (v i)† ≫ v i = 𝟙 c ∧
    κ = ∑ i, ((√((traceForm c' ((v i)† ≫ v i) ((v i)† ≫ v i)).re /
      ∑ j, (traceForm c' ((v j)† ≫ v j) ((v j)† ≫ v j)).re ^ 2) : ℝ) : ℂ) • ((v i)† ≫ v i)

/-- Copy of `probe-cup-after`. -/
def probeAfter (q : Center C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c) :
    q.1 ⟶ (q.1 ⊗ c') ⊗ c :=
  (ρ_ q.1).inv ≫ q.1 ◁ ((ε_ c c')† ≫ c' ◁ κ) ≫ (α_ q.1 c' c).inv

/-- Copy of `probe-cup-before`. -/
def probeBefore (q : Center C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c) :
    q.1 ⟶ c ⊗ (q.1 ⊗ c') :=
  (ρ_ q.1).inv ≫ q.1 ◁ (η_ c c' ≫ κ ▷ c') ≫ (α_ q.1 c c').inv ≫ (q.2.β c).hom ▷ c' ≫
    (α_ c q.1 c').hom

/-- The trials of a list of punctures with a common probe: `mark s` is the underlying object of
`ζ s`, `swept s = mark s ⊗ c'` and `probe s = c`. The half-braiding of `ζ s` enters in `before`. The
two isometry fields are the output `cup_isometry` of `centre-averaging`. -/
def probeTrials {ι : Type*} (ζ : ι → Puncture C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c)
    (h : ∀ s, probeAfter (ζ s).obj.obj c c' κ ≫ (probeAfter (ζ s).obj.obj c c' κ)† = 𝟙 _ ∧
      probeBefore (ζ s).obj.obj c c' κ ≫ (probeBefore (ζ s).obj.obj c c' κ)† = 𝟙 _) :
    TrialObjects C ι where
  mark s := (ζ s).obj.obj.1
  swept s := (ζ s).obj.obj.1 ⊗ c'
  probe _ := c
  after s := probeAfter (ζ s).obj.obj c c' κ
  before s := probeBefore (ζ s).obj.obj c c' κ
  after_isometry s := (h s).1
  before_isometry s := (h s).2

instance {ι : Type*} (ζ : ι → Puncture C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c)
    (h : ∀ s, probeAfter (ζ s).obj.obj c c' κ ≫ (probeAfter (ζ s).obj.obj c c' κ)† = 𝟙 _ ∧
      probeBefore (ζ s).obj.obj c c' κ ≫ (probeBefore (ζ s).obj.obj c c' κ)† = 𝟙 _) (s : ι) :
    ExactPairing ((probeTrials ζ c c' κ h).probe s) c' := inferInstanceAs (ExactPairing c c')

/-- For a twist matching the trials test every puncture with the constant `1`, the trial `s` alone is
selected at `ζ s`, and the phase `e^{-2πi spin s / N}` has the inverse twist of `ζ s` as its `N`-th
power. So all hypotheses on the test hold in the main statements. From `centre-averaging.test`,
`probe-kernel.line`, `probe-kernel.empty` and `IsTwistMatching.twist`. -/
theorem probeTrials_matching {ι : Type*} {ζ : ι → Puncture C} {spin : ι → ℝ}
    (hζ : IsTwistMatching ζ spin) (c c' : C) [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ)
    (h : ∀ s, probeAfter (ζ s).obj.obj c c' κ ≫ (probeAfter (ζ s).obj.obj c c' κ)† = 𝟙 _ ∧
      probeBefore (ζ s).obj.obj c c' κ ≫ (probeBefore (ζ s).obj.obj c c' κ)† = 𝟙 _) :
    (∀ (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'],
      (probeTrials ζ c c' κ h).HasGap z a' (fun _ ↦ c') 1) ∧
    (∀ s, ∃ f₀ : (ζ s).obj.obj.1 ⟶ (ζ s).obj.obj.1, (∃ t : ℂ, f₀ = t • 𝟙 (ζ s).obj.obj.1) ∧
      (probeTrials ζ c c' κ h).Selects (ζ s).obj.obj (ζ s).dual (fun _ ↦ c') s f₀) ∧
    ∀ s (N : ℕ), 0 < N → Complex.exp (-(2 * Real.pi * spin s / N) * Complex.I) ^ N •
      𝟙 (ζ s).obj.obj.1 = inverseTwist (ζ s).obj.obj (ζ s).dual := sorry

end Center

end CategoryTheory
