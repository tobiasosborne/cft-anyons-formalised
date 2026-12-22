/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.FusionCategory
public import CftAnyons.Defs.PairWord
public import CftAnyons.Defs.SectorLetter

/-!
# Gates with charged letters

Let `v p : T.obj p.1 ⟶ X` be one morphism for every decorated letter `p`, from the object that the
clock letter carries. The gates of the ring Hamiltonian are endomorphisms of one and of two cells
`X` built from these letters. They are the terms of the clock with unit letters
(`CategoryTheory.Center.clockSiteTerm`, `CategoryTheory.Center.clockBondTerm`), with the objects
carried along by the isometries of the trials. No puncture enters here.

## Main definitions

* `CategoryTheory.violationGate`, `CategoryTheory.moveRowGate`, `CategoryTheory.selectorGate`: the
  selector on two cells and its parts.
* `CategoryTheory.hopGate`, `CategoryTheory.sectorHoppingGate`: the hopping of the idle marks.
* `CategoryTheory.letterProjection`, `CategoryTheory.sectorProgramGate`: the gates on one cell.
* `CategoryTheory.sectorCellTerm`, `CategoryTheory.sectorBondTerm`: the two terms of the
  Hamiltonian.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
  (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)

open Classical in
/-- The violation gate `∑ |a, b⟩⟨a, b|` over the pairs of letters that are not allowed.
`db: violation-gate` -/
def violationGate : tensorPow X 2 ⟶ tensorPow X 2 :=
  ∑ a : SectorLetter Q n R V, ∑ b : SectorLetter Q n R V,
    if a.1.Adj b.1 then 0 else (letterPair (v a) (v b))† ≫ letterPair (v a) (v b)

open Classical in
/-- The row of the move `μ` with the data `x` of the source: the component of a state on the target
letters with the same data, minus the weighted component on the source letters, carried to the
object of the target by the isometry of the move. `db: move-row-gate` -/
def moveRowGate (δ : ℝ) (μ : ClockMove Q (n * R))
    (x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget) :
    tensorPow X 2 ⟶ T.obj μ.tgt.1 ⊗ T.obj μ.tgt.2 :=
  (∑ y : Payload n R V μ.tgt.1.forget × Payload n R V μ.tgt.2.forget,
      if pairData y = pairData x then (letterPair (v ⟨μ.tgt.1, y.1⟩) (v ⟨μ.tgt.2, y.2⟩))† else 0) -
    (μ.weight δ : ℂ) • ((letterPair (v ⟨μ.src.1, x.1⟩) (v ⟨μ.src.2, x.2⟩))† ≫ T.move μ)

/-- The selector gate: the violations plus the squares of all rows. `db: selector-gate` -/
def selectorGate (δ : ℝ) : tensorPow X 2 ⟶ tensorPow X 2 :=
  violationGate v + ∑ μ : ClockMove Q (n * R), ∑ x, moveRowGate v δ μ x ≫ (moveRowGate v δ μ x)†

open Classical in
/-- The hop of the idle mark of the trial `q` into the next cell, which must carry `R`. The data
stay in place. `db: hop-gate` -/
def hopGate (q : Q) : tensorPow X 2 ⟶ tensorPow X 2 :=
  ∑ x : Payload n R V (.B0 ()) × Payload n R V .R, ∑ y : Payload n R V .R × Payload n R V (.B0 ()),
    if pairData x = pairData y then
      (letterPair (v ⟨.B0 q, x.1⟩) (v ⟨.R, x.2⟩))† ≫ (ρ_ (T.mark q)).hom ≫ (λ_ (T.mark q)).inv ≫
        letterPair (v ⟨.R, y.1⟩) (v ⟨.B0 q, y.2⟩)
    else 0

/-- The hopping gate `-∑_q (p_q h_q + h.c.)`. `db: sector-hopping-gate` -/
def sectorHoppingGate (p : Q → ℂ) : tensorPow X 2 ⟶ tensorPow X 2 :=
  -∑ q, (p q • hopGate v q + star (p q) • (hopGate v q)†)

/-- The projection onto the letters of a cell that satisfy a condition. `db: letter-projection` -/
def letterProjection (s : SectorLetter Q n R V → Prop) [DecidablePred s] :
    tensorPow X 1 ⟶ tensorPow X 1 :=
  (∑ a, if s a then (v a)† ≫ v a else 0) ▷ 𝟙_ C

/-- The program at the cell `t`: a final collecting head of the trial `q`, which has read all data,
gets `Z / δ²` times the energy `K q` of the data, which are put back in their order on the ring.
The matrix is that of the clock with units (`programSite`). `db: sector-program-gate` -/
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
letter, the cost `s²⁰ (2 - N⁻²)` of a mark, a constant, and the program at `t`.
`db: sector-cell-term` -/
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
and the hopping at the weight `s²⁰`, `s = N²`. `db: sector-bond-term` -/
def sectorBondTerm (p : Q → ℂ) : tensorPow X 2 ⟶ tensorPow X 2 :=
  let s := ((n * R : ℕ) : ℝ) ^ 2
  ((s ^ 54 : ℝ) : ℂ) • selectorGate v s⁻¹ + ((s ^ 20 : ℝ) : ℂ) • sectorHoppingGate v p

end CategoryTheory
