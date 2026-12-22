/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockEdges
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.SectorHamiltonian

/-!
# Clock words with charged letters on the ring

The states of the ring whose cells carry the clock letters of a word `w`, with any data, form a
subspace of the ring space, the sector of `w`. On these sectors the ring Hamiltonian with charged
letters is a clock form: rows for the move edges, hops for the hop edges and a program. This file
has the operators of that form.

## Main definitions

* `CategoryTheory.HomSpace`: the morphisms between two objects as a Hilbert space.
* `CategoryTheory.moveGate`: the gate of a clock move, without a weight.
* `CategoryTheory.Center.unusedSectorAt`: the projection onto the states with no letter in a cell.
* `CategoryTheory.Center.wordSector`, `CategoryTheory.Center.wordSectorMap`: the sector of a clock
  word and the sum of all sectors.
* `CftAnyons.MoveEdge.kind`: the kind of the move of a move edge.
* `CategoryTheory.Center.readPair`, `CategoryTheory.Center.RowSpace`,
  `CategoryTheory.Center.rowSource`, `CategoryTheory.Center.rowTarget`: the rows of a move edge.
* `CategoryTheory.Center.sectorHop`, `CategoryTheory.Center.sectorProgram`: the hop of a hop edge
  and the program on a sector.
-/

@[expose] public section

universe v u

noncomputable section

namespace CftAnyons.MoveEdge

variable {Q : Type*} {n R : ℕ}

/-- The kind of the move of a move edge. `db: clock-move-edge-kind` -/
def kind (e : MoveEdge Q (n * R)) : ClockMove Q (n * R) :=
  Classical.choose ((ClockMove.move_iff _ _).1 e.2)

/-- The source pair of the kind are the letters of the source word at the two cells of the edge.
`db: clock-move-edge-kind` -/
theorem kind_src (e : MoveEdge Q (n * R)) :
    e.kind.src = (e.src e.1.2.1, e.src (finRotate (n * R) e.1.2.1)) :=
  (Classical.choose_spec ((ClockMove.move_iff _ _).1 e.2)).1

/-- The target pair of the kind is the replacement pair of the edge. `db: clock-move-edge-kind` -/
theorem kind_tgt (e : MoveEdge Q (n * R)) : e.kind.tgt = e.1.2.2 :=
  (Classical.choose_spec ((ClockMove.move_iff _ _).1 e.2)).2

end CftAnyons.MoveEdge

namespace CategoryTheory

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The morphisms `a ⟶ V`, as a type synonym that carries the dual `a'` of `a`, whose pairing gives
the inner product of the trace form. `db: hom-hilbert-space` -/
def HomSpace (a _a' V : C) : Type v := a ⟶ V

variable [DaggerCategory C] [IsUnitaryFusionCategory C]

section HomSpace

variable (a a' V : C) [ExactPairing a a']

/-- The norm of the trace form. `db: hom-hilbert-space` -/
instance : NormedAddCommGroup (HomSpace a a' V) :=
  (traceFormCore (X := a) V a').toNormedAddCommGroup

/-- The inner product of the trace form. `db: hom-hilbert-space` -/
instance : InnerProductSpace ℂ (HomSpace a a' V) := .ofCore (traceFormCore (X := a) V a').toCore

instance : FiniteDimensional ℂ (HomSpace a a' V) := inferInstanceAs (FiniteDimensional ℂ (a ⟶ V))

instance : CompleteSpace (HomSpace a a' V) := FiniteDimensional.completeSpace ℂ _

/-! The additive group and the scalar action are those of the morphism space, and the Hilbert space
of the ring is the case of a tensor power. -/

example : (inferInstance : AddCommGroup (HomSpace a a' V)) =
    inferInstanceAs (AddCommGroup (a ⟶ V)) := rfl

example : (inferInstance : Module ℂ (HomSpace a a' V)) =
    inferInstanceAs (Module ℂ (a ⟶ V)) := rfl

example (z : Center C) [ExactPairing z.1 a'] (Y : C) (M : ℕ) :
    (inferInstance : NormedAddCommGroup (Center.RingSpace z a' Y M)) =
      inferInstanceAs (NormedAddCommGroup (HomSpace z.1 a' (tensorPow Y M))) := rfl

end HomSpace

variable {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]

section MoveGate

variable {X : C} (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)

open Classical in
/-- The gate of the move `μ`: every pair of letters of the source goes to the pair of letters of the
target with the same data, and the object by the isometry of the move. Without a weight.
`db: move-gate` -/
def moveGate (μ : ClockMove Q (n * R)) : tensorPow X 2 ⟶ tensorPow X 2 :=
  ∑ x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget,
    ∑ y : Payload n R V μ.tgt.1.forget × Payload n R V μ.tgt.2.forget,
      if pairData y = pairData x then
        (letterPair (v ⟨μ.src.1, x.1⟩) (v ⟨μ.src.2, x.2⟩))† ≫ T.move μ ≫
          letterPair (v ⟨μ.tgt.1, y.1⟩) (v ⟨μ.tgt.2, y.2⟩)
      else 0

end MoveGate

namespace Center

variable (z : Center C) (a' X X' : C) [ExactPairing z.1 a'] [ExactPairing X X']
  (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)

/-- The projection onto the states whose cell `j` carries no letter.
`db: sector-unused-projection` -/
def unusedSectorAt (h : 1 ≤ n * R) (j : ℤ) :
    RingSpace z a' X (n * R) →L[ℂ] RingSpace z a' X (n * R) :=
  ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) j
    (𝟙 _ - letterProjection v fun _ ↦ True))

/-- The states of the clock word `w`: the span of the words whose cell `i` carries a letter with the
clock letter `w i`, with any data. `db: word-sector` -/
def wordSector (w : Fin (n * R) → ClockLetter Q (n * R)) :
    Submodule ℂ (RingSpace z a' X (n * R)) :=
  Submodule.span ℂ {ψ | ∃ (x : ∀ i, Payload n R V (w i).forget)
    (f : z.1 ⟶ wordObj (n * R) fun i ↦ T.obj (w i)),
    ψ = f ≫ objectWord (n * R) fun i ↦ v ⟨w i, x i⟩}

/-- The sum of the word sectors, mapped into the ring. `db: word-sector-map` -/
def wordSectorMap : PiLp 2 (fun w ↦ wordSector z a' X v w) →L[ℂ] RingSpace z a' X (n * R) :=
  ∑ w, (wordSector z a' X v w).subtypeL ∘L PiLp.proj 2 (fun w ↦ wordSector z a' X v w) w

/-- Read a pair of cells: turn the ring back by `j` cells and compose with `g` on the first two.
`db: read-pair` -/
def readPair (h : 2 ≤ n * R) (j : ℤ) {Z : C} (g : tensorPow X 2 ⟶ Z) :
    RingSpace z a' X (n * R) →L[ℂ] HomSpace z.1 a' (Z ⊗ tensorPow X (n * R - 2)) :=
  LinearMap.toContinuousLinearMap (E := RingSpace z a' X (n * R))
    (F' := HomSpace z.1 a' (Z ⊗ tensorPow X (n * R - 2)))
    (Linear.rightComp ℂ z.1 ((tensorPowIso X (show 2 + (n * R - 2) = n * R by omega)).inv ≫
      g ▷ tensorPow X (n * R - 2)) ∘ₗ ((ringRotation z X X' (n * R)) ^ (-j)).toLinearMap)

/-- The space of the rows of a move edge: for all data of the source pair a morphism from the
puncture to the target pair and the other cells. `db: row-space` -/
abbrev RowSpace (e : MoveEdge Q (n * R)) : Type _ :=
  PiLp 2 fun _ : Payload n R V e.kind.src.1.forget × Payload n R V e.kind.src.2.forget ↦
    HomSpace z.1 a' ((T.obj e.kind.tgt.1 ⊗ T.obj e.kind.tgt.2) ⊗ tensorPow X (n * R - 2))

/-- The source part of the rows of a move edge. `db: row-source` -/
def rowSource (h : 2 ≤ n * R) (e : MoveEdge Q (n * R)) :
    wordSector z a' X v e.src →L[ℂ] RowSpace (T := T) (V := V) z a' X e :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun x ↦ readPair z a' X X' h (e.1.2.1 : ℕ)
      ((letterPair (v ⟨e.kind.src.1, x.1⟩) (v ⟨e.kind.src.2, x.2⟩))† ≫ T.move e.kind)) ∘L
    (wordSector z a' X v e.src).subtypeL

open Classical in
/-- The target part of the rows of a move edge. `db: row-target` -/
def rowTarget (h : 2 ≤ n * R) (e : MoveEdge Q (n * R)) :
    wordSector z a' X v e.tgt →L[ℂ] RowSpace (T := T) (V := V) z a' X e :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun x ↦ readPair z a' X X' h (e.1.2.1 : ℕ)
      (∑ y : Payload n R V e.kind.tgt.1.forget × Payload n R V e.kind.tgt.2.forget,
        if pairData y = pairData x then
          (letterPair (v ⟨e.kind.tgt.1, y.1⟩) (v ⟨e.kind.tgt.2, y.2⟩))† else 0)) ∘L
    (wordSector z a' X v e.tgt).subtypeL

/-- The hop of a hop edge: the hop gate of the bond, from the source sector to the target sector.
`db: sector-hop` -/
def sectorHop (h : 2 ≤ n * R) (e : HopEdge Q (n * R)) :
    wordSector z a' X v e.src →L[ℂ] wordSector z a' X v e.tgt :=
  (wordSector z a' X v e.tgt).orthogonalProjectionOnto ∘L
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (e.1.2.1 : ℕ)
      (hopGate v e.1.2.2)) ∘L (wordSector z a' X v e.src).subtypeL

/-- The program on the states of a clock word: the sum of the program gates, cut down to the sector.
`db: sector-program` -/
def sectorProgram [DecidableEq V] (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (w : Fin (n * R) → ClockLetter Q (n * R)) :
    wordSector z a' X v w →L[ℂ] wordSector z a' X v w :=
  (wordSector z a' X v w).orthogonalProjectionOnto ∘L
    (∑ t : Fin (n * R), ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (t : ℤ)
      (sectorProgramGate v h K t))) ∘L (wordSector z a' X v w).subtypeL

end Center

end CategoryTheory
