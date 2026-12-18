/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockWord
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-! # Cyclic pair replacements and clock edges -/

@[expose] public section

namespace CftAnyons

noncomputable section

variable {Q : Type*} {n : ℕ}

/-- Replace a pair of cyclic neighbours by the given letters. `db: pair-replacement` -/
def replacePair (w : Fin n → ClockLetter Q n) (j : Fin n) (p : ClockLetter Q n × ClockLetter Q n) :
    Fin n → ClockLetter Q n :=
  Function.update (Function.update w j p.1) (finRotate n j) p.2

/-- Count the marked sites in a word. `db: mark-count` -/
def markCount (w : Fin n → ClockLetter Q n) : ℕ := Nat.card {j // (w j).IsMark}

/-- Count the cyclic pairs that violate the clock adjacency relation. `db: violation-count` -/
def violationCount (w : Fin n → ClockLetter Q n) : ℕ :=
  Nat.card {j // ¬ (w j).Adj (w (finRotate n j))}

/-- A directed clock move at a site of a source word. `db: clock-move-edge` -/
abbrev MoveEdge (Q : Type*) (n : ℕ) :=
  {e : (Fin n → ClockLetter Q n) × Fin n × (ClockLetter Q n × ClockLetter Q n) //
    ClockLetter.Move (e.1 e.2.1, e.1 (finRotate n e.2.1)) e.2.2}

/-- A directed idle-mark hop into the next site, which must carry `R`. `db: hop-edge` -/
abbrev HopEdge (Q : Type*) (n : ℕ) :=
  {e : (Fin n → ClockLetter Q n) × Fin n × Q //
    e.1 e.2.1 = .B0 e.2.2 ∧ e.1 (finRotate n e.2.1) = .R}

namespace MoveEdge

/-- The original word of a clock move edge. `db: clock-move-edge-source` -/
def src (e : MoveEdge Q n) : Fin n → ClockLetter Q n := e.1.1

/-- The word after the move is applied. `db: clock-move-edge-target` -/
def tgt (e : MoveEdge Q n) : Fin n → ClockLetter Q n := replacePair e.1.1 e.1.2.1 e.1.2.2

/-- The edge weight is `δ` for moves out of the idle mark and one otherwise.
`db: clock-move-edge-weight` -/
def weight (δ : ℝ) (e : MoveEdge Q n) : ℝ := match e.1.1 e.1.2.1 with | .B0 _ => δ | _ => 1

end MoveEdge

namespace HopEdge

/-- The original word of a hop edge. `db: hop-edge-source` -/
def src (e : HopEdge Q n) : Fin n → ClockLetter Q n := e.1.1

/-- The word after the idle mark hops forward. `db: hop-edge-target` -/
def tgt (e : HopEdge Q n) : Fin n → ClockLetter Q n := replacePair e.1.1 e.1.2.1 (.R, .B0 e.1.2.2)

end HopEdge

variable [Fintype Q] [DecidableEq Q]

/-- The clock move edges are a finite subtype of word, site and replacement triples. -/
instance : Fintype (MoveEdge Q n) := by
  classical
  exact Subtype.fintype _

end

end CftAnyons
