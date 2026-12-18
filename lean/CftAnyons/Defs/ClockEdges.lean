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

/-- Mark count one means there is a unique marked site. `db: mark-count` -/
theorem markCount_eq_one_iff {w : Fin n → ClockLetter Q n} :
    markCount w = 1 ↔ ∃ j, ∀ i, (w i).IsMark ↔ i = j := by
  rw [markCount, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨⟨j, hj⟩, h⟩
    exact ⟨j, fun i ↦ ⟨fun hi ↦ congrArg Subtype.val (h ⟨i, hi⟩), fun hi ↦ hi ▸ hj⟩⟩
  · rintro ⟨j, h⟩
    exact ⟨⟨j, (h j).mpr rfl⟩, fun i ↦ Subtype.ext ((h i).mp i.property)⟩

namespace MoveEdge

/-- The original word of a clock move edge. `db: clock-move-edge-source` -/
def src (e : MoveEdge Q n) : Fin n → ClockLetter Q n := e.1.1

/-- The word after the move is applied. `db: clock-move-edge-target` -/
def tgt (e : MoveEdge Q n) : Fin n → ClockLetter Q n := replacePair e.1.1 e.1.2.1 e.1.2.2

/-- The edge weight is `δ` for moves out of the idle mark and one otherwise.
`db: clock-move-edge-weight` -/
def weight (δ : ℝ) (e : MoveEdge Q n) : ℝ := match e.1.1 e.1.2.1 with | .B0 _ => δ | _ => 1

private theorem move_marks {a b : ClockLetter Q n × ClockLetter Q n} (h : ClockLetter.Move a b) :
    (a.1.IsMark ↔ b.1.IsMark) ∧ (a.2.IsMark ↔ b.2.IsMark) ∧ a.1 ≠ a.2 := by
  cases h <;> simp [ClockLetter.IsMark]

/-- The two sites of a clock move edge are distinct. `db: clock-move-edge` -/
theorem site_ne_next (e : MoveEdge Q n) : e.1.2.1 ≠ finRotate n e.1.2.1 :=
  fun h ↦ (move_marks e.2).2.2 (congrArg e.src h)

/-- The letters at the edge sites in the target word. `db: clock-move-edge` -/
theorem tgt_pair (e : MoveEdge Q n) :
    (e.tgt e.1.2.1, e.tgt (finRotate n e.1.2.1)) = e.1.2.2 := by
  simp only [tgt, replacePair, Function.update_of_ne e.site_ne_next, Function.update_self,
    Prod.eta]

/-- Clock moves preserve the marked sites. `db: clock-move-edge` -/
theorem isMark_tgt_iff (e : MoveEdge Q n) (i : Fin n) : (e.tgt i).IsMark ↔ (e.src i).IsMark := by
  by_cases hs : i = finRotate n e.1.2.1
  · subst i
    rw [show e.tgt _ = e.1.2.2.2 from congrArg Prod.snd e.tgt_pair]
    exact (move_marks e.2).2.1.symm
  by_cases hj : i = e.1.2.1
  · subst i
    rw [show e.tgt _ = e.1.2.2.1 from congrArg Prod.fst e.tgt_pair]
    exact (move_marks e.2).1.symm
  · simp only [tgt, replacePair, src, Function.update_of_ne hs, Function.update_of_ne hj]

/-- Restoring the original pair in the target recovers the source. `db: clock-move-edge` -/
theorem replacePair_tgt (e : MoveEdge Q n) :
    replacePair e.tgt e.1.2.1 (e.src e.1.2.1, e.src (finRotate n e.1.2.1)) = e.src := by
  funext i
  simp only [replacePair, tgt, Function.update_apply]
  split <;> (try split) <;> first | rfl | simp_all only

end MoveEdge

namespace HopEdge

/-- The original word of a hop edge. `db: hop-edge-source` -/
def src (e : HopEdge Q n) : Fin n → ClockLetter Q n := e.1.1

/-- The word after the idle mark hops forward. `db: hop-edge-target` -/
def tgt (e : HopEdge Q n) : Fin n → ClockLetter Q n := replacePair e.1.1 e.1.2.1 (.R, .B0 e.1.2.2)

/-- The two sites of a hop edge are distinct. `db: hop-edge` -/
theorem site_ne_next (e : HopEdge Q n) : e.1.2.1 ≠ finRotate n e.1.2.1 := by
  intro h
  have hh := congrArg e.src h
  rw [show e.src e.1.2.1 = .B0 e.1.2.2 from e.2.1,
    show e.src (finRotate n e.1.2.1) = .R from e.2.2] at hh
  cases hh

/-- The letters at the edge sites in the target word. `db: hop-edge` -/
theorem tgt_pair (e : HopEdge Q n) :
    (e.tgt e.1.2.1, e.tgt (finRotate n e.1.2.1)) = (.R, .B0 e.1.2.2) := by
  simp only [tgt, replacePair, Function.update_of_ne e.site_ne_next, Function.update_self]

/-- The marked sites of the target are obtained by swapping the two hop sites. `db: hop-edge` -/
theorem isMark_tgt_iff (e : HopEdge Q n) (i : Fin n) :
    (e.tgt i).IsMark ↔ (e.src (Equiv.swap e.1.2.1 (finRotate n e.1.2.1) i)).IsMark := by
  by_cases hs : i = finRotate n e.1.2.1
  · subst i
    rw [Equiv.swap_apply_right,
      show e.tgt _ = .B0 e.1.2.2 from congrArg Prod.snd e.tgt_pair]
    exact (congrArg ClockLetter.IsMark e.2.1).symm.to_iff
  by_cases hj : i = e.1.2.1
  · subst i
    rw [Equiv.swap_apply_left, show e.tgt _ = .R from congrArg Prod.fst e.tgt_pair]
    exact (congrArg ClockLetter.IsMark e.2.2).symm.to_iff
  · simp only [tgt, replacePair, src, Function.update_of_ne hs, Function.update_of_ne hj,
      Equiv.swap_apply_of_ne_of_ne hj hs]

/-- A hop preserves the total number of marks. `db: hop-edge` -/
theorem markCount_tgt (e : HopEdge Q n) : markCount e.tgt = markCount e.src :=
  Nat.card_congr <| (Equiv.swap e.1.2.1 (finRotate n e.1.2.1)).subtypeEquiv e.isMark_tgt_iff

end HopEdge

variable [Fintype Q] [DecidableEq Q]

/-- The clock move edges are a finite subtype of word, site and replacement triples. -/
instance : Fintype (MoveEdge Q n) := by
  classical
  exact Subtype.fintype _

end

end CftAnyons
