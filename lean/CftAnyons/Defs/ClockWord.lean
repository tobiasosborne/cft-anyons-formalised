/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Clock letters and cyclic clock words -/

@[expose] public section

namespace CftAnyons

/-- Letters for the length-`n` clock with candidate labels in `Q`. `db: clock-letter` -/
inductive ClockLetter (Q : Type*) (n : ℕ)
  | B0 (q : Q)
  | A (q : Q)
  | B1 (q : Q)
  | P (q : Q)
  | R
  | L (q : Q)
  | H (q : Q)
  | D (q : Q) (i : ℕ) (hi : 1 ≤ i) (hn : i + 2 ≤ n)
  | G (q : Q) (i : ℕ) (hi : 1 ≤ i) (hn : i + 1 ≤ n)

namespace ClockLetter

variable {Q : Type*} {n : ℕ}

/-- The four types of marked letters. `db: clock-mark` -/
def IsMark : ClockLetter Q n → Prop
  | .B0 _ | .A _ | .B1 _ | .P _ => True
  | _ => False

/-- The allowed ordered pairs of letters in a clock word. `db: clock-adjacency` -/
inductive Adj : ClockLetter Q n → ClockLetter Q n → Prop
  | rr : Adj .R .R
  | ll (q : Q) : Adj (.L q) (.L q)
  | lh (q : Q) : Adj (.L q) (.H q)
  | hr (q : Q) : Adj (.H q) .R
  | dd (q : Q) {i : ℕ} (hi : 1 ≤ i) (hn : i + 1 + 2 ≤ n) :
      Adj (.D q i hi (by omega)) (.D q (i + 1) (by omega) hn)
  | dg (q : Q) {i : ℕ} (hi : 1 ≤ i) (hn : i + 2 ≤ n) :
      Adj (.D q i hi hn) (.G q (i + 1) (by omega) (by omega))
  | gr (q : Q) {i : ℕ} (hi : 1 ≤ i) (hn : i + 2 ≤ n) :
      Adj (.G q i hi (by omega)) .R
  | b0r (q : Q) : Adj (.B0 q) .R
  | al (q : Q) : Adj (.A q) (.L q)
  | ah (q : Q) : Adj (.A q) (.H q)
  | b1l (q : Q) : Adj (.B1 q) (.L q)
  | pd (q : Q) (hn : 3 ≤ n) : Adj (.P q) (.D q 1 (by omega) hn)
  | pg (q : Q) (hn : 2 ≤ n) : Adj (.P q) (.G q 1 (by omega) hn)
  | rb0 (q : Q) : Adj .R (.B0 q)
  | ra (q : Q) : Adj .R (.A q)
  | ha (q : Q) : Adj (.H q) (.A q)
  | lb1 (q : Q) : Adj (.L q) (.B1 q)
  | rp (q : Q) : Adj .R (.P q)
  | gp (q : Q) {i : ℕ} (hi : 1 ≤ i) (hn : i + 1 = n) :
      Adj (.G q i hi (by omega)) (.P q)

/-- The five clock moves, from the source pair to the target pair. `db: clock-move` -/
inductive Move : ClockLetter Q n × ClockLetter Q n → ClockLetter Q n × ClockLetter Q n → Prop
  | b0r_ah (q : Q) : Move (.B0 q, .R) (.A q, .H q)
  | hr_lh (q : Q) : Move (.H q, .R) (.L q, .H q)
  | lb1_ha (q : Q) : Move (.L q, .B1 q) (.H q, .A q)
  | b0r_pg (q : Q) (hn : 2 ≤ n) : Move (.B0 q, .R) (.P q, .G q 1 (by omega) hn)
  | gr_dg (q : Q) {i : ℕ} (hi : 1 ≤ i) (hn : i + 2 ≤ n) :
      Move (.G q i hi (by omega), .R) (.D q i hi hn, .G q (i + 1) (by omega) (by omega))

end ClockLetter

/-- A word is legal when every cyclically adjacent pair is allowed. `db: clock-word` -/
def IsClockWord {Q : Type*} {n : ℕ} (w : Fin n → ClockLetter Q n) : Prop :=
  ∀ j, (w j).Adj (w (finRotate n j))

end CftAnyons
