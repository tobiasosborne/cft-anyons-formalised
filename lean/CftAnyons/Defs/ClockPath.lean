/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockWord
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Words along the clock paths -/

@[expose] public section

namespace CftAnyons

variable {Q : Type*} {n : ℕ}

/-- The four kinds of legal words with one mark: the idle word, the sweep with its head at offset
`y + 1`, the finished word, and the branch with its head at offset `k + 1`. `db: clock-path-step` -/
inductive ClockStep (n : ℕ)
  | idle
  | sweep (y : Fin (n - 1))
  | done
  | branch (k : Fin (n - 1))

/-- The legal word with one mark of candidate `q` at site `j` and kind `s`. `db: clock-path-word` -/
def clockPathWord (q : Q) (j : Fin n) (s : ClockStep n) (t : Fin n) : ClockLetter Q n :=
  let r : ℕ := ((t - j : Fin n) : ℕ)
  match s with
  | .idle => if r = 0 then .B0 q else .R
  | .sweep y =>
      if r = 0 then .A q else if r < y.val + 1 then .L q
      else if r = y.val + 1 then .H q else .R
  | .done => if r = 0 then .B1 q else .L q
  | .branch k =>
      if hz : r = 0 then .P q
      else if hl : r < k.val + 1 then .D q r (by omega) (by have := k.isLt; omega)
      else if r = k.val + 1 then .G q (k.val + 1) (by omega) (by have := k.isLt; omega) else .R

end CftAnyons
