/-
Copyright (c) 2026 Tobias J. Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias J. Osborne
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Ring.Abs

/-! # Bandwidth of a finite matrix -/

@[expose] public section

namespace CftAnyons.Matrix

/-- Entries more than `R` sites from the diagonal vanish. `db: bandwidth` -/
def BandwidthLE {m n : ℕ} {α : Type*} [Zero α]
    (U : Matrix (Fin m) (Fin n) α) (R : ℕ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (R : ℤ) < |(i : ℤ) - (j : ℤ)| → U i j = 0

end CftAnyons.Matrix
