/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Sparse words on a ring

A sparse word has one spin letter per block, always at the same offset.
-/

@[expose] public section

namespace CftAnyons

/-- The word with letter `x j` at each position `s + j * R` and blanks elsewhere. The position `t`
lies in block `t / R` at offset `t % R`. `db: sparse-word` -/
def sparseWord {n R : ℕ} {V : Type*} (s : Fin R) (x : Fin n → V) :
    Fin (n * R) → Option V := fun t ↦
  if t.modNat = s then some (x t.divNat) else none

/-- The position `finProdFinEquiv (j, r)` is `r + R * j`. A sparse word with offset `s` has a letter
there exactly when `r = s`, and then it is `x j`. `db: sparse-word` -/
theorem sparseWord_finProdFinEquiv {n R : ℕ} {V : Type*} (s r : Fin R) (x : Fin n → V)
    (j : Fin n) : sparseWord s x (finProdFinEquiv (j, r)) = if r = s then some (x j) else none := by
  have h := finProdFinEquiv.symm_apply_apply (j, r)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  rw [sparseWord, h.1, h.2]

end CftAnyons
