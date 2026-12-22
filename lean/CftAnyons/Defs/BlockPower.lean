/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorPower

/-!
# Regrouping a power of blocks

A tensor power of blocks `Y^m` is a tensor power of `Y`. The first block comes first.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The regrouping `(Y^m)^N ≅ Y^(N * m)` of `N` blocks of `m` factors, composed of associators and
unitors. `db: block-power-iso` -/
def blockPowerIso (Y : C) (m : ℕ) : (N : ℕ) → (tensorPow (tensorPow Y m) N ≅ tensorPow Y (N * m))
  | 0 => eqToIso (by rw [Nat.zero_mul]; rfl)
  | N + 1 => whiskerLeftIso (tensorPow Y m) (blockPowerIso Y m N) ≪≫
      tensorPowIso Y (by rw [Nat.succ_mul, Nat.add_comm])

/-- Regrouping no blocks is the identity of the unit, up to `0 * m = 0`. `db: block-power-iso` -/
theorem blockPowerIso_zero (Y : C) (m : ℕ) :
    blockPowerIso Y m 0 = eqToIso (by rw [Nat.zero_mul]; rfl) := rfl

/-- Regrouping one more block regroups the remaining blocks first. `db: block-power-iso` -/
theorem blockPowerIso_succ (Y : C) (m N : ℕ) (h : m + N * m = (N + 1) * m) :
    blockPowerIso Y m (N + 1) =
      whiskerLeftIso (tensorPow Y m) (blockPowerIso Y m N) ≪≫ tensorPowIso Y h := rfl

end CategoryTheory
