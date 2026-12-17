/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FusionTable

/-!
# The half-`E₈` fusion ring

The fusion ring on four self-dual labels `1, x, y, t` with `x² = 1 + x + y`, `x y = x + 2 y + t`,
`x t = y`, `y² = 1 + 2 x + 3 y + t`, `y t = x + y` and `t² = 1 + t`. It is defined by this table.
That it is the Grothendieck ring of the even part of the `E₈` module category of `SU(2)` at level
`28` is not used or proved here.

## Main definitions

* `CftAnyons.HalfE8.Label`: the four labels.
* `CftAnyons.HalfE8.fusionTable`: the multiplicities, with the axioms checked by computation.
* `CftAnyons.HalfE8.fusionRing`: the fusion ring.
-/

@[expose] public section

namespace CftAnyons.HalfE8

/-- The labels of the half-`E₈` fusion ring. `db: half-e8-labels` -/
inductive Label
  /-- The unit label. -/
  | one
  /-- The label with dimension `1 + 2 cos (π / 15)`. -/
  | x
  /-- The product of `x` and `t`. -/
  | y
  /-- The Fibonacci label. -/
  | t
  deriving DecidableEq, Repr

-- `deriving Fintype` fails for enumerations in Mathlib `v4.36.0`.
instance : Fintype Label where
  elems := {.one, .x, .y, .t}
  complete := by rintro ⟨⟩ <;> decide

/-- A sum over the four labels. `db: half-e8-labels` -/
theorem Label.sum_eq {M : Type*} [AddCommMonoid M] (f : Label → M) :
    ∑ i, f i = f .one + f .x + f .y + f .t := by
  rw [show (Finset.univ : Finset Label) = {.one, .x, .y, .t} from rfl]
  simp [add_assoc]

/-- The multiplication table of the half-`E₈` fusion ring. Every label is self-dual.
`db: half-e8-fusion-table` -/
def fusionTable : FusionTable Label where
  mult
    | .one, b, c => if b = c then 1 else 0
    | a, .one, c => if a = c then 1 else 0
    | .x, .x, c => match c with | .one => 1 | .x => 1 | .y => 1 | .t => 0
    | .x, .y, c | .y, .x, c => match c with | .one => 0 | .x => 1 | .y => 2 | .t => 1
    | .x, .t, c | .t, .x, c => match c with | .one => 0 | .x => 0 | .y => 1 | .t => 0
    | .y, .y, c => match c with | .one => 1 | .x => 2 | .y => 3 | .t => 1
    | .y, .t, c | .t, .y, c => match c with | .one => 0 | .x => 1 | .y => 1 | .t => 0
    | .t, .t, c => match c with | .one => 1 | .x => 0 | .y => 0 | .t => 1
  unit := .one
  dual := id
  unit_mult := by decide
  mult_assoc := by decide
  dual_dual := by decide
  mult_unit := by decide
  mult_dual := by decide

/-- The half-`E₈` fusion ring. `db: half-e8-fusion-ring` -/
noncomputable def fusionRing : FusionRing Label fusionTable.Carrier := fusionTable.toFusionRing

end CftAnyons.HalfE8
