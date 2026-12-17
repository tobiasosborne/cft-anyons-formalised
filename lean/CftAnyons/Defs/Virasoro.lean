/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Data.Int.Cast.Field
public import Mathlib.Tactic.Ring

/-!
# Virasoro relations and Möbius Ward identities

Both are conditions on a family `L : ℤ → A` in a Lie algebra `A` over a field `K`. Mathlib has no
Virasoro algebra, and the families of this project are not given as representations of one.

For operators, `A` is an associative algebra such as `Module.End K D`. Mathlib does not make its
commutator Lie ring a global instance, so such a file starts with
`attribute [local instance] LieRing.ofAssociativeRing`.

## Main definitions

* `CftAnyons.IsVirasoro`: the Virasoro relations with central element `z`.
* `CftAnyons.IsMobiusWard`: the brackets of `L (-1)`, `L 0`, `L 1` with every mode.

## Main results

* `CftAnyons.IsVirasoro.isMobiusWard`: the Virasoro relations contain the Möbius Ward identities.
-/

@[expose] public section

namespace CftAnyons

variable (K : Type*) {A : Type*} [Field K] [LieRing A] [LieAlgebra K A]

/-- The family `L` satisfies the Virasoro relations with central element `z`:
`⁅L m, L n⁆ = (m - n) • L (m + n) + δ_{m + n, 0} (m ^ 3 - m) / 12 • z`. The field `K` is meant to
have characteristic zero, otherwise the cocycle is not the usual one. `db: virasoro-relations` -/
def IsVirasoro (L : ℤ → A) (z : A) : Prop :=
  ∀ m n : ℤ, ⁅L m, L n⁆ = ((m : K) - n) • L (m + n) +
    ((((m : K) ^ 3 - m) / 12) * if m + n = 0 then 1 else 0) • z

/-- The family `L` satisfies the Möbius Ward identities: `⁅L i, L n⁆ = (i - n) • L (i + n)` for
`i ∈ {-1, 0, 1}` and every `n`. `db: mobius-ward` -/
def IsMobiusWard (L : ℤ → A) : Prop :=
  ∀ i ∈ ({-1, 0, 1} : Set ℤ), ∀ n : ℤ, ⁅L i, L n⁆ = ((i : K) - n) • L (i + n)

variable {K}

/-- The Virasoro relations contain the Möbius Ward identities, because the cocycle vanishes at
`-1`, `0` and `1`. `db: mobius-ward` -/
theorem IsVirasoro.isMobiusWard {L : ℤ → A} {z : A} (h : IsVirasoro K L z) :
    IsMobiusWard K L := by
  rintro i hi n
  have h0 : (i : K) ^ 3 - i = 0 := by
    rcases hi with rfl | rfl | rfl <;> push_cast <;> ring
  rw [h i n, h0, zero_div, zero_mul, zero_smul, add_zero]

end CftAnyons
