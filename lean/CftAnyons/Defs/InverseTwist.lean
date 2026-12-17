/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Dual
public import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The inverse twist of an object of the centre

For `z = (a, e)` in the centre and a pairing of `a` with `a'`, the inverse twist is the composite
`(R_a† e_{a'} ⊗ 1) (1 ⊗ R_a) : a → a` with `R_a = (ε_ a a')†`.

This is a definition. That it is the inverse of the ribbon twist of the centre is not proved or used
here.

## Main definitions

* `CategoryTheory.Center.inverseTwist`: the inverse twist.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

/-- The inverse twist `(R_a† e_{a'} ⊗ 1) (1 ⊗ R_a)` of `z = (a, e)` in the centre, for a pairing of
`a` with `a'`. `db: inverse-twist` -/
def inverseTwist (z : Center C) (a' : C) [ExactPairing z.1 a'] : z.1 ⟶ z.1 :=
  𝟙 z.1 ⊗≫ z.1 ◁ (ε_ z.1 a')† ⊗≫ ((z.2.β a').hom ≫ ε_ z.1 a') ▷ z.1 ⊗≫ 𝟙 z.1

/-- The inverse twist expanded with explicit associators and unitors. `db: inverse-twist` -/
theorem inverseTwist_def (z : Center C) (a' : C) [ExactPairing z.1 a'] :
    inverseTwist z a' = (ρ_ z.1).inv ≫ z.1 ◁ (ε_ z.1 a')† ≫ (α_ _ _ _).inv ≫
      (z.2.β a').hom ▷ z.1 ≫ ε_ z.1 a' ▷ z.1 ≫ (λ_ z.1).hom := by
  rw [inverseTwist]
  monoidal

end CategoryTheory.Center
