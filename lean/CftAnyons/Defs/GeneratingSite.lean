/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorPower

/-!
# Generating sites

Every object is a subobject, by an isometry, of a tensor power of a generating site. This is a
stronger demand than two copies of the unit in a tensor power, which a unit site has.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open scoped DaggerCategory

/-- An object `Y` is a generating site if every object has an isometry into a tensor power of `Y`.
`db: generating-site` -/
def IsGeneratingSite {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C] (Y : C) :
    Prop :=
  ∀ Z : C, ∃ (m : ℕ) (v : Z ⟶ tensorPow Y m), v ≫ v† = 𝟙 Z

end CategoryTheory
