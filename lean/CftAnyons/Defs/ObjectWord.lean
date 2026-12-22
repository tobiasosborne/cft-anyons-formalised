/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorPower
public import CftAnyons.Defs.UnitSite
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Words of letters with objects

A letter is a map `v i : A i ⟶ X` from its own object. A word of letters gives a map from the tensor
product of the objects of its letters into the corresponding tensor power of `X`.

## Main definitions

* `CategoryTheory.IsObjectCopies`: orthonormal copies of a family of objects.
* `CategoryTheory.wordObj`: the object of a word.
* `CategoryTheory.objectWord`: the map of a word.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

/-- A family of maps `v i : A i ⟶ X` consists of orthonormal copies of the objects `A i` when each
map is an isometry and distinct maps are orthogonal. `db: object-copies` -/
def IsObjectCopies {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] {ι : Type*}
    {A : ι → C} {X : C} (v : ∀ i, A i ⟶ X) : Prop :=
  (∀ i, v i ≫ (v i)† = 𝟙 (A i)) ∧ ∀ i j, i ≠ j → v i ≫ (v j)† = 0

/-- The object of a word: the tensor product of the objects of its letters, nested to the right.
`db: word-object` -/
def wordObj {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type*} (A : ι → C) :
    (M : ℕ) → (Fin M → ι) → C
  | 0, _ => 𝟙_ C
  | M + 1, w => A (w 0) ⊗ wordObj A M (Fin.tail w)

/-- The word of the letters `v i : A i ⟶ X`: the tensor product of its letters, from the object of
the word to the tensor power of `X`. `db: object-word` -/
def objectWord {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type*} {A : ι → C} {X : C}
    (v : ∀ i, A i ⟶ X) : (M : ℕ) → (w : Fin M → ι) → (wordObj A M w ⟶ tensorPow X M)
  | 0, _ => 𝟙 _
  | M + 1, w => v (w 0) ⊗ₘ objectWord v M (Fin.tail w)

section Copies

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] {ι : Type*}

/-- Each member of a family of orthonormal copies is a monomorphism. `db: object-copies` -/
theorem IsObjectCopies.mono {A : ι → C} {X : C} {v : ∀ i, A i ⟶ X} (hv : IsObjectCopies v)
    (i : ι) : Mono (v i) :=
  mono_of_mono_fac (hv.1 i)

/-- Orthonormal copies of the unit are the case in which every object is the unit.
`db: object-copies` -/
theorem isObjectCopies_iff_isUnitCopies [MonoidalCategory C] {X : C} {v : ι → (𝟙_ C ⟶ X)} :
    IsObjectCopies v ↔ IsUnitCopies v := Iff.rfl

end Copies

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type*} {A : ι → C} {X : C}

/-- The object of the empty word is the unit. `db: word-object` -/
theorem wordObj_zero (A : ι → C) (w : Fin 0 → ι) : wordObj A 0 w = 𝟙_ C := rfl

/-- The object of a nonempty word splits off the object of its first letter. `db: word-object` -/
theorem wordObj_succ (A : ι → C) (M : ℕ) (w : Fin (M + 1) → ι) :
    wordObj A (M + 1) w = (A (w 0) ⊗ wordObj A M (Fin.tail w)) := rfl

/-- The empty word gives the identity of the unit. `db: object-word` -/
@[simp]
theorem objectWord_zero (v : ∀ i, A i ⟶ X) (w : Fin 0 → ι) : objectWord v 0 w = 𝟙 (𝟙_ C) := rfl

/-- A nonempty word is the tensor of its first letter and its tail. `db: object-word` -/
theorem objectWord_succ (v : ∀ i, A i ⟶ X) (M : ℕ) (w : Fin (M + 1) → ι) :
    objectWord v (M + 1) w = v (w 0) ⊗ₘ objectWord v M (Fin.tail w) := rfl

end Words

end CategoryTheory
