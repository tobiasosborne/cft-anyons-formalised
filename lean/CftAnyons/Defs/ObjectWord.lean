/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorPower
public import CftAnyons.Defs.UnitSite

/-!
# Words of letters that carry objects

A letter in a cell of a ring is a morphism `v i : A i ⟶ X` from an object that depends on the cell.
The word of the letters is their right-nested tensor product, from the object of the word to the
tensor power of `X`.

## Main definitions

* `CategoryTheory.IsObjectCopies`: orthonormal copies of a family of objects.
* `CategoryTheory.wordObj`: the object of a word.
* `CategoryTheory.objectWord`: the word of a family of letters.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

/-- Orthonormal copies of the objects `A i` in `X`: each `v i` is an isometry, and distinct ones are
orthogonal. `db: object-copies` -/
def IsObjectCopies {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] {ι : Type*}
    {A : ι → C} {X : C} (v : ∀ i, A i ⟶ X) : Prop :=
  (∀ i, v i ≫ (v i)† = 𝟙 (A i)) ∧ ∀ i j, i ≠ j → v i ≫ (v j)† = 0

/-- Orthonormal copies of the unit are the case of a constant family. `db: object-copies` -/
theorem isObjectCopies_iff_isUnitCopies {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [DaggerCategory C] {ι : Type*} {X : C} {v : ι → (𝟙_ C ⟶ X)} :
    IsObjectCopies v ↔ IsUnitCopies v := Iff.rfl

/-- The object of a word, the right-nested tensor product of the objects of its cells.
`db: word-object` -/
def wordObj {C : Type u} [Category.{v} C] [MonoidalCategory C] : (M : ℕ) → (Fin M → C) → C
  | 0, _ => 𝟙_ C
  | M + 1, A => A 0 ⊗ wordObj M (Fin.tail A)

/-- The word of the letters `v`, their right-nested tensor product. `db: object-word` -/
def objectWord {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} :
    (M : ℕ) → {A : Fin M → C} → (∀ i, A i ⟶ X) → (wordObj M A ⟶ tensorPow X M)
  | 0, _, _ => 𝟙 _
  | M + 1, _, v => v 0 ⊗ₘ objectWord M (Fin.tail v)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The object of the empty word is the unit. `db: word-object` -/
theorem wordObj_zero (A : Fin 0 → C) : wordObj 0 A = 𝟙_ C := rfl

/-- The object of a nonempty word splits off the first cell. `db: word-object` -/
theorem wordObj_succ (M : ℕ) (A : Fin (M + 1) → C) :
    wordObj (M + 1) A = (A 0 ⊗ wordObj M (Fin.tail A)) := rfl

/-- The empty word is the identity of the unit. `db: object-word` -/
theorem objectWord_zero {X : C} {A : Fin 0 → C} (v : ∀ i, A i ⟶ X) :
    objectWord 0 v = 𝟙 (𝟙_ C) := rfl

/-- A nonempty word is the tensor product of its first letter and its tail. `db: object-word` -/
theorem objectWord_succ {X : C} (M : ℕ) {A : Fin (M + 1) → C} (v : ∀ i, A i ⟶ X) :
    objectWord (M + 1) v = (v 0 ⊗ₘ objectWord M (Fin.tail v)) := rfl

end CategoryTheory
