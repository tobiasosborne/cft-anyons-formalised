/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Linear

/-!
# Positive daggers

Positivity is the algebraic form of the C⋆-condition. It asks two things of every `f : X ⟶ Y`, where
the composite of `f` with its adjoint is written `f ≫ f†` in diagrammatic order:

* `f ≫ f† = 0` only if `f = 0`;
* `f ≫ f†` is a square `g ≫ g†` with `g : X ⟶ X`, so it is a positive element of `End X`.

The second condition does not follow from the first. On finite-dimensional Hilbert spaces, change the
sign of the inner product of some spaces, multiplicatively for tensor products. The new adjoint still
satisfies the first condition and all compatibilities with the linear and the monoidal structure, but
`f ≫ f†` is a negative multiple of the identity for a nonzero map `f` from a positive line into a
negative space. The trace form on `X ⟶ Y` is then not positive.

For finite-dimensional hom spaces the two conditions say that the category is a C⋆-category. This
equivalence is not formalised here and nothing uses it.

## Main definitions

* `CategoryTheory.DaggerPositive`: the two conditions.

## Main results

* `CategoryTheory.End.star_mul_self_eq_zero_iff`: the star operation of `End X` is proper.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open scoped DaggerCategory

/-- A positive dagger: `f ≫ f†` vanishes only for `f = 0`, and it is always a positive element of the
endomorphisms of the source, that is, of the form `g ≫ g†` for an endomorphism `g`.
`db: positive-dagger` -/
class DaggerPositive (C : Type u) [Category.{v} C] [Preadditive C] [DaggerCategory C] : Prop where
  eq_zero_of_comp_dagger_eq_zero {X Y : C} (f : X ⟶ Y) (h : f ≫ f† = 0) : f = 0
  exists_end_comp_dagger_eq {X Y : C} (f : X ⟶ Y) : ∃ g : X ⟶ X, g ≫ g† = f ≫ f†

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] [DaggerPositive C]

namespace DaggerCategory

variable {X Y : C}

@[simp]
theorem comp_dagger_eq_zero_iff {f : X ⟶ Y} : f ≫ f† = 0 ↔ f = 0 :=
  ⟨DaggerPositive.eq_zero_of_comp_dagger_eq_zero f, fun h ↦ by simp [h]⟩

@[simp]
theorem dagger_comp_eq_zero_iff [DaggerPreadditive C] {f : X ⟶ Y} : f† ≫ f = 0 ↔ f = 0 := by
  simpa using comp_dagger_eq_zero_iff (f := f†)

end DaggerCategory

theorem End.star_mul_self_eq_zero_iff {X : C} {a : End X} : star a * a = 0 ↔ a = 0 := by
  simp [End.ext_iff]

end CategoryTheory
