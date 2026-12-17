/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Linear dagger categories and the star algebra of endomorphisms

In a preadditive dagger category the adjoint is required to be additive, and in an `R`-linear
one it is semilinear with respect to `star` on `R`. Over `ℂ` it is conjugate linear. Then `End X` is a
star algebra with `star a = a†`.

Additivity is a class of its own because `StarRing (End X)` must not depend on a ring of scalars that
instance search could not determine.

## Main definitions

* `CategoryTheory.DaggerPreadditive`: the adjoint is additive.
* `CategoryTheory.DaggerLinear`: `(r • f)† = star r • f†`.
* Instances `StarRing (End X)` and `StarModule R (End X)`.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open scoped DaggerCategory

/-- The adjoint of a preadditive dagger category is additive. `db: additive-dagger` -/
class DaggerPreadditive (C : Type u) [Category.{v} C] [Preadditive C] [DaggerCategory C] :
    Prop where
  dagger_add {X Y : C} (f g : X ⟶ Y) : (f + g)† = f† + g†

/-- The adjoint of an `R`-linear dagger category is semilinear for the star operation of `R`. For
`R = ℂ` it is conjugate linear. `db: linear-dagger` -/
class DaggerLinear (R : Type w) [Semiring R] [StarRing R] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear R C] [DaggerCategory C] [DaggerPreadditive C] : Prop where
  dagger_smul {X Y : C} (r : R) (f : X ⟶ Y) : (r • f)† = star r • f†

attribute [simp] DaggerPreadditive.dagger_add DaggerLinear.dagger_smul

namespace DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] [DaggerPreadditive C]
variable {X Y : C}

private def daggerAddEquiv : (X ⟶ Y) ≃+ (Y ⟶ X) where
  toFun := dagger
  invFun := dagger
  left_inv := dagger_dagger
  right_inv := dagger_dagger
  map_add' := DaggerPreadditive.dagger_add

@[simp]
theorem dagger_zero : (0 : X ⟶ Y)† = 0 := map_zero daggerAddEquiv

@[simp]
theorem dagger_neg (f : X ⟶ Y) : (-f)† = -f† := map_neg daggerAddEquiv f

@[simp]
theorem dagger_sub (f g : X ⟶ Y) : (f - g)† = f† - g† := map_sub daggerAddEquiv f g

@[simp]
theorem dagger_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i)† = ∑ i ∈ s, (f i)† := map_sum daggerAddEquiv f s

@[simp]
theorem dagger_eq_zero {f : X ⟶ Y} : f† = 0 ↔ f = 0 :=
  map_eq_zero_iff daggerAddEquiv daggerAddEquiv.injective

end DaggerCategory

namespace End

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

/-- The star operation of `End X` is the adjoint of morphisms. -/
instance {X : C} : Star (End X) where
  star a := .of a.asHom†

@[simp]
theorem star_asHom {X : C} (a : End X) : (star a).asHom = a.asHom† := rfl

instance {X : C} : StarMul (End X) where
  star_involutive a := by ext; simp
  star_mul a b := by ext; simp

instance [Preadditive C] [DaggerPreadditive C] {X : C} : StarRing (End X) where
  star_add a b := by ext; simp

instance [Preadditive C] [DaggerPreadditive C] {R : Type w} [CommSemiring R] [StarRing R]
    [Linear R C] [DaggerLinear R C] {X : C} : StarModule R (End X) where
  star_smul r a := by ext; simp

end End

end CategoryTheory
