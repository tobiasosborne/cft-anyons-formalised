/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Monoidal
public import CftAnyons.Defs.Dagger.Positive
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The second condition on a positive dagger is independent

We construct a `ℂ`-linear dagger monoidal category in which `f ≫ f† = 0` only for `f = 0`, but whose
dagger is not positive. Its objects are complex lines with an inner product of sign `1` or `-1`. All
hom spaces are `ℂ`, composition and tensor product are multiplication, signs multiply, and the
adjoint of `f : X ⟶ Y` is `sign X * sign Y * conj f`.

No definition file imports this file.

## Main results

* `CategoryTheory.exists_dagger_not_daggerPositive`: the statement above.
-/

public noncomputable section

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

/-- A complex line with an inner product of the given sign. -/
private structure SignedLine where
  /-- The sign of the inner product. -/
  sign : ℤˣ

namespace SignedLine

private instance : Category SignedLine where
  Hom _ _ := ℂ
  id _ := (1 : ℂ)
  comp := fun (f g : ℂ) ↦ (f * g : ℂ)
  id_comp := fun (f : ℂ) ↦ one_mul f
  comp_id := fun (f : ℂ) ↦ mul_one f
  assoc := fun (f g h : ℂ) ↦ mul_assoc f g h

private instance : Preadditive SignedLine where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℂ)
  add_comp := fun _ _ _ (f g h : ℂ) ↦ add_mul f g h
  comp_add := fun _ _ _ (f g h : ℂ) ↦ mul_add f g h

private instance : Linear ℂ SignedLine where
  homModule _ _ := inferInstanceAs (Module ℂ ℂ)
  smul_comp := fun _ _ _ c (f g : ℂ) ↦ mul_assoc c f g
  comp_smul := fun _ _ _ (f : ℂ) c (g : ℂ) ↦ mul_left_comm f c g

private instance : MonoidalCategory SignedLine where
  tensorObj X Y := ⟨X.sign * Y.sign⟩
  whiskerLeft := fun _ _ _ (f : ℂ) ↦ f
  whiskerRight := fun (f : ℂ) _ ↦ f
  tensorHom := fun (f g : ℂ) ↦ (f * g : ℂ)
  tensorUnit := ⟨1⟩
  associator _ _ _ := ⟨(1 : ℂ), (1 : ℂ), one_mul (1 : ℂ), one_mul (1 : ℂ)⟩
  leftUnitor _ := ⟨(1 : ℂ), (1 : ℂ), one_mul (1 : ℂ), one_mul (1 : ℂ)⟩
  rightUnitor _ := ⟨(1 : ℂ), (1 : ℂ), one_mul (1 : ℂ), one_mul (1 : ℂ)⟩
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := one_mul (1 : ℂ)
  tensorHom_comp_tensorHom := fun (f₁ f₂ g₁ g₂ : ℂ) ↦ mul_mul_mul_comm f₁ f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality := fun (f₁ f₂ f₃ : ℂ) ↦
    show f₁ * f₂ * f₃ * 1 = 1 * (f₁ * (f₂ * f₃)) by ring
  leftUnitor_naturality := fun (f : ℂ) ↦ mul_comm f 1
  rightUnitor_naturality := fun (f : ℂ) ↦ mul_comm f 1
  pentagon _ _ _ _ := show (1 * (1 * 1) : ℂ) = 1 * 1 by ring
  triangle _ _ := one_mul (1 : ℂ)

private theorem sign_mul_self (X : SignedLine) : ((X.sign : ℤ) : ℂ) * (X.sign : ℤ) = 1 := by
  obtain h | h := Int.units_eq_one_or X.sign <;> simp [h]

private instance : DaggerCategory SignedLine where
  dagger := fun {X Y} (f : ℂ) ↦ ((X.sign : ℤ) * (Y.sign : ℤ) * star f : ℂ)
  dagger_comp := fun {X Y Z} (f g : ℂ) ↦
    show ((X.sign : ℤ) * (Z.sign : ℤ) * star (f * g) : ℂ) =
      (Y.sign : ℤ) * (Z.sign : ℤ) * star g * ((X.sign : ℤ) * (Y.sign : ℤ) * star f) by
    rw [star_mul]
    linear_combination (-((X.sign : ℤ) * (Z.sign : ℤ) * star g * star f) : ℂ) * Y.sign_mul_self
  dagger_dagger := fun {X Y} (f : ℂ) ↦
    show ((Y.sign : ℤ) * (X.sign : ℤ) * star ((X.sign : ℤ) * (Y.sign : ℤ) * star f) : ℂ) = f by
    simp only [star_mul', star_star, star_intCast]
    linear_combination (f * (Y.sign : ℤ) * (Y.sign : ℤ) : ℂ) * X.sign_mul_self + f * Y.sign_mul_self

private instance : DaggerPreadditive SignedLine where
  dagger_add := fun {X Y} (f g : ℂ) ↦
    show ((X.sign : ℤ) * (Y.sign : ℤ) * star (f + g) : ℂ) =
      (X.sign : ℤ) * (Y.sign : ℤ) * star f + (X.sign : ℤ) * (Y.sign : ℤ) * star g by
    rw [star_add, mul_add]

private instance : DaggerLinear ℂ SignedLine where
  dagger_smul := fun {X Y} c (f : ℂ) ↦
    show ((X.sign : ℤ) * (Y.sign : ℤ) * star (c * f) : ℂ) =
      star c * ((X.sign : ℤ) * (Y.sign : ℤ) * star f) by
    rw [star_mul]; ring

private instance : MonoidalPreadditive SignedLine where

private instance : MonoidalLinear ℂ SignedLine where

private instance : DaggerMonoidal SignedLine where
  dagger_whiskerLeft := fun X {Y Z} (f : ℂ) ↦
    show (((X.sign * Y.sign : ℤˣ) : ℤ) * ((X.sign * Z.sign : ℤˣ) : ℤ) * star f : ℂ) =
      (Y.sign : ℤ) * (Z.sign : ℤ) * star f by
    push_cast
    linear_combination ((Y.sign : ℤ) * (Z.sign : ℤ) * star f : ℂ) * X.sign_mul_self
  dagger_whiskerRight := fun {X Y} (f : ℂ) Z ↦
    show (((X.sign * Z.sign : ℤˣ) : ℤ) * ((Y.sign * Z.sign : ℤˣ) : ℤ) * star f : ℂ) =
      (X.sign : ℤ) * (Y.sign : ℤ) * star f by
    push_cast
    linear_combination ((X.sign : ℤ) * (Y.sign : ℤ) * star f : ℂ) * Z.sign_mul_self
  associator_isUnitary X Y Z := by
    have h := sign_mul_self ⟨X.sign * Y.sign * Z.sign⟩
    change (((X.sign * Y.sign * Z.sign : ℤˣ) : ℤ) * ((X.sign * (Y.sign * Z.sign) : ℤˣ) : ℤ) *
      star 1 : ℂ) = 1
    rw [← mul_assoc X.sign, h, star_one, one_mul]
  leftUnitor_isUnitary X := by
    change (((1 * X.sign : ℤˣ) : ℤ) * (X.sign : ℤ) * star 1 : ℂ) = 1
    rw [one_mul X.sign, sign_mul_self, star_one, one_mul]
  rightUnitor_isUnitary X := by
    change (((X.sign * 1 : ℤˣ) : ℤ) * (X.sign : ℤ) * star 1 : ℂ) = 1
    rw [mul_one X.sign, sign_mul_self, star_one, one_mul]

private theorem eq_zero_of_comp_dagger_eq_zero {X Y : SignedLine} (f : X ⟶ Y) (h : f ≫ f† = 0) :
    f = 0 := by
  have h' : (id f : ℂ) * ((X.sign : ℤ) * (Y.sign : ℤ) * star (id f : ℂ)) = 0 := h
  have hX := left_ne_zero_of_mul_eq_one X.sign_mul_self
  have hY := left_ne_zero_of_mul_eq_one Y.sign_mul_self
  simpa [hX, hY] using h'

private theorem not_daggerPositive : ¬ DaggerPositive SignedLine := fun h ↦ by
  obtain ⟨g, hg⟩ := h.exists_end_comp_dagger_eq (X := ⟨1⟩) (Y := ⟨-1⟩) (1 : ℂ)
  have h' : (id g : ℂ) * (((1 : ℤˣ) : ℤ) * ((1 : ℤˣ) : ℤ) * star (id g : ℂ)) =
    1 * (((1 : ℤˣ) : ℤ) * ((-1 : ℤˣ) : ℤ) * star 1) := hg
  have h₂ : ((Complex.normSq (id g) : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by
    rw [← Complex.mul_conj]
    simpa using h'
  have h₃ := Complex.normSq_nonneg (id g)
  rw [Complex.ofReal_injective h₂] at h₃
  norm_num at h₃

end SignedLine

/-- There is a `ℂ`-linear dagger monoidal category in which `f ≫ f† = 0` implies
`f = 0` but whose dagger is not positive. So the second condition in `DaggerPositive` does not
follow from the first and the compatibility conditions. -/
theorem exists_dagger_not_daggerPositive :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : DaggerCategory C) (_ : MonoidalPreadditive C) (_ : DaggerPreadditive C),
      MonoidalLinear ℂ C ∧ DaggerLinear ℂ C ∧ DaggerMonoidal C ∧
      (∀ (X Y : C) (f : X ⟶ Y), f ≫ f† = 0 → f = 0) ∧ ¬ DaggerPositive C :=
  ⟨SignedLine, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ ↦ SignedLine.eq_zero_of_comp_dagger_eq_zero, SignedLine.not_daggerPositive⟩

end CategoryTheory
