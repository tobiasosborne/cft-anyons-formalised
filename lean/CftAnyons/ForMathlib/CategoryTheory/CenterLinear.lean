/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The centre of a linear monoidal category is linear

Let `C` be a monoidal category. If `C` is preadditive and its tensor product is additive in each
variable, then `Center C` has the same properties. If `C` is `R`-linear and its tensor product is
`R`-linear in each variable, then so is `Center C`. All operations on morphisms are those of `C`
on the underlying morphisms, by definition, and the forgetful functor `Center.forget C` is additive
and linear.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Center

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

section Preadditive

variable [MonoidalPreadditive C] {X Y : Center C}

instance : Zero (X ⟶ Y) where
  zero := { f := 0, comm U := by simp }

instance : Add (X ⟶ Y) where
  add f g := { f := f.f + g.f, comm U := by simp [MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add] }

instance : Neg (X ⟶ Y) where
  neg f :=
    { f := -f.f
      comm U := by
        have h₁ : (-f.f) ▷ U = -(f.f ▷ U) := (tensorRight U).map_neg
        have h₂ : U ◁ (-f.f) = -(U ◁ f.f) := (tensorLeft U).map_neg
        simp [h₁, h₂] }

instance : Sub (X ⟶ Y) where
  sub f g :=
    { f := f.f - g.f
      comm U := by
        have h₁ : (f.f - g.f) ▷ U = f.f ▷ U - g.f ▷ U := (tensorRight U).map_sub
        have h₂ : U ◁ (f.f - g.f) = U ◁ f.f - U ◁ g.f := (tensorLeft U).map_sub
        simp [h₁, h₂, Preadditive.sub_comp, Preadditive.comp_sub] }

instance : SMul ℕ (X ⟶ Y) where
  smul n f :=
    { f := n • f.f
      comm U := by
        have h₁ : (n • f.f) ▷ U = n • f.f ▷ U := (tensorRight U).map_nsmul
        have h₂ : U ◁ (n • f.f) = n • U ◁ f.f := (tensorLeft U).map_nsmul
        simp [h₁, h₂] }

instance : SMul ℤ (X ⟶ Y) where
  smul n f :=
    { f := n • f.f
      comm U := by
        have h₁ : (n • f.f) ▷ U = n • f.f ▷ U := (tensorRight U).map_zsmul
        have h₂ : U ◁ (n • f.f) = n • U ◁ f.f := (tensorLeft U).map_zsmul
        simp [h₁, h₂] }

@[simp]
theorem zero_f : (0 : X ⟶ Y).f = 0 := rfl

@[simp]
theorem add_f (f g : X ⟶ Y) : (f + g).f = f.f + g.f := rfl

@[simp]
theorem neg_f (f : X ⟶ Y) : (-f).f = -f.f := rfl

@[simp]
theorem sub_f (f g : X ⟶ Y) : (f - g).f = f.f - g.f := rfl

@[simp]
theorem nsmul_f (n : ℕ) (f : X ⟶ Y) : (n • f).f = n • f.f := rfl

@[simp]
theorem zsmul_f (n : ℤ) (f : X ⟶ Y) : (n • f).f = n • f.f := rfl

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup (M₁ := X ⟶ Y) (fun f ↦ f.f) (fun _ _ ↦ ext _ _)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance : Preadditive (Center C) where
  add_comp _ _ _ _ _ _ := ext _ _ (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := ext _ _ (Preadditive.comp_add _ _ _ _ _ _)

instance : MonoidalPreadditive (Center C) where
  whiskerLeft_zero := ext _ _ MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := ext _ _ MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add _ _ := ext _ _ (MonoidalPreadditive.whiskerLeft_add _ _)
  add_whiskerRight _ _ := ext _ _ (MonoidalPreadditive.add_whiskerRight _ _)

instance : (forget C).Additive where

end Preadditive

section Linear

variable {R : Type w} [Semiring R] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]
  {X Y : Center C}

instance : SMul R (X ⟶ Y) where
  smul r f := { f := r • f.f, comm U := by simp }

@[simp]
theorem smul_f (r : R) (f : X ⟶ Y) : (r • f).f = r • f.f := rfl

instance : Module R (X ⟶ Y) :=
  Function.Injective.module R (M₂ := X ⟶ Y) ⟨⟨fun f ↦ f.f, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ ext _ _) fun _ _ ↦ rfl

instance : Linear R (Center C) where
  smul_comp _ _ _ _ _ _ := ext _ _ (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := ext _ _ (Linear.comp_smul _ _ _ _ _ _)

instance : MonoidalLinear R (Center C) where
  whiskerLeft_smul _ _ _ _ _ := ext _ _ (MonoidalLinear.whiskerLeft_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ := ext _ _ (MonoidalLinear.smul_whiskerRight _ _ _)

instance : (forget C).Linear R where

end Linear

end CategoryTheory.Center
