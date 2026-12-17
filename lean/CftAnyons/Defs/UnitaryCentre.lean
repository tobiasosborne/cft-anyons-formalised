/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Linear
public import CftAnyons.Defs.Dagger.Monoidal
public import CftAnyons.ForMathlib.CategoryTheory.CenterLinear
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Unitary half-braidings and the unitary centre

Mathlib's `CategoryTheory.HalfBraiding` and `CategoryTheory.Center` have the conventions of the
project: `β U : X ⊗ U ≅ U ⊗ X`, multiplicative and natural in `U`. The unitary centre is the full
subcategory of `Center C` on the objects with a unitary half-braiding. Mathlib gives its monoidal
and braided structure, and the forgetful functor `Center.forget C`. If `C` is `R`-linear, then so is
the centre by `CftAnyons.ForMathlib.CategoryTheory.CenterLinear`, hence the unitary centre as a full
subcategory. Sums, multiples and adjoints of morphisms are those of `C` by definition.

## Main definitions

* `CategoryTheory.HalfBraiding.IsUnitary`: every component is unitary.
* `CategoryTheory.Center.isUnitary`: the property of objects of `Center C` that defines the unitary
  centre `(Center.isUnitary C).FullSubcategory`.
* `CategoryTheory.Center.daggerHom`: the adjoint of a morphism between such objects.
* Instances `DaggerCategory`, `DaggerMonoidal`, `DaggerPreadditive` and `DaggerLinear` for the
  unitary centre.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

/-- A half-braiding is unitary if all its components are. `db: unitary-half-braiding` -/
def HalfBraiding.IsUnitary {X : C} (e : HalfBraiding X) : Prop :=
  ∀ U, (e.β U).IsUnitary

namespace Center

variable (C) in
/-- The objects of the centre with a unitary half-braiding. The full subcategory on this property
is the unitary centre. `db: unitary-centre` -/
def isUnitary : ObjectProperty (Center C) := fun z ↦ z.2.IsUnitary

instance [DaggerMonoidal C] : (isUnitary C).IsMonoidal where
  prop_unit U := by
    change ((λ_ U) ≪≫ (ρ_ U).symm).IsUnitary
    exact (DaggerMonoidal.leftUnitor_isUnitary U).trans
      (DaggerMonoidal.rightUnitor_isUnitary U).symm
  prop_tensor z w hz hw U := by
    have hz' := (hz U).dagger_hom
    have hw' := (hw U).dagger_hom
    simp [Iso.IsUnitary, hz', hw']

/-- The adjoint of a morphism between objects with unitary half-braidings is a morphism of the
centre. `db: unitary-centre-adjoint` -/
@[simps]
def daggerHom [DaggerMonoidal C] {z w : Center C} (hz : z.2.IsUnitary) (hw : w.2.IsUnitary)
    (f : z ⟶ w) : w ⟶ z where
  f := f.f†
  comm U := by
    have h := congrArg DaggerCategory.dagger (f.comm U)
    simp only [DaggerCategory.dagger_comp, DaggerMonoidal.dagger_whiskerLeft,
      DaggerMonoidal.dagger_whiskerRight, (hz U).dagger_hom, (hw U).dagger_hom] at h
    rw [← cancel_epi (w.2.β U).inv, ← cancel_mono (z.2.β U).inv]
    simpa using h

/-- The adjoint on the unitary centre is the adjoint of `C`. -/
instance [DaggerMonoidal C] : DaggerCategory (isUnitary C).FullSubcategory where
  dagger {z w} f := ObjectProperty.homMk (daggerHom z.property w.property f.hom)
  dagger_comp f g := by ext; exact DaggerCategory.dagger_comp f.hom.f g.hom.f
  dagger_dagger f := by ext; exact DaggerCategory.dagger_dagger f.hom.f

/-- The forgetful functor from the unitary centre to `C` preserves the adjoint. -/
@[simp]
theorem dagger_hom_f [DaggerMonoidal C] {z w : (isUnitary C).FullSubcategory} (f : z ⟶ w) :
    (f†).hom.f = (f.hom.f)† := rfl

/-- An isomorphism of the unitary centre is unitary if the underlying isomorphism of `C` is. -/
theorem isUnitary_of_hom_eq [DaggerMonoidal C] {z w : (isUnitary C).FullSubcategory} (i : z ≅ w)
    {j : z.obj.1 ≅ w.obj.1} (hj : j.IsUnitary) (h : i.hom.hom.f = j.hom) : i.IsUnitary := by
  have hi : ((isUnitary C).ι ⋙ Center.forget C).mapIso i = j := Iso.ext h
  ext
  exact (congrArg DaggerCategory.dagger h).trans
    (hj.dagger_hom.trans (congrArg Iso.inv hi).symm)

instance [DaggerMonoidal C] : DaggerMonoidal (isUnitary C).FullSubcategory where
  dagger_whiskerLeft z _ _ f := by
    ext; exact DaggerMonoidal.dagger_whiskerLeft z.obj.1 f.hom.f
  dagger_whiskerRight f z := by
    ext; exact DaggerMonoidal.dagger_whiskerRight f.hom.f z.obj.1
  associator_isUnitary _ _ _ :=
    isUnitary_of_hom_eq _ (DaggerMonoidal.associator_isUnitary _ _ _) rfl
  leftUnitor_isUnitary _ :=
    isUnitary_of_hom_eq _ (DaggerMonoidal.leftUnitor_isUnitary _) rfl
  rightUnitor_isUnitary _ :=
    isUnitary_of_hom_eq _ (DaggerMonoidal.rightUnitor_isUnitary _) rfl

section Linear

variable [DaggerMonoidal C] [Preadditive C] [MonoidalPreadditive C] [DaggerPreadditive C]

instance : DaggerPreadditive (isUnitary C).FullSubcategory where
  dagger_add f g := by ext; exact DaggerPreadditive.dagger_add f.hom.f g.hom.f

instance {R : Type w} [Semiring R] [StarRing R] [Linear R C] [MonoidalLinear R C]
    [DaggerLinear R C] : DaggerLinear R (isUnitary C).FullSubcategory where
  dagger_smul r f := by ext; exact DaggerLinear.dagger_smul r f.hom.f

end Linear

end Center

end CategoryTheory
