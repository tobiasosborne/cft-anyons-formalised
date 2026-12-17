/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Monoidal
public import CftAnyons.Defs.Dagger.Positive
public import CftAnyons.Defs.SemisimpleCategory
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Fusion categories and unitary fusion categories over `ℂ`

Both notions are properties. The data are the five Mathlib-style instances `Category C`,
`Preadditive C`, `Linear ℂ C`, `MonoidalCategory C` and, in the unitary case, `DaggerCategory C`, each
assumed once. So no instance of this file can compete with another structure on `C`.

A theorem on unitary fusion categories starts with
```
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
```

Rigidity is the existence of duals. Mathlib's `RigidCategory` is a choice of duals and is not part of
the definition. Choices enter a theorem as `ExactPairing`s, see `CftAnyons.Defs.Dagger.Dual`.

## Main definitions

* `CategoryTheory.IsFusionCategory`: semisimple, finite, rigid, with bilinear tensor product and
  simple unit.
* `CategoryTheory.IsUnitaryFusionCategory`: a fusion category with a conjugate linear, monoidal and
  positive adjoint.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

/-- A fusion category over `ℂ`: a semisimple linear monoidal category with bilinear tensor product,
finite-dimensional hom spaces, finitely many isomorphism classes of simple objects, a simple unit, and
left and right duals. `db: fusion-category` -/
class IsFusionCategory (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] : Prop extends MonoidalPreadditive C, MonoidalLinear ℂ C,
    IsSemisimpleCategory C, IsFiniteLinearCategory ℂ C where
  simple_tensorUnit : Simple (𝟙_ C)
  nonempty_hasRightDual (X : C) : Nonempty (HasRightDual X)
  nonempty_hasLeftDual (X : C) : Nonempty (HasLeftDual X)

attribute [instance 100] IsFusionCategory.simple_tensorUnit

/-- A unitary fusion category: a fusion category over `ℂ` whose adjoint is conjugate linear,
compatible with the tensor product, and positive. `db: unitary-fusion-category` -/
class IsUnitaryFusionCategory (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] : Prop extends IsFusionCategory C,
    DaggerPreadditive C, DaggerLinear ℂ C, DaggerMonoidal C, DaggerPositive C

end CategoryTheory
