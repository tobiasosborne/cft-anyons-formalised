/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Simple
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Semisimple and finite linear categories

Two properties of a preadditive, respectively linear, category, both in terms of Mathlib's
`CategoryTheory.Simple`.

Semisimplicity includes the existence of kernels, which Mathlib's form of Schur's lemma needs, and of
finite biproducts. `Abelian C` is not assumed, because it would be a second source of `Preadditive C`.

## Main definitions

* `CategoryTheory.IsSemisimpleCategory`: every object is a finite biproduct of simple objects.
* `CategoryTheory.IsFiniteLinearCategory`: finite-dimensional hom spaces and finitely many isomorphism
  classes of simple objects.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits

/-- A semisimple category: kernels and finite biproducts exist, and every object is isomorphic to a
finite biproduct of simple objects. `db: semisimple-category` -/
class IsSemisimpleCategory (C : Type u) [Category.{v} C] [Preadditive C] : Prop where
  [hasKernels : HasKernels C]
  [hasFiniteBiproducts : HasFiniteBiproducts C]
  exists_iso_biproduct_simple (X : C) :
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S)

attribute [instance 100] IsSemisimpleCategory.hasKernels IsSemisimpleCategory.hasFiniteBiproducts

/-- A finite linear category: its hom spaces are finite dimensional, and finitely many simple objects
represent all simple objects up to isomorphism. `db: finite-linear-category` -/
class IsFiniteLinearCategory (K : Type w) [Field K] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear K C] : Prop where
  finiteDimensional_hom (X Y : C) : FiniteDimensional K (X ⟶ Y)
  exists_simple_representatives :
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧
      ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)

attribute [instance 100] IsFiniteLinearCategory.finiteDimensional_hom

end CategoryTheory
