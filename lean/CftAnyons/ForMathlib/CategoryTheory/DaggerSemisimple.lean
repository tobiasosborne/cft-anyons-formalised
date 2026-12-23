/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Positive
public import CftAnyons.Defs.SemisimpleCategory
public import Mathlib.Analysis.Complex.Order

/-!
# Semisimplicity from a positive adjoint

Let `E` be a `ℂ`-linear category with a conjugate linear adjoint, finite-dimensional hom spaces and
a positive faithful functional on every endomorphism algebra. Then the projection onto the kernel of
a morphism is an endomorphism, and positive endomorphisms have square roots. If in addition every
projection splits and finite orthogonal sums exist, `E` is semisimple.

## Main results

* `CategoryTheory.daggerPositive_of_functional`: the adjoint is positive.
* `CategoryTheory.simple_of_forall_smul_id`: an object with only scalar endomorphisms is simple.
* `CategoryTheory.exists_orthogonal_decomposition_of_dagger`: every object is an orthogonal direct
  sum of simple objects.
* `CategoryTheory.isSemisimpleCategory_of_dagger`: `E` is semisimple.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits
open scoped DaggerCategory ComplexOrder

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear ℂ E] [DaggerCategory E]
  [DaggerPreadditive E] [DaggerLinear ℂ E]

/-- The projection onto the kernel of a morphism. The functional `τ` is not assumed to be a
trace. -/
theorem exists_kernel_projection (hfin : ∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y))
    (τ : ∀ X : E, (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ {X Y : E} (f : X ⟶ Y), 0 ≤ τ X (f ≫ f†))
    (hτ₀ : ∀ {X Y : E} (f : X ⟶ Y), τ X (f ≫ f†) = 0 → f = 0) {X Y : E} (f : X ⟶ Y) :
    ∃ p : X ⟶ X, p ≫ p = p ∧ p† = p ∧ p ≫ f = 0 ∧
      ∀ {Z : E} (g : Z ⟶ X), g ≫ f = 0 → g ≫ p = g := by
  sorry

/-- With a positive faithful functional on the endomorphisms of every object, the adjoint is
positive: `f ≫ f†` has a square root in the endomorphisms of its source. -/
theorem daggerPositive_of_functional (hfin : ∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y))
    (τ : ∀ X : E, (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ {X Y : E} (f : X ⟶ Y), 0 ≤ τ X (f ≫ f†))
    (hτ₀ : ∀ {X Y : E} (f : X ⟶ Y), τ X (f ≫ f†) = 0 → f = 0) : DaggerPositive E := by
  sorry

/-- An object with a nonzero identity whose endomorphisms are the multiples of the identity is
simple, in a linear category with a positive adjoint. -/
theorem simple_of_forall_smul_id [DaggerPositive E] {X : E} (hX : 𝟙 X ≠ 0)
    (h : ∀ x : X ⟶ X, ∃ c : ℂ, x = c • 𝟙 X) : Simple X := by
  sorry

/-- In a linear category with a positive adjoint, finite-dimensional hom spaces and split
projections, every object is an orthogonal direct sum of simple objects. Orthogonal sums of given
objects are not needed for this. -/
theorem exists_orthogonal_decomposition_of_dagger
    (hfin : ∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y))
    (τ : ∀ X : E, (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ {X Y : E} (f : X ⟶ Y), 0 ≤ τ X (f ≫ f†))
    (hτ₀ : ∀ {X Y : E} (f : X ⟶ Y), τ X (f ≫ f†) = 0 → f = 0)
    (hsplit : ∀ {X : E} (p : X ⟶ X), p ≫ p = p → p† = p →
      ∃ (Y : E) (v : Y ⟶ X), v ≫ v† = 𝟙 Y ∧ v† ≫ v = p) (X : E) :
    ∃ (n : ℕ) (S : Fin n → E) (u : ∀ i, S i ⟶ X), (∀ i, Simple (S i)) ∧
      (∀ i, u i ≫ (u i)† = 𝟙 (S i)) ∧ (∀ i j, i ≠ j → u i ≫ (u j)† = 0) ∧
      ∑ i, (u i)† ≫ u i = 𝟙 X := by
  sorry

/-- A linear category with a positive adjoint, finite-dimensional hom spaces, split projections and
finite orthogonal sums is semisimple. -/
theorem isSemisimpleCategory_of_dagger (hfin : ∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y))
    (τ : ∀ X : E, (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ {X Y : E} (f : X ⟶ Y), 0 ≤ τ X (f ≫ f†))
    (hτ₀ : ∀ {X Y : E} (f : X ⟶ Y), τ X (f ≫ f†) = 0 → f = 0)
    (hsplit : ∀ {X : E} (p : X ⟶ X), p ≫ p = p → p† = p →
      ∃ (Y : E) (v : Y ⟶ X), v ≫ v† = 𝟙 Y ∧ v† ≫ v = p)
    (hsum : ∀ (n : ℕ) (A : Fin n → E), ∃ (B : E) (v : ∀ i, A i ⟶ B), (∀ i, v i ≫ (v i)† = 𝟙 (A i)) ∧
      (∀ i j, i ≠ j → v i ≫ (v j)† = 0) ∧ ∑ i, (v i)† ≫ v i = 𝟙 B) :
    IsSemisimpleCategory E := by
  sorry

end CategoryTheory
