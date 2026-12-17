/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Endomorphisms of a simple object over an algebraically closed field

Mathlib has Schur's lemma as a statement on dimensions and scalar multiples. This file gives the
resulting isomorphism of algebras `End X ≃ₐ[K] K`.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits

variable (K : Type w) [Field K] [IsAlgClosed K] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear K C] [HasKernels C] (X : C) [Simple X] [FiniteDimensional K (X ⟶ X)]

theorem algebraMap_end_bijective_of_simple : Function.Bijective (algebraMap K (End X)) := by
  refine ⟨(algebraMap K (End X)).injective, fun a ↦ ?_⟩
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id K a.asHom
  exact ⟨c, by ext; simpa [Algebra.algebraMap_eq_smul_one] using hc⟩

/-- **Schur's lemma**: the algebra of endomorphisms of a simple object with finite-dimensional
endomorphisms over an algebraically closed field `K` is `K`. -/
noncomputable def endAlgEquivOfSimple : End X ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K (End X)) (algebraMap_end_bijective_of_simple K X)).symm

variable {X}

theorem endAlgEquivOfSimple_smul_id (a : End X) :
    endAlgEquivOfSimple K X a • 𝟙 X = a.asHom := by
  obtain ⟨c, rfl⟩ := (algebraMap_end_bijective_of_simple K X).2 a
  rw [AlgEquiv.commutes]
  simp [Algebra.algebraMap_eq_smul_one]

end CategoryTheory
