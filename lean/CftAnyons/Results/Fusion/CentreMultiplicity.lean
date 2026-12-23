/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.CentreFusion

/-!
# The multiplicities of the punctures in the ring with a seam

Module `centre-multiplicity-count`. The states of a ring with the word `X` and the seam `d` are as
many as the pairs of a morphism `z ⟶ X` and a morphism `d ⟶ z`, summed over the simple objects `z`
of the unitary centre. The proof uses the left adjoint of the forgetful functor of the centre and no
dimension of the centre.

## Main results

* `CategoryTheory.Center.sum_finrank_seam`: the count.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing Center
open scoped DaggerCategory TensorProduct

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {n : ℕ} (S S' : Fin n → C) [∀ i, ExactPairing (S i) (S' i)] [∀ i, IsStandard (S i) (S' i)]
  (hS : ∀ i, Simple (S i)) (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
  (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i))
  {m : ℕ} (Z : Fin m → (Center.isUnitary C).FullSubcategory)
  (hZ : ∀ i, Simple (Z i)) (hZinj : ∀ i j, Nonempty (Z i ≅ Z j) → i = j)
  (hZall : ∀ z : (Center.isUnitary C).FullSubcategory, Simple z → ∃ i, Nonempty (z ≅ Z i))

include hS hinj hall hZ hZinj hZall in
/-- The dimension of the space of the ring with a seam, as a sum over the simple objects of the
unitary centre. `module: centre-multiplicity-count.count` -/
theorem Center.sum_finrank_seam (d X : C) :
    ∑ i, Module.finrank ℂ (d ⊗ S i ⟶ S i ⊗ X) =
      ∑ j, Module.finrank ℂ ((Z j).obj.1 ⟶ X) * Module.finrank ℂ (d ⟶ (Z j).obj.1) := by
  sorry

end CategoryTheory
