/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SeamSpace
public import CftAnyons.Results.Fusion.CentreMultiplicity

/-!
# The ring with a seam splits into punctures

Module `seam-path-unitary`. The insertion of the simple objects of the unitary centre is a unitary
from the orthogonal sum of the spaces `Hom(z, X) ⊗ Hom(d, z)` onto the states of the ring with the
word `X` and the seam `d`. It commutes with the morphisms of words.

## Main results

* `CategoryTheory.Center.seamInsert_apply`: the formula of the insertion.
* `CategoryTheory.Center.inner_seamMap`: the insertion of simple objects is isometric.
* `CategoryTheory.Center.exists_seamMap_unitary`: it is unitary for a complete list.
* `CategoryTheory.Center.seamPost_seamInsert`: it commutes with morphisms of words.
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
  (d d' : C) [ExactPairing d d']

namespace Center

omit [∀ i, IsStandard (S i) (S' i)] in
/-- The insertion on an elementary tensor. `module: seam-path-unitary.formula` -/
theorem seamInsert_apply (z : Center C) (z' : C) [ExactPairing z.1 z'] {X : C} (k : z.1 ⟶ X)
    (ψ : d ⟶ z.1) (i : Fin n) :
    (seamInsert S S' d d' z z' X
        ((k : HomSpace z.1 z' X) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1)) i : d ⊗ S i ⟶ S i ⊗ X) =
      ((√(objDim (S i) (S' i) * objDim z.1 z') / √(∑ j, objDim (S j) (S' j) ^ 2) : ℝ) : ℂ) •
        (ψ ▷ S i ≫ (z.2.β (S i)).hom ≫ S i ◁ k) := by
  rfl

omit [∀ i, IsStandard (S i) (S' i)] in
/-- The insertion commutes with morphisms of words. `module: seam-path-unitary.natural` -/
theorem seamPost_seamInsert (z : Center C) (z' : C) [ExactPairing z.1 z'] {X X₁ : C} (t : X ⟶ X₁)
    (k : z.1 ⟶ X) (ψ : d ⟶ z.1) :
    seamPost S S' d d' t (seamInsert S S' d d' z z' X
        ((k : HomSpace z.1 z' X) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1))) =
      seamInsert S S' d d' z z' X₁
        ((k ≫ t : HomSpace z.1 z' X₁) ⊗ₜ[ℂ] (ψ : HomSpace d d' z.1)) := by
  ext i
  refine (congrArg (· ≫ S i ◁ t) (seamInsert_apply S S' d d' z z' k ψ i)).trans
    (Eq.trans ?_ (seamInsert_apply S S' d d' z z' (k ≫ t) ψ i).symm)
  simp only [Linear.smul_comp, Category.assoc, whiskerLeft_comp]

omit [∀ i, IsStandard (S i) (S' i)] in
/-- The insertion of a family on the summand of one puncture.
`module: seam-path-unitary.single` -/
theorem seamMap_single {m : ℕ} (Z : Fin m → Center C) (Z' : Fin m → C)
    [∀ i, ExactPairing (Z i).1 (Z' i)] (X : C) (j : Fin m)
    (x : HomSpace (Z j).1 (Z' j) X ⊗[ℂ] HomSpace d d' (Z j).1) :
    seamMap S S' d d' Z Z' X (PiLp.single 2 j x) = seamInsert S S' d d' (Z j) (Z' j) X x := by
  let β (i : Fin m) := HomSpace (Z i).1 (Z' i) X ⊗[ℂ] HomSpace d d' (Z i).1
  rw [seamMap, LinearMap.sum_apply, Finset.sum_eq_single j]
  · exact congrArg _ (PiLp.single_eq_same (β := β) 2 j x)
  · intro i _ hij
    exact (congrArg _ (PiLp.single_eq_of_ne (β := β) 2 hij x)).trans (map_zero _)
  · simp

variable [IsStandard d d'] {m : ℕ} (Z : Fin m → (Center.isUnitary C).FullSubcategory)
  (Z' : Fin m → C) [∀ i, ExactPairing (Z i).obj.1 (Z' i)] [∀ i, IsStandard (Z i).obj.1 (Z' i)]
  (hZ : ∀ i, Simple (Z i)) (hZinj : ∀ i j, Nonempty (Z i ≅ Z j) → i = j)
  (hZall : ∀ z : (Center.isUnitary C).FullSubcategory, Simple z → ∃ i, Nonempty (z ≅ Z i))

include hS hinj hall hZ hZinj in
/-- The insertion of pairwise non-isomorphic simple objects of the unitary centre is isometric.
`module: seam-path-unitary.isometric` -/
theorem inner_seamMap (X : C)
    (x y : PiLp 2 fun i ↦ HomSpace (Z i).obj.1 (Z' i) X ⊗[ℂ] HomSpace d d' (Z i).obj.1) :
    inner ℂ (seamMap S S' d d' (fun i ↦ (Z i).obj) Z' X x)
      (seamMap S S' d d' (fun i ↦ (Z i).obj) Z' X y) = inner ℂ x y := by
  sorry

include hS hinj hall hZ hZinj hZall in
/-- The insertion of all simple objects of the unitary centre is unitary.
`module: seam-path-unitary.unitary` -/
theorem exists_seamMap_unitary (X : C) :
    ∃ Ψ : (PiLp 2 fun i ↦ HomSpace (Z i).obj.1 (Z' i) X ⊗[ℂ] HomSpace d d' (Z i).obj.1) ≃ₗᵢ[ℂ]
        SeamSpace S S' d d' X,
      ∀ x, Ψ x = seamMap S S' d d' (fun i ↦ (Z i).obj) Z' X x := by
  sorry

end Center

end CategoryTheory
