/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.UnitaryFusion.GradedHilb

/-!
# Hilbert spaces as blocks with unit copies

In the category of finite-dimensional Hilbert spaces the space with a given finite orthonormal basis
has a standard solution of the conjugate equations and one unit copy for every basis vector. The
examples of the modules on unit copies use this block.
-/

@[expose] public section

open scoped CategoryTheory.DaggerCategory

namespace CategoryTheory.GradedHilb

open MonoidalCategory ExactPairing

/-- The Hilbert space with a given orthonormal basis. -/
private abbrev hilb (ι : Type) [Fintype ι] [DecidableEq ι] : GradedHilb Unit := ⟨ι, fun _ ↦ 1⟩

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The vector `∑ i, e_i ⊗ e_i`. -/
private def diag : 𝟙_ (GradedHilb Unit) ⟶ hilb ι ⊗ hilb ι :=
  ofMatrix (.of fun _ p ↦ if p.1 = p.2 then 1 else 0) fun _ _ h ↦ (h rfl).elim

private theorem mat_diag (p) (x) : mat (diag ι) p x = if x.1 = x.2 then 1 else 0 := rfl

private theorem mat_diag_dagger (x) (p) : mat (diag ι)† x p = if x.1 = x.2 then 1 else 0 := by
  rw [mat_dagger, Matrix.conjTranspose_apply, mat_diag]
  split_ifs <;> simp

private theorem mat_assoc_hom (X Y Z : GradedHilb Unit) (x y) :
    mat (α_ X Y Z).hom x y = if (x.1.1, x.1.2, x.2) = y then 1 else 0 := rfl

private theorem mat_assoc_inv (X Y Z : GradedHilb Unit) (x y) :
    mat (α_ X Y Z).inv x y = if ((x.1, x.2.1), x.2.2) = y then 1 else 0 := rfl

private theorem mat_unitors (X : GradedHilb Unit) (x y) :
    mat ((ρ_ X).hom ≫ (λ_ X).inv) x y = if x.1 = y.2 then 1 else 0 := by
  have h (z) : mat (ρ_ X).hom x z = if x.1 = z then 1 else 0 := rfl
  have h' (z) : mat (λ_ X).inv z y = if (⟨⟩, z) = y then 1 else 0 := rfl
  rw [mat_comp, Matrix.mul_apply]
  simp only [h, h']
  obtain ⟨⟨⟩, y⟩ := y
  simp [Prod.ext_iff]

private theorem mat_unitors' (X : GradedHilb Unit) (x y) :
    mat ((λ_ X).hom ≫ (ρ_ X).inv) x y = if x.2 = y.1 then 1 else 0 := by
  have h (z) : mat (λ_ X).hom x z = if x.2 = z then 1 else 0 := rfl
  have h' (z) : mat (ρ_ X).inv z y = if (z, ⟨⟩) = y then 1 else 0 := rfl
  rw [mat_comp, Matrix.mul_apply]
  simp only [h, h']
  obtain ⟨y, ⟨⟩⟩ := y
  simp [Prod.ext_iff]

/-- The Hilbert space `hilb ι` as its own dual. -/
@[implicit_reducible]
private def selfPairing : ExactPairing (hilb ι) (hilb ι) where
  coevaluation' := diag ι
  evaluation' := (diag ι)†
  coevaluation_evaluation' := by
    ext x y
    rw [mat_unitors]
    simp only [mat_comp, Matrix.mul_apply, mat_whiskerLeft, mat_whiskerRight,
      Matrix.kroneckerMap_apply, mat_diag, mat_diag_dagger, mat_assoc_inv, Matrix.one_apply]
    simp [Fintype.sum_prod_type, ite_and, -Finset.sum_boole]
  evaluation_coevaluation' := by
    ext x y
    rw [mat_unitors']
    simp only [mat_comp, Matrix.mul_apply, mat_whiskerLeft, mat_whiskerRight,
      Matrix.kroneckerMap_apply, mat_diag, mat_diag_dagger, mat_assoc_hom, Matrix.one_apply]
    simp [Fintype.sum_prod_type, ite_and, -Finset.sum_boole, eq_comm (a := x.2)]

private theorem isStandard_selfPairing :
    @IsStandard (GradedHilb Unit) _ _ _ (hilb ι) (hilb ι) (selfPairing ι) := by
  let := selfPairing ι
  refine ⟨fun f ↦ ?_⟩
  change ((diag ι)†)† ≫ hilb ι ◁ f ≫ (diag ι)† = diag ι ≫ f ▷ hilb ι ≫ (diag ι)†
  ext x y
  simp only [DaggerCategory.dagger_dagger, mat_comp, Matrix.mul_apply, mat_whiskerLeft,
    mat_whiskerRight, Matrix.kroneckerMap_apply, mat_diag, mat_diag_dagger, Matrix.one_apply]
  simp [Fintype.sum_prod_type]

/-- The basis vector `e_i` as a map from the unit. -/
private def copies (i : ι) : 𝟙_ (GradedHilb Unit) ⟶ hilb ι :=
  ofMatrix (.of fun _ j ↦ if i = j then 1 else 0) fun _ _ h ↦ (h rfl).elim

private theorem isUnitCopies_copies : IsUnitCopies (copies ι) := by
  have key (i j : ι) : copies ι i ≫ (copies ι j)† = if i = j then 𝟙 _ else 0 := by
    ext x y
    obtain rfl : x = y := rfl
    have h (k : ι) (z) (l) : mat (copies ι k) z l = if k = l then 1 else 0 := rfl
    have h' (k : ι) (z) (l) : mat (copies ι k)† l z = if k = l then 1 else 0 := by
      rw [mat_dagger, Matrix.conjTranspose_apply, h]
      split_ifs <;> simp
    rw [mat_comp, Matrix.mul_apply]
    split_ifs with hij
    · simp only [h, h', hij, mat_id, Matrix.one_apply_eq]
      simp
    · simp [h, h', hij]
  exact ⟨fun i ↦ by simp [key], fun i j h ↦ by simp [key, h]⟩

/-- For every finite set there is a Hilbert space with a standard solution and one unit copy for
every element of the set. `db: unit-copies` -/
theorem exists_isUnitCopies (ι : Type) [Finite ι] :
    ∃ (B B' : GradedHilb Unit) (_ : ExactPairing B B') (_ : IsStandard B B')
      (b : ι → (𝟙_ (GradedHilb Unit) ⟶ B)), IsUnitCopies b := by
  classical
  let := Fintype.ofFinite ι
  exact ⟨_, _, selfPairing ι, isStandard_selfPairing ι, copies ι, isUnitCopies_copies ι⟩

end CategoryTheory.GradedHilb
