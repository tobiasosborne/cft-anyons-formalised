/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DualPower
public import CftAnyons.Defs.RingRotation
public import CftAnyons.ForMathlib.CategoryTheory.HalfBraidingUnit
public import CftAnyons.Results.Fusion.BendUnitary

/-!
# A power of the inverse rotation bends a block

Module `nested-block-bend`. The inverse of the rotation `U` of a punctured ring bends one cell round
the puncture. So its power `U⁻ᵐ` bends the block `Y^m` of the first `m` cells, by induction on `m`
and the composition law of the bend map. The block has the nested solution of the conjugate
equations, and this solution is standard.

## Main results

* `CategoryTheory.isStandard_tensorPowExactPairing`: the nested solution of `Y^k` is standard.
* `CategoryTheory.Center.ringRotation_symm_pow_apply`: `U⁻ᵐ` bends the first `m` cells.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The nested solution of a tensor power is standard when the solution of the object is.
`module: nested-block-bend.standard` -/
theorem isStandard_tensorPowExactPairing (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (k : ℕ) :
    letI := tensorPowExactPairing Y Y' k
    IsStandard (tensorPow Y k) (dualPow Y' k) := by
  induction k with
  | zero => exact isStandard_tensorUnit
  | succ k ih =>
    let := tensorPowExactPairing Y Y' k
    have := ih
    exact isStandard_tensor (X := Y) (Y := tensorPow Y k)

namespace Center

attribute [local instance] tensorPowExactPairing isStandard_tensorPowExactPairing

/-- The regrouping `Y^n ⊗ Y ≅ Y^(n+1)` in the rotation. -/
private def snocIso (Y : C) (n : ℕ) : tensorPow Y n ⊗ Y ≅ tensorPow Y (n + 1) :=
  whiskerLeftIso (tensorPow Y n) (ρ_ Y).symm ≪≫ tensorPowIso Y (n := 1) rfl

private theorem ringRotation_symm_eq (z : Center C) (Y Y' : C) [ExactPairing Y Y'] (n : ℕ)
    (f : z.1 ⟶ tensorPow Y (n + 1)) : (ringRotation z Y Y' (n + 1)).symm f =
      bend ℂ z Y Y' (tensorPow Y n) f ≫ (snocIso Y n).hom :=
  ringRotation_succ_symm_apply z Y Y' n f

/-- The bend map of the first `m` of `M` cells, between the two regroupings of `Y^M`. -/
private def blockBend (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {m n M : ℕ} (h : m + n = M)
    (h' : n + m = M) (f : z.1 ⟶ tensorPow Y M) : z.1 ⟶ tensorPow Y M :=
  bend ℂ z (tensorPow Y m) (dualPow Y' m) (tensorPow Y n) (f ≫ (tensorPowIso Y h).inv) ≫
    (tensorPowIso Y h').hom

/-- Bending no cell does nothing. -/
private theorem blockBend_zero (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {M : ℕ}
    (h : 0 + M = M) (h' : M + 0 = M) (f : z.1 ⟶ tensorPow Y M) : blockBend z Y Y' h h' f = f := by
  have key (V : C) (f : z.1 ⟶ V) :
      bend ℂ z (𝟙_ C) (𝟙_ C) V (f ≫ (λ_ V).inv) ≫ (ρ_ V).hom = f := by
    have e : (ε_ (𝟙_ C) (𝟙_ C) : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
    rw [bend_apply, HalfBraiding.β_tensorUnit_hom, e, DaggerCategory.dagger_rightUnitor_hom]
    monoidal
  rw [blockBend, tensorPowIso_zero, tensorPowIso_zero_right]
  exact key _ f

section Regroup

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Append a cell to the second of two blocks. -/
private theorem tensorPowIso_comp_snocIso (Y : C) {m n N : ℕ} (h : m + n = N)
    (h' : m + (n + 1) = N + 1) :
    (tensorPowIso Y h).hom ▷ Y ≫ (snocIso Y N).hom =
      (α_ _ _ _).hom ≫ tensorPow Y m ◁ (snocIso Y n).hom ≫ (tensorPowIso Y h').hom := by
  have key {A B T P Q M : C} (u : Y ⟶ T) {r₁ : A ⊗ B ⟶ P} {r₂ : P ⊗ T ⟶ M} {r₃ : B ⊗ T ⟶ Q}
      {r₄ : A ⊗ Q ⟶ M} (e : r₁ ▷ T ≫ r₂ = (α_ _ _ _).hom ≫ A ◁ r₃ ≫ r₄) :
      r₁ ▷ Y ≫ P ◁ u ≫ r₂ = (α_ _ _ _).hom ≫ A ◁ (B ◁ u ≫ r₃) ≫ r₄ := by
    rw [← whisker_exchange_assoc, e]; simp
  exact key (T := tensorPow Y 1) (ρ_ Y).inv
    (tensorPowIso_assoc Y h (rfl : N + 1 = N + 1) (rfl : n + 1 = n + 1) h')

/-- Move a cell from the end of the first of two blocks to the start of the second. -/
private theorem snocIso_comp_tensorPowIso (Y : C) {m n M : ℕ} (h : n + 1 + m = M)
    (h' : n + (m + 1) = M) :
    (snocIso Y n).hom ▷ tensorPow Y m ≫ (tensorPowIso Y h).hom =
      (α_ (tensorPow Y n) Y (tensorPow Y m)).hom ≫ (tensorPowIso Y h').hom := by
  have key {A B T P M : C} (u : Y ⟶ T) {r₁ : A ⊗ T ⟶ P} {r₂ : P ⊗ B ⟶ M} {r₃ : T ⊗ B ⟶ Y ⊗ B}
      {r₄ : A ⊗ Y ⊗ B ⟶ M} (e : r₁ ▷ B ≫ r₂ = (α_ _ _ _).hom ≫ A ◁ r₃ ≫ r₄)
      (e' : u ▷ B ≫ r₃ = 𝟙 _) : (A ◁ u ≫ r₁) ▷ B ≫ r₂ = (α_ _ _ _).hom ≫ r₄ := by
    calc
      _ = (α_ _ _ _).hom ≫ A ◁ (u ▷ B ≫ r₃) ≫ r₄ := by rw [comp_whiskerRight_assoc, e]; simp
      _ = _ := by rw [e']; simp
  refine key (T := tensorPow Y 1) (ρ_ Y).inv
    (tensorPowIso_assoc Y (rfl : n + 1 = n + 1) h (Nat.add_comm 1 m) h') ?_
  rw [tensorPowIso_succ_hom Y (Nat.add_comm 1 m) (Nat.zero_add m), tensorPowIso_zero]
  change (ρ_ Y).inv ▷ tensorPow Y m ≫ (α_ Y (𝟙_ C) (tensorPow Y m)).hom ≫ Y ◁ (λ_ _).hom = _
  monoidal

end Regroup

/-- Bending one cell and then `m` cells is bending `m + 1` cells. -/
private theorem blockBend_ringRotation_symm (z : Center C) (hz : z.2.IsUnitary) (Y Y' : C)
    [ExactPairing Y Y'] [IsStandard Y Y'] {m n N : ℕ} (h : m + (n + 1) = N + 1)
    (h' : n + 1 + m = N + 1) (k : m + 1 + n = N + 1) (k' : n + (m + 1) = N + 1)
    (f : z.1 ⟶ tensorPow Y (N + 1)) :
    blockBend z Y Y' h h' ((ringRotation z Y Y' (N + 1)).symm f) = blockBend z Y Y' k k' f := by
  have hN : m + n = N := by lia
  let g : z.1 ⟶ Y ⊗ tensorPow Y m ⊗ tensorPow Y n := f ≫ Y ◁ (tensorPowIso Y hN).inv
  have hg : f = g ≫ Y ◁ (tensorPowIso Y hN).hom :=
    (Iso.comp_inv_eq (whiskerLeftIso Y (tensorPowIso Y hN))).1 rfl
  have e₁ : (ringRotation z Y Y' (N + 1)).symm f ≫ (tensorPowIso Y h).inv =
      (bend ℂ z Y Y' (tensorPow Y m ⊗ tensorPow Y n) g ≫ (α_ _ _ _).hom) ≫
        tensorPow Y m ◁ (snocIso Y n).hom := by
    rw [Iso.comp_inv_eq, ringRotation_symm_eq]
    conv_lhs => rw [hg]
    rw [bend_comp_whiskerLeft]
    simp only [Category.assoc]
    rw [tensorPowIso_comp_snocIso Y hN h]
  have e₂ := bend_bend z hz Y Y' (tensorPow Y m) (dualPow Y' m) (tensorPow Y n) g
  rw [blockBend, e₁, bend_comp_whiskerLeft, Category.assoc, snocIso_comp_tensorPowIso Y h' k']
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tensorPowIso Y k').hom) e₂).trans ?_)
  exact congrArg (fun u ↦ bend ℂ z (Y ⊗ tensorPow Y m) (dualPow Y' m ⊗ Y') (tensorPow Y n) u ≫
    (tensorPowIso Y k').hom) (Category.assoc _ _ _)

/-- The `m`-th power of the inverse rotation bends the first `m` cells with the nested solution.
`module: nested-block-bend.power` -/
theorem ringRotation_symm_pow_apply (z : Center C) (hz : z.2.IsUnitary) (Y Y' : C)
    [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ} (h : m + n = M) (h' : n + m = M)
    (f : z.1 ⟶ tensorPow Y M) :
    letI := tensorPowExactPairing Y Y' m
    ((ringRotation z Y Y' M).symm ^ m) f =
      bend ℂ z (tensorPow Y m) (dualPow Y' m) (tensorPow Y n) (f ≫ (tensorPowIso Y h).inv) ≫
        (tensorPowIso Y h').hom := by
  change _ = blockBend z Y Y' h h' f
  induction m generalizing n f with
  | zero =>
    obtain rfl : n = M := by lia
    rw [blockBend_zero]; rfl
  | succ m ih =>
    obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨m + n, by lia⟩
    rw [pow_succ, mul_apply_eq_comp, ih (n := n + 1) (by lia) (by lia),
      blockBend_ringRotation_symm z hz]

end Center

end CategoryTheory
