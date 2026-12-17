/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BendMap
public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Defs.UnitaryCentre
public import CftAnyons.ForMathlib.CategoryTheory.HalfBraidingUnit
public import CftAnyons.Results.Fusion.SphericalTrace

/-!
# Bending the whole target is the inverse twist

Module `bend-full-turn`. For `z = (a, e)` in the centre and `f : a ⟶ X`, bending all of `X` round
the puncture precomposes `f` with the inverse twist of `z`. The transpose of `f` carries `f` through
the bend. The inverse twist is also the left partial trace of the inverse of the braiding `e_a` of
`z` with itself.

## Main results

* `CategoryTheory.Center.bend_tensorUnit`: the bend map with trivial remainder.
* `CategoryTheory.Center.inverseTwist_eq`: the inverse twist as a partial trace.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Bending the whole target is precomposition with the inverse twist, `L_X f = f τ_z`.
`module: bend-full-turn.full_turn` -/
theorem bend_tensorUnit (z : Center C) (_hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X'] (f : z.1 ⟶ X) :
    bend ℂ z X X' (𝟙_ C) (f ≫ (ρ_ X).inv) ≫ (λ_ X).hom = inverseTwist z a' ≫ f := by
  calc
    _ = 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫ ((z.2.β X').hom ≫ X' ◁ f ≫ ε_ X X') ▷ X ⊗≫ 𝟙 X := by
      rw [bend_apply]; monoidal
    _ = 𝟙 z.1 ⊗≫ z.1 ◁ ((ε_ X X')† ≫ transpose a' X' f ▷ X) ⊗≫
          ((z.2.β a').hom ≫ ε_ z.1 a') ▷ X ⊗≫ 𝟙 X := by
      rw [← transpose_comp_evaluation a' X' f, ← HalfBraiding.naturality_assoc]; monoidal
    _ = 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ z.1 a')† ⊗≫
          ((z.1 ⊗ a') ◁ f ≫ ((z.2.β a').hom ≫ ε_ z.1 a') ▷ X) ⊗≫ 𝟙 X := by
      rw [dagger_evaluation_comp_transpose]; monoidal
    _ = _ := by rw [whisker_exchange, inverseTwist]; monoidal

omit [Linear ℂ C] [Preadditive C] [IsUnitaryFusionCategory C] in
/-- The inverse twist is the left partial trace of the inverse of the braiding `e_a` of `z` with
itself. This holds for every half-braiding and every pairing. `module: bend-full-turn.braiding` -/
theorem inverseTwist_eq (z : Center C) (a' : C) [ExactPairing z.1 a'] :
    inverseTwist z a' = 𝟙 z.1 ⊗≫ (ε_ z.1 a')† ▷ z.1 ⊗≫ a' ◁ (z.2.β z.1).inv ⊗≫
      ε_ z.1 a' ▷ z.1 ⊗≫ 𝟙 z.1 := by
  calc
    _ = (ρ_ z.1).inv ≫ (z.1 ◁ (ε_ z.1 a')† ≫ (α_ _ _ _).inv ≫ (z.2.β a').hom ▷ z.1) ≫
          ε_ z.1 a' ▷ z.1 ≫ (λ_ z.1).hom := by
      simp only [inverseTwist_def, Category.assoc]
    _ = _ := by rw [HalfBraiding.whiskerLeft_comp_β_whiskerRight]; monoidal

end CategoryTheory.Center
