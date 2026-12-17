/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BendMap
public import CftAnyons.Defs.TensorPower

/-!
# The positive rotation of the punctured ring

Let `z = (a, e)` be an object of the centre and `Y` a site with dual `Y'`. The states of the ring
with `M` cells round the puncture are the morphisms `a ⟶ Y^M`. The rotation is the inverse of the
bend map of one site, read on this space: for `M = n + 1` the source `Y ⊗ Y^n` is `Y^(n+1)` by
definition, and the target `Y^n ⊗ Y` is regrouped to `Y^(n+1)`.

## Main definitions

* `CategoryTheory.Center.ringRotation`: the rotation `U`, a linear automorphism.

## Main results

* `CategoryTheory.Center.ringRotation_succ_symm_apply`: the inverse of `U` is the bend map.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [DaggerCategory C] [DaggerMonoidal C] [Linear ℂ C] [MonoidalLinear ℂ C]

/-- The positive rotation `U` of the punctured ring with `M` cells, the inverse of the bend map of
one site. For `M = 0` it is the identity. `db: ring-rotation` -/
noncomputable def ringRotation (z : Center C) (Y Y' : C) [ExactPairing Y Y'] :
    (M : ℕ) → (z.1 ⟶ tensorPow Y M) ≃ₗ[ℂ] (z.1 ⟶ tensorPow Y M)
  | 0 => LinearEquiv.refl ℂ _
  | n + 1 => (bendEquiv z Y Y' (tensorPow Y n) ≪≫ₗ
      Linear.homCongr ℂ (Iso.refl z.1)
        (whiskerLeftIso (tensorPow Y n) (ρ_ Y).symm ≪≫ tensorPowIso Y (n := 1) rfl)).symm

/-- Rotation of a ring with zero cells is the identity. `db: ring-rotation` -/
@[simp]
theorem ringRotation_zero (z : Center C) (Y Y' : C) [ExactPairing Y Y'] :
    ringRotation z Y Y' 0 = LinearEquiv.refl ℂ _ := rfl

/-- The inverse of the rotation is the bend map of one site, followed by the regrouping.
`db: ring-rotation` -/
theorem ringRotation_succ_symm_apply (z : Center C) (Y Y' : C) [ExactPairing Y Y'] (n : ℕ)
    (f : z.1 ⟶ tensorPow Y (n + 1)) :
    (ringRotation z Y Y' (n + 1)).symm f =
      bend ℂ z Y Y' (tensorPow Y n) f ≫
        (whiskerLeftIso (tensorPow Y n) (ρ_ Y).symm ≪≫ tensorPowIso Y (n := 1) rfl).hom := by
  change (𝟙 _ ≫ bend ℂ z Y Y' (tensorPow Y n) f) ≫ _ = _
  rw [Category.id_comp]

end CategoryTheory.Center
