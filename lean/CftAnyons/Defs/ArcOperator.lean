/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingRotation
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Operators on an arc of cells of the punctured ring

An endomorphism `T` of `Y^m` acts on the first `m` of the `M` cells of the ring by postcomposition.
Conjugation by the power `U^j` of the rotation moves it to the `m` cells from `j` on.

## Main definitions

* `CategoryTheory.Center.arcOp`: the operator `T_[j] = U^j (T ⊗ 1) U^(-j)`.

## Main results

* `CategoryTheory.Center.arcOp_comp`, `arcOp_id`, `arcOp_add`, `arcOp_smul`: for fixed `j` the map
  `T ↦ T_[j]` is a unital homomorphism of algebras.
* `CategoryTheory.Center.arcOp_add_start`: the rotation moves the start of the arc.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [DaggerCategory C] [DaggerMonoidal C] [Linear ℂ C] [MonoidalLinear ℂ C]

/-- The operator `T_[j] = U^j (T ⊗ 1) U^(-j)` on the states of the ring with `M` cells, for an
endomorphism `T` of `Y^m` and the rotation `U`. It acts on the `m` cells `j, …, j + m - 1` modulo
`M`. `db: arc-operator` -/
noncomputable def arcOp (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {m n M : ℕ} (h : m + n = M)
    (j : ℤ) (T : tensorPow Y m ⟶ tensorPow Y m) :
    (z.1 ⟶ tensorPow Y M) →ₗ[ℂ] (z.1 ⟶ tensorPow Y M) :=
  (ringRotation z Y Y' M ^ j).toLinearMap ∘ₗ
    Linear.rightComp ℂ z.1 ((tensorPowIso Y h).inv ≫ T ▷ tensorPow Y n ≫ (tensorPowIso Y h).hom) ∘ₗ
    (ringRotation z Y Y' M ^ (-j)).toLinearMap

variable (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {m n M : ℕ} (h : m + n = M) (j : ℤ)
  (S T : tensorPow Y m ⟶ tensorPow Y m)

/-- The arc operator on a state. `db: arc-operator` -/
theorem arcOp_apply (f : z.1 ⟶ tensorPow Y M) :
    arcOp z Y Y' h j T f = (ringRotation z Y Y' M ^ j) ((ringRotation z Y Y' M ^ (-j)) f ≫
      (tensorPowIso Y h).inv ≫ T ▷ tensorPow Y n ≫ (tensorPowIso Y h).hom) := rfl

/-- At the start `0` the arc operator is postcomposition. `db: arc-operator` -/
theorem arcOp_zero_start : arcOp z Y Y' h 0 T = Linear.rightComp ℂ z.1
    ((tensorPowIso Y h).inv ≫ T ▷ tensorPow Y n ≫ (tensorPowIso Y h).hom) := rfl

/-- The power `U^l` of the rotation moves the start of the arc by `l`. `db: arc-operator` -/
theorem arcOp_add_start (l : ℤ) : arcOp z Y Y' h (j + l) T =
    (ringRotation z Y Y' M ^ l).toLinearMap ∘ₗ arcOp z Y Y' h j T ∘ₗ
      (ringRotation z Y Y' M ^ (-l)).toLinearMap := by
  rw [arcOp, add_comm j l, neg_add_rev, zpow_add, zpow_add]
  rfl

/-- Arc operators of one arc multiply as the endomorphisms do. `db: arc-operator` -/
theorem arcOp_comp :
    arcOp z Y Y' h j (S ≫ T) = arcOp z Y Y' h j T ∘ₗ arcOp z Y Y' h j S := by
  ext f
  simp [arcOp_apply]

/-- The identity gives the identity on every arc. `db: arc-operator` -/
@[simp]
theorem arcOp_id : arcOp z Y Y' h j (𝟙 _) = LinearMap.id := by
  ext f
  simp only [arcOp_apply, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Category.comp_id,
    zpow_neg, LinearMap.id_apply]
  exact (ringRotation z Y Y' M ^ j).apply_symm_apply f

/-- Arc operators are additive. `db: arc-operator` -/
@[simp]
theorem arcOp_add : arcOp z Y Y' h j (S + T) = arcOp z Y Y' h j S + arcOp z Y Y' h j T := by
  ext f
  simp [arcOp_apply]

/-- Arc operators are homogeneous. `db: arc-operator` -/
@[simp]
theorem arcOp_smul (c : ℂ) : arcOp z Y Y' h j (c • T) = c • arcOp z Y Y' h j T := by
  ext f
  simp [arcOp_apply]

end CategoryTheory.Center
