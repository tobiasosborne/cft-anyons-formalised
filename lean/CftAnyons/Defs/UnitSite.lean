/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitaryCentre
public import CftAnyons.Defs.TensorPower
public import CftAnyons.Defs.FusionCategory

/-!
# Unit sites

A unit site has a unitary half-braiding, a central vacancy and two orthonormal copies of the unit
in a tensor power.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

section Vacancy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

/-- A central vacancy is a morphism from the centre unit whose underlying map is an isometry.
`db: central-vacancy` -/
def Center.IsCentralVacancy {D : Center C} (i : 𝟙_ (Center C) ⟶ D) : Prop :=
  i.f ≫ i.f† = 𝟙 (𝟙_ C)

end Vacancy

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [DaggerCategory C]

/-- A family of copies of the unit is orthonormal when each map is an isometry and distinct maps
are orthogonal. `db: unit-copies` -/
def IsUnitCopies {X : C} {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) : Prop :=
  (∀ b, v b ≫ (v b)† = 𝟙 (𝟙_ C)) ∧ ∀ b c, b ≠ c → v b ≫ (v c)† = 0

namespace Center

variable (C) in
/-- A central object with a unitary half-braiding, a vacancy and two orthonormal copies of the
unit in a tensor power. `db: unit-site` -/
structure UnitSite where
  obj : Center C
  isUnitary : obj.2.IsUnitary
  vacancy : 𝟙_ (Center C) ⟶ obj
  isCentralVacancy : IsCentralVacancy vacancy
  power : ℕ
  copies : Fin 2 → (𝟙_ C ⟶ tensorPow obj.1 power)
  isUnitCopies : IsUnitCopies copies

/-- The object of a unit site viewed in the unitary centre. `db: unit-site-object` -/
def UnitSite.unitaryObj (s : UnitSite C) :
    (_root_.CategoryTheory.Center.isUnitary C).FullSubcategory :=
  ⟨s.obj, s.isUnitary⟩

/-- Two orthonormal copies require a positive power, since any isometric endomorphism of the
simple unit is invertible. `db: unit-site` -/
theorem UnitSite.power_pos [Linear ℂ C] [IsUnitaryFusionCategory C] (s : UnitSite C) :
    0 < s.power := by
  obtain ⟨obj, _, _, _, power, copies, hcopies⟩ := s
  change 0 < power
  cases power with
  | succ n => exact Nat.zero_lt_succ n
  | zero =>
    change Fin 2 → (𝟙_ C ⟶ 𝟙_ C) at copies
    have hdiag (b : Fin 2) : copies b ≫ (copies b)† = 𝟙 (𝟙_ C) := hcopies.1 b
    have hne (b : Fin 2) : copies b ≠ 0 := by
      intro h
      have hb := hdiag b
      rw [h, Limits.zero_comp] at hb
      exact id_ne_zero (𝟙_ C) hb.symm
    have : Mono (copies 0) := by
      constructor
      intro Z f g h
      simpa only [Category.assoc, hdiag, Category.comp_id] using
        congrArg (fun k ↦ k ≫ (copies 0)†) h
    have : IsIso (copies 0) := isIso_of_mono_of_ne_zero (hne 0)
    have hz : (copies 1)† = 0 := (cancel_epi (copies 0)).mp (by
      rw [Limits.comp_zero]
      exact hcopies.2 0 1 (by decide))
    exact ((hne 1) (DaggerCategory.dagger_eq_zero.mp hz)).elim

end Center

end CategoryTheory
