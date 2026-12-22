/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.WeightedChangeOfVariables
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.AddCircle
import CftAnyons.ForMathlib.PeriodicHomeomorph
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Lifts of the diffeomorphisms of the circle `ℝ / ℤ`

An orientation-preserving diffeomorphism of `ℝ / ℤ` has lifts to the line: the increasing smooth
homeomorphisms of `ℝ` with smooth inverse that commute with the translation by one. They form a
group. This file records the rules for their derivatives, the map of the circle that a lift induces,
and the continuity of functions on families of circles.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ContDiff

namespace UnitAddCircle

/-- The group of the lifts of the orientation-preserving diffeomorphisms of `ℝ / ℤ`. -/
def diffeoLifts : Subgroup (ℝ ≃ₜ ℝ) where
  carrier := {φ | StrictMono φ ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ φ.symm ∧ ∀ t, φ (t + 1) = φ t + 1}
  one_mem' := ⟨strictMono_id, contDiff_id, contDiff_id, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro φ ψ ⟨hφ, hφs, hφi, hφp⟩ ⟨hψ, hψs, hψi, hψp⟩
    refine ⟨hφ.comp hψ, hφs.comp hψs, hψi.comp hφi, fun t ↦ ?_⟩
    change φ (ψ (t + 1)) = φ (ψ t) + 1
    rw [hψp, hφp]
  inv_mem' := by
    rintro φ ⟨hφ, hφs, hφi, hφp⟩
    refine ⟨fun a b hab ↦ ?_, hφi, hφs, φ.symm_add_one hφp⟩
    rw [← hφ.lt_iff_lt]
    change φ (φ.symm a) < φ (φ.symm b)
    rwa [φ.apply_symm_apply, φ.apply_symm_apply]

/-- The lifts of the orientation-preserving diffeomorphisms of `ℝ / ℤ`, as a type. -/
abbrev DiffeoLift : Type := diffeoLifts

namespace DiffeoLift

/-- The translation of the line by an integer is a lift of the identity. -/
def translation (k : ℤ) : DiffeoLift :=
  ⟨Homeomorph.addRight (k : ℝ), fun _ _ h ↦ add_lt_add_left h _, contDiff_id.add contDiff_const,
    contDiff_id.add contDiff_const, fun t ↦ add_right_comm t 1 (k : ℝ)⟩

/-- The values of an integer translation. -/
@[simp]
theorem translation_apply (k : ℤ) (t : ℝ) : (translation k).val t = t + k := rfl

variable (φ ψ : DiffeoLift)

/-- A lift is increasing. -/
theorem strictMono : StrictMono φ.val := φ.2.1

/-- A lift is smooth. -/
theorem contDiff : ContDiff ℝ ∞ φ.val := φ.2.2.1

/-- A lift commutes with the translation by one. -/
theorem add_one (t : ℝ) : φ.val (t + 1) = φ.val t + 1 := φ.2.2.2.2 t

/-- The product of lifts is the composition. -/
theorem mul_apply (t : ℝ) : (φ * ψ).val t = φ.val (ψ.val t) := rfl

/-- A lift is differentiable. -/
theorem hasDerivAt (t : ℝ) : HasDerivAt φ.val (deriv φ.val t) t :=
  (φ.contDiff.differentiable (by simp) t).hasDerivAt

/-- The chain rule for lifts. -/
theorem deriv_mul (t : ℝ) :
    deriv (φ * ψ).val t = deriv φ.val (ψ.val t) * deriv ψ.val t :=
  ((φ.hasDerivAt _).comp t (ψ.hasDerivAt t)).deriv

/-- The derivative of the neutral lift. -/
theorem deriv_one (t : ℝ) : deriv (1 : DiffeoLift).val t = 1 := deriv_id t

/-- The derivative of a lift is positive. -/
theorem deriv_pos (t : ℝ) : 0 < deriv φ.val t := by
  refine φ.strictMono.monotone.deriv_nonneg.lt_of_ne' fun h ↦ zero_ne_one (α := ℝ) ?_
  rw [← deriv_one t, ← inv_mul_cancel φ, deriv_mul, h, mul_zero]

/-- The derivatives of a lift have period one. -/
theorem periodic_deriv : Function.Periodic (deriv φ.val) 1 := fun t ↦ by
  rw [← deriv_comp_add_const, funext φ.add_one, deriv_add_const]

/-- The map of the circle that a lift induces. -/
noncomputable def toCircle : UnitAddCircle → UnitAddCircle :=
  Function.Periodic.lift (f := fun t ↦ (φ.val t : UnitAddCircle)) (c := 1) fun t ↦
    (congrArg _ (φ.add_one t)).trans (AddCircle.coe_add_period 1 _)

/-- The induced map in the coordinate of the line. -/
@[simp]
theorem toCircle_coe (t : ℝ) : φ.toCircle t = φ.val t := rfl

/-- The neutral lift induces the identity. -/
theorem toCircle_one (x : UnitAddCircle) : toCircle 1 x = x := by
  induction x using QuotientAddGroup.induction_on with | _ t
  rfl

/-- The product of lifts induces the composition. -/
theorem toCircle_mul (x : UnitAddCircle) : (φ * ψ).toCircle x = φ.toCircle (ψ.toCircle x) := by
  induction x using QuotientAddGroup.induction_on with | _ t
  rfl

/-- The map of the circle that a lift induces pulls null sets back to null sets. -/
theorem quasiMeasurePreserving_toCircle : QuasiMeasurePreserving φ.toCircle :=
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  AddCircle.quasiMeasurePreserving_of_lift φ.hasDerivAt φ.add_one φ.deriv_pos φ.toCircle_coe

end DiffeoLift

end UnitAddCircle

/-- A function on a family of circles is continuous if it is so in the coordinate of the line. -/
theorem AddCircle.continuous_prod_iff {T : ℝ} {S X : Type*} [TopologicalSpace S]
    [TopologicalSpace X] {f : S × AddCircle T → X} :
    Continuous f ↔ Continuous fun p : S × ℝ ↦ f (p.1, p.2) :=
  (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.symm
