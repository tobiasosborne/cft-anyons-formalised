/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.LpWeightedCompContinuity
public import CftAnyons.ForMathlib.UnitAddCircleDiffeoLift
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The action of the lifts of circle diffeomorphisms on antiperiodic half-densities

An antiperiodic function `F t = exp (π i t) * f t` is a half-density on the double cover of the
circle `ℝ / ℤ`. A lift `φ` of a circle diffeomorphism sends it to `F'` with
`F' (φ t) * √(φ' t) = F t`. In terms of the periodic function `f`, the inverse of this map is
`f ↦ w * (f ∘ φ)` with the weight `w t = √(φ' t) * exp (π i (φ t - t))`. These maps are unitary, and
they form a representation of the group of the lifts in which the translation by one acts as `-1`.
They keep the functions `f` for which `F` is real.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace UnitAddCircle.DiffeoLift

private instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### The weight -/

/-- The weight of a lift in the coordinate of the line. -/
private noncomputable def lineWeight (φ : DiffeoLift) (t : ℝ) : ℂ :=
  √(deriv φ.val t) * Complex.exp (Real.pi * Complex.I * (φ.val t - t))

private theorem periodic_lineWeight (φ : DiffeoLift) : Function.Periodic (lineWeight φ) 1 :=
  fun t ↦ by
    rw [lineWeight, φ.periodic_deriv, φ.add_one, Complex.ofReal_add, Complex.ofReal_add,
      add_sub_add_right_eq_sub, lineWeight]

/-- The weight `√(φ' t) * exp (π i (φ t - t))` of a lift `φ` on the circle. -/
@[no_expose] noncomputable def spinWeight (φ : DiffeoLift) : UnitAddCircle → ℂ :=
  (periodic_lineWeight φ).lift

/-- The weight of a lift in the coordinate of the line. -/
theorem spinWeight_coe (φ : DiffeoLift) (t : ℝ) : spinWeight φ t =
    √(deriv φ.val t) * Complex.exp (Real.pi * Complex.I * (φ.val t - t)) := by
  unfold spinWeight
  rfl

/-- The weight of a lift is continuous. -/
theorem continuous_spinWeight (φ : DiffeoLift) : Continuous (spinWeight φ) := by
  have h₀ := φ.contDiff.continuous
  have h₁ := φ.contDiff.continuous_deriv (by simp)
  have h : Continuous (lineWeight φ) := by
    unfold lineWeight
    fun_prop
  unfold spinWeight
  exact h.quotient_lift _

/-- The squared norm of the weight is the derivative. -/
theorem norm_spinWeight_sq (φ : DiffeoLift) (t : ℝ) :
    ‖spinWeight φ t‖ ^ 2 = deriv φ.val t := by
  have h : (Real.pi * Complex.I * (φ.val t - t) : ℂ) =
      (Real.pi * (φ.val t - t) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [spinWeight_coe, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (φ.deriv_pos t).le]

/-- The weight of the neutral lift is one. -/
theorem spinWeight_one (x : UnitAddCircle) : spinWeight 1 x = 1 := by
  induction x using QuotientAddGroup.induction_on with | _ t
  refine (spinWeight_coe 1 t).trans ?_
  rw [DiffeoLift.deriv_one]
  simp

/-- The cocycle rule for the weights. -/
theorem spinWeight_mul (φ ψ : DiffeoLift) (x : UnitAddCircle) :
    spinWeight (φ * ψ) x = spinWeight ψ x * spinWeight φ (ψ.toCircle x) := by
  induction x using QuotientAddGroup.induction_on with | _ t
  refine (spinWeight_coe _ t).trans (.trans ?_
    (congrArg₂ (· * ·) (spinWeight_coe ψ t) (spinWeight_coe φ (ψ.val t))).symm)
  rw [DiffeoLift.deriv_mul, Real.sqrt_mul (φ.deriv_pos _).le, DiffeoLift.mul_apply,
    mul_mul_mul_comm, ← Complex.exp_add, Complex.ofReal_mul, mul_comm (√(deriv ψ.val t) : ℂ)]
  ring_nf

/-- The weight of an integer translation is a sign. -/
theorem spinWeight_translation (k : ℤ) (x : UnitAddCircle) :
    spinWeight (.translation k) x = ((k.negOnePow : ℤ) : ℂ) := by
  induction x using QuotientAddGroup.induction_on with | _ t
  refine (spinWeight_coe _ t).trans ?_
  have hd : deriv (DiffeoLift.translation k).val t = 1 :=
    ((hasDerivAt_id t).add_const (k : ℝ)).deriv
  have he : (Real.pi * Complex.I * ((DiffeoLift.translation k).val t - t) : ℂ) =
      k * (Real.pi * Complex.I) := by
    rw [DiffeoLift.translation_apply]
    push_cast
    ring
  rw [hd, he, Complex.exp_int_mul, Complex.exp_pi_mul_I, Real.sqrt_one, Complex.ofReal_one, one_mul,
    Int.cast_negOnePow]

/-! ### The unitaries on the functions of the turn -/

/-- The isometry `f ↦ w * (f ∘ φ)` for a lift `φ` with its weight `w`. -/
@[no_expose] noncomputable def spinPullback (φ : DiffeoLift) :
    Lp ℂ 2 (volume : Measure UnitAddCircle) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure UnitAddCircle) :=
  Lp.weightedComp φ.quasiMeasurePreserving_toCircle (continuous_spinWeight φ).aestronglyMeasurable
    fun F _ ↦ AddCircle.lintegral_enorm_sq_mul_comp φ.strictMono φ.hasDerivAt φ.add_one
      φ.toCircle_coe (norm_spinWeight_sq φ) F

/-- The pullback acts on representatives by `w * (f ∘ φ)` almost everywhere. -/
theorem coeFn_spinPullback (φ : DiffeoLift) (f : Lp ℂ 2 (volume : Measure UnitAddCircle)) :
    spinPullback φ f =ᵐ[volume] fun x ↦ spinWeight φ x * f (φ.toCircle x) :=
  Lp.coeFn_weightedComp _ _ _ f

/-- The pullback by the neutral lift is the identity. -/
theorem spinPullback_one (f : Lp ℂ 2 (volume : Measure UnitAddCircle)) : spinPullback 1 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_spinPullback 1 f] with x hx
  rw [hx, spinWeight_one, DiffeoLift.toCircle_one, one_mul]

/-- The pullback reverses the order of the products. -/
theorem spinPullback_mul (φ ψ : DiffeoLift) (f : Lp ℂ 2 (volume : Measure UnitAddCircle)) :
    spinPullback (φ * ψ) f = spinPullback ψ (spinPullback φ f) := by
  apply Lp.ext
  filter_upwards [coeFn_spinPullback (φ * ψ) f, coeFn_spinPullback ψ (spinPullback φ f),
    ψ.quasiMeasurePreserving_toCircle.ae (coeFn_spinPullback φ f)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, spinWeight_mul, DiffeoLift.toCircle_mul, mul_assoc]

/-- The unitary representation of the lifts on the square integrable functions of the circle. The
lift `φ` acts by the pullback by `φ⁻¹`. -/
noncomputable def spinUnitary : DiffeoLift →*
    (Lp ℂ 2 (volume : Measure UnitAddCircle) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure UnitAddCircle)) where
  toFun φ :=
    { spinPullback φ⁻¹ with
      invFun := spinPullback φ
      left_inv := fun f ↦ by
        change spinPullback φ (spinPullback φ⁻¹ f) = f
        rw [← spinPullback_mul, inv_mul_cancel, spinPullback_one]
      right_inv := fun f ↦ by
        change spinPullback φ⁻¹ (spinPullback φ f) = f
        rw [← spinPullback_mul, mul_inv_cancel, spinPullback_one] }
  map_one' := by
    ext1 f
    change spinPullback 1⁻¹ f = f
    rw [inv_one, spinPullback_one]
  map_mul' φ ψ := by
    ext1 f
    change spinPullback (φ * ψ)⁻¹ f = spinPullback φ⁻¹ (spinPullback ψ⁻¹ f)
    rw [mul_inv_rev, spinPullback_mul]

/-- The representation acts by the pullbacks by the inverses. -/
theorem spinUnitary_apply (φ : DiffeoLift) (f : Lp ℂ 2 (volume : Measure UnitAddCircle)) :
    spinUnitary φ f = spinPullback φ⁻¹ f := rfl

/-- The strong continuity of the pullbacks along families of lifts that are jointly continuous with
their derivatives. -/
theorem continuous_spinPullback_apply {S : Type*} [TopologicalSpace S] {φ : S → DiffeoLift}
    (h₀ : Continuous fun p : S × ℝ ↦ (φ p.1).val p.2)
    (h₁ : Continuous fun p : S × ℝ ↦ deriv (φ p.1).val p.2)
    (f : Lp ℂ 2 (volume : Measure UnitAddCircle)) : Continuous fun s ↦ spinPullback (φ s) f := by
  refine Lp.continuous_weightedComp_apply _ _ _ ?_ ?_ f
  · exact AddCircle.continuous_prod_iff.mpr ((AddCircle.continuous_mk' 1).comp h₀)
  · refine AddCircle.continuous_prod_iff.mpr
      ((Continuous.congr ?_) fun p ↦ (spinWeight_coe (φ p.1) p.2).symm)
    fun_prop

/-- The pullbacks keep the functions `f` for which `exp (π i t) * f t` is real. -/
theorem conj_spinPullback {f : Lp ℂ 2 (volume : Measure UnitAddCircle)}
    (hf : ∀ᵐ t, starRingEnd ℂ (f t) = fourier (1 : ℤ) t * f t) (φ : DiffeoLift) :
    ∀ᵐ t, starRingEnd ℂ (spinPullback φ f t) = fourier (1 : ℤ) t * spinPullback φ f t := by
  filter_upwards [coeFn_spinPullback φ f, φ.quasiMeasurePreserving_toCircle.ae hf] with x h₁ h₂
  rw [h₁, map_mul, h₂, ← mul_assoc, ← mul_assoc]
  congr 1
  induction x using QuotientAddGroup.induction_on with | _ t
  change conj (spinWeight φ (t : UnitAddCircle)) * fourier 1 ((φ.val t : ℝ) : UnitAddCircle) =
    fourier 1 (t : UnitAddCircle) * spinWeight φ (t : UnitAddCircle)
  rw [spinWeight_coe, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, fourier_coe_apply,
    fourier_coe_apply, mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

end UnitAddCircle.DiffeoLift
