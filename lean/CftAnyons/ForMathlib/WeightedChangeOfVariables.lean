/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Changes of variables with a positive weight

A change of variables with a weight that vanishes almost nowhere pulls null sets back to null sets.
An increasing differentiable map of the line that commutes with the translation by `T` descends to
the additive circle `ℝ / Tℤ`, and its derivative is the weight of the change of variables there. If
the derivative is positive, the induced map pulls null sets back to null sets.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

/-- If `∫ w (F ∘ τ) dμ = ∫ F dν` for every measurable `F ≥ 0` and the weight `w` vanishes almost
nowhere, then preimages of null sets under `τ` are null sets. -/
theorem MeasureTheory.QuasiMeasurePreserving.of_lintegral_mul_comp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {τ : α → β}
    {w : α → ℝ≥0∞} (hτ : Measurable τ) (hw : Measurable w) (hw₀ : ∀ᵐ x ∂μ, w x ≠ 0)
    (h : ∀ F : β → ℝ≥0∞, Measurable F → ∫⁻ x, w x * F (τ x) ∂μ = ∫⁻ y, F y ∂ν) :
    QuasiMeasurePreserving τ μ ν := by
  refine ⟨hτ.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_⟩
  have hF : Measurable (s.indicator (1 : β → ℝ≥0∞)) := measurable_one.indicator hs
  have h₀ := h _ hF
  rw [lintegral_indicator_one hs, hνs, lintegral_eq_zero_iff (by fun_prop)] at h₀
  rw [Measure.map_apply hτ hs, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h₀, hw₀] with x hx hx₀ hxs
  simp [indicator_of_mem (show τ x ∈ s from hxs), hx₀] at hx

/-- The change of variables on the additive circle by an increasing differentiable map `f` of the
line that commutes with the translation by the period. The map `τ` and the weight `D` of the circle
are those that `f` and its derivative induce. -/
theorem AddCircle.lintegral_ofReal_mul_comp {T : ℝ} [hT : Fact (0 < T)] {f f' : ℝ → ℝ}
    (hm : StrictMono f) (hf : ∀ t, HasDerivAt f (f' t) t) (hadd : ∀ t, f (t + T) = f t + T)
    {τ : AddCircle T → AddCircle T} {D : AddCircle T → ℝ} (hτ : ∀ t : ℝ, τ t = f t)
    (hD : ∀ t : ℝ, D t = f' t) (F : AddCircle T → ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal (D x) * F (τ x) = ∫⁻ x, F x := by
  have himage : f '' Ioc 0 (0 + T) = Ioc (f 0) (f 0 + T) := by
    refine (image_subset_iff.mpr fun t ht ↦ ?_).antisymm ?_
    · exact ⟨hm ht.1, hadd 0 ▸ hm.monotone ht.2⟩
    · rw [← hadd 0]
      exact intermediate_value_Ioc (by linarith [hT.out])
        fun t _ ↦ (hf t).continuousAt.continuousWithinAt
  rw [← AddCircle.lintegral_preimage T 0, ← AddCircle.lintegral_preimage T (f 0), ← himage,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc
      (fun t _ ↦ (hf t).hasDerivWithinAt) (hm.monotone.monotoneOn _)]
  simp only [hτ, hD]

/-- The change of variables of `AddCircle.lintegral_ofReal_mul_comp` for a vector-valued weight
whose squared norm is the derivative. -/
theorem AddCircle.lintegral_enorm_sq_mul_comp {T : ℝ} [Fact (0 < T)] {E : Type*}
    [SeminormedAddCommGroup E] {f f' : ℝ → ℝ} (hm : StrictMono f)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hadd : ∀ t, f (t + T) = f t + T)
    {τ : AddCircle T → AddCircle T} {w : AddCircle T → E} (hτ : ∀ t : ℝ, τ t = f t)
    (hw : ∀ t : ℝ, ‖w t‖ ^ 2 = f' t) (F : AddCircle T → ℝ≥0∞) :
    ∫⁻ x, ‖w x‖ₑ ^ 2 * F (τ x) = ∫⁻ x, F x := by
  refine .trans ?_ (AddCircle.lintegral_ofReal_mul_comp (D := fun x ↦ ‖w x‖ ^ 2) hm hf hadd hτ hw F)
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The map of the additive circle that an increasing map of the line with positive derivative
induces pulls null sets back to null sets. -/
theorem AddCircle.quasiMeasurePreserving_of_lift {T : ℝ} [hT : Fact (0 < T)] {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hadd : ∀ t, f (t + T) = f t + T) (hpos : ∀ t, 0 < f' t)
    {τ : AddCircle T → AddCircle T} (hτ : ∀ t : ℝ, τ t = f t) : QuasiMeasurePreserving τ := by
  obtain rfl : f' = deriv f := funext fun t ↦ (hf t).deriv.symm
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have hτc : Continuous τ := by
    refine QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr ?_
    exact ((AddCircle.continuous_mk' T).comp hfc).congr fun t ↦ (hτ t).symm
  have hper : Function.Periodic (deriv f) T := fun t ↦ by
    rw [← deriv_comp_add_const, funext hadd, deriv_add_const]
  have hD : Measurable hper.lift := by
    have h : hper.lift = fun x ↦ deriv f (AddCircle.measurableEquivIoc T 0 x) := funext fun x ↦ by
      conv_lhs => rw [← AddCircle.coe_equivIoc (p := T) (a := 0) (y := x)]
      rfl
    rw [h]
    exact (measurable_deriv f).comp (measurable_subtype_coe.comp
      (AddCircle.measurableEquivIoc T 0).measurable)
  refine .of_lintegral_mul_comp hτc.measurable hD.ennreal_ofReal (.of_forall fun x ↦ ?_)
    fun F _ ↦ AddCircle.lintegral_ofReal_mul_comp (strictMono_of_deriv_pos hpos) hf hadd hτ
      (fun _ ↦ rfl) F
  induction x using QuotientAddGroup.induction_on with | _ t
  exact (ENNReal.ofReal_pos.mpr (hpos t)).ne'
