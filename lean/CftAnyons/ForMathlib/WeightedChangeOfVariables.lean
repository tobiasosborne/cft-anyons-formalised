/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Changes of variables with a positive weight

A change of variables with a weight that vanishes almost nowhere pulls null sets back to null sets.
An increasing differentiable map of the line that commutes with the translation by `T` descends to
the additive circle `ℝ / Tℤ`, and its derivative is the weight of the change of variables there.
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
