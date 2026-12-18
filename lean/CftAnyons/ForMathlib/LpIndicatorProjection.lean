/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Multiplication by a set indicator on complex (L^2) -/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Multiplication by the indicator of a measurable set as a bounded operator on (L^2). -/
noncomputable def indicatorProjection {s : Set α} (hs : MeasurableSet s) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let χ := indicatorConstLp ∞ hs (measure_ne_top μ s) (1 : ℂ)
  LinearMap.mkContinuous
    { toFun := fun f ↦ χ • f
      map_add' := Lp.add_smul χ
      map_smul' := fun c f ↦ (Lp.smul_comm c χ f).symm }
    ‖χ‖ (fun f ↦ Lp.norm_smul_le χ f)

/-- Indicator multiplication restricts the representative to the set almost everywhere. -/
theorem coeFn_indicatorProjection {s : Set α} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    indicatorProjection hs f =ᵐ[μ] s.indicator f := by
  let χ := indicatorConstLp ∞ hs (measure_ne_top μ s) (1 : ℂ)
  change ⇑(χ • f : Lp ℂ 2 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_lpSMul (r := 2) χ f, indicatorConstLp_coeFn (p := ∞) (c := (1 : ℂ))
    (hs := hs) (hμs := measure_ne_top μ s)] with x hx hχ
  change _ = _ at hχ
  rw [hx, Pi.smul_apply', hχ]
  by_cases h : x ∈ s <;> simp [h]

/-- The empty set gives the zero operator. -/
@[simp] theorem indicatorProjection_empty :
    indicatorProjection (μ := μ) MeasurableSet.empty = 0 := by
  ext1 f
  rw [zero_apply]
  apply Lp.ext
  filter_upwards [coeFn_indicatorProjection MeasurableSet.empty f, Lp.coeFn_zero ℂ 2 μ]
    with x hx h0
  simpa only [Set.indicator_empty', Pi.zero_apply, h0] using hx

/-- The whole space gives the identity operator. -/
@[simp] theorem indicatorProjection_univ :
    indicatorProjection (μ := μ) MeasurableSet.univ = 1 := by
  ext1 f
  apply Lp.ext
  simpa using coeFn_indicatorProjection MeasurableSet.univ f

/-- Multiplication by a measurable set indicator is a self-adjoint idempotent. -/
theorem isStarProjection_indicatorProjection {s : Set α} (hs : MeasurableSet s) :
    IsStarProjection (indicatorProjection (μ := μ) hs) := by
  constructor
  · ext1 f
    apply Lp.ext
    filter_upwards [coeFn_indicatorProjection hs (indicatorProjection hs f),
      coeFn_indicatorProjection hs f] with x hx hfx
    change indicatorProjection hs (indicatorProjection hs f) x = indicatorProjection hs f x
    by_cases h : x ∈ s <;> simpa [h, hfx] using hx
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_indicatorProjection hs f, coeFn_indicatorProjection hs g] with x hx hy
    change ⟪indicatorProjection hs f x, g x⟫_ℂ = ⟪f x, indicatorProjection hs g x⟫_ℂ
    rw [hx, hy]
    by_cases h : x ∈ s <;> simp [h]

end MeasureTheory.Lp
