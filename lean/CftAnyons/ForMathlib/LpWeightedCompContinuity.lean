/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.LpWeightedComp
import CftAnyons.ForMathlib.IsometryStrongContinuity
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Strong continuity of weighted composition operators

If the map `τ s` and the weight `w s` are jointly continuous in the parameter `s` and the point of a
compact space, then the isometries `f ↦ w s • (f ∘ τ s)` of `L²` depend strongly continuously on
`s`. For continuous `f` the values converge uniformly, and continuous functions are dense.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Lp

/-- Weighted composition operators whose maps and weights are jointly continuous on a compact space
depend strongly continuously on the parameter. -/
theorem continuous_weightedComp_apply {S α β E 𝕜 : Type*} [TopologicalSpace S]
    [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [CompactSpace β] [NormalSpace β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {ν : Measure β} [IsFiniteMeasure ν] [ν.WeaklyRegular]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [SecondCountableTopologyEither α E] [SecondCountableTopologyEither β E]
    {τ : S → α → β} {w : S → α → 𝕜} (hτ : ∀ s, QuasiMeasurePreserving (τ s) μ ν)
    (hw : ∀ s, AEStronglyMeasurable (w s) μ)
    (h : ∀ s, ∀ F : β → ℝ≥0∞, Measurable F →
      ∫⁻ x, ‖w s x‖ₑ ^ 2 * F (τ s x) ∂μ = ∫⁻ y, F y ∂ν)
    (hτ' : Continuous fun p : S × α ↦ τ p.1 p.2) (hw' : Continuous fun p : S × α ↦ w p.1 p.2)
    (f : Lp E 2 ν) : Continuous fun s ↦ weightedComp (hτ s) (hw s) (h s) f := by
  refine LinearIsometry.continuous_apply_of_dense
    (ContinuousMap.toLp_denseRange (p := 2) E ν 𝕜 ENNReal.ofNat_ne_top) ?_ f
  rintro _ ⟨k, rfl⟩
  let G (s : S) : C(α, E) := ⟨fun x ↦ w s x • k (τ s x),
    (hw'.comp (.prodMk_right s)).smul (k.continuous.comp (hτ'.comp (.prodMk_right s)))⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _
    (hw'.smul (k.continuous.comp hτ'))
  refine ((ContinuousMap.toLp 2 μ 𝕜).continuous.comp hG).congr fun s ↦ ?_
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := 𝕜) μ (G s),
    coeFn_weightedComp (hτ s) (hw s) (h s) (ContinuousMap.toLp 2 ν 𝕜 k),
    (hτ s).ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := 𝕜) ν k)] with x h₁ h₂ h₃
  rw [h₂, h₃]
  exact h₁

end MeasureTheory.Lp
