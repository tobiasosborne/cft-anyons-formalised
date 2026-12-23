/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import CftAnyons.ForMathlib.LpIndicatorLimit
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Continuous functions that vanish off an open set

On a compact metric space every element of `Lp`, `p < ∞`, that vanishes almost everywhere off an
open set is a limit of continuous functions that vanish everywhere off this set.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory.Lp

section

variable {X E F G : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- A pointwise bound by the sum of two norms gives the bound in `Lp`. -/
theorem norm_le_norm_add_norm_of_ae_le [Fact (1 ≤ p)] {f : Lp E p μ} {g : Lp F p μ} {h : Lp G p μ}
    (hfgh : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖ + ‖h x‖) : ‖f‖ ≤ ‖g‖ + ‖h‖ := by
  rw [norm_def, norm_def, norm_def, ← ENNReal.toReal_add (by finiteness) (by finiteness)]
  refine ENNReal.toReal_mono (by finiteness) ?_
  rw [← eLpNorm_norm g (Lp.aestronglyMeasurable g), ← eLpNorm_norm h (Lp.aestronglyMeasurable h)]
  refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable f) ?_).trans (eLpNorm_add_le Fact.out)
  filter_upwards [hfgh] with x hx
  exact hx.trans (Real.le_norm_self _)

end

variable {X 𝕜 : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] [RCLike 𝕜]

/-- An element of `Lp`, `p < ∞`, on a compact metric space that vanishes almost everywhere off an
open set is a limit of continuous functions that vanish off this set. -/
theorem exists_continuousMap_norm_sub_lt (hp : p ≠ ∞) {U : Set X} (hU : IsOpen U) {f : Lp 𝕜 p μ}
    (hf : ∀ᵐ x ∂μ, x ∉ U → f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, 𝕜), (∀ x ∉ U, g x = 0) ∧ ‖f - ContinuousMap.toLp p μ 𝕜 g‖ < ε := by
  obtain ⟨ψ, hψ⟩ := (ContinuousMap.toLp_denseRange 𝕜 μ 𝕜 hp).exists_dist_lt f (half_pos hε)
  rw [dist_eq_norm_sub] at hψ
  obtain hempty | hne := Uᶜ.eq_empty_or_nonempty
  · exact ⟨ψ, fun x hx ↦ (hempty.subset hx).elim, hψ.trans (half_lt_self hε)⟩
  -- Cut `f` off to the points at a positive distance from the complement of `U`.
  have hs (k : ℕ) : MeasurableSet {x | 1 / ((k : ℝ) + 1) ≤ infDist x Uᶜ} :=
    measurableSet_le measurable_const (continuous_infDist_pt _).measurable
  have hlim := tendsto_indicatorCLM 𝕜 hp (l := atTop) hs f <| by
    filter_upwards [hf] with x hx hx₀
    have hxU : 0 < infDist x Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h ↦ hx₀ (hx h)
    exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hxU
  obtain ⟨k, hk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually_lt_const
    (half_pos hε)).exists
  -- Multiply `ψ` with a continuous function that is `1` at these points and vanishes off `U`.
  let χ : C(X, ℝ) := ⟨fun x ↦ min 1 (((k : ℝ) + 1) * infDist x Uᶜ),
    continuous_const.min (continuous_const.mul (continuous_infDist_pt _))⟩
  have hχ₀ (x) : 0 ≤ χ x := le_min zero_le_one (mul_nonneg (by positivity) infDist_nonneg)
  have hχ₁ (x) : χ x ≤ 1 := min_le_left _ _
  have hk₀ : (0 : ℝ) < k + 1 := by positivity
  refine ⟨⟨fun x ↦ (χ x : 𝕜) * ψ x, by fun_prop⟩, fun x hx ↦ ?_, ?_⟩
  · have : χ x = 0 := by
      simp [χ, infDist_zero_of_mem (show x ∈ Uᶜ from hx)]
    simp [this]
  · refine (norm_le_norm_add_norm_of_ae_le (g := f - ContinuousMap.toLp p μ 𝕜 ψ)
      (h := indicatorCLM 𝕜 (hs k) f - f) ?_).trans_lt ((add_lt_add hψ hk).trans_eq (add_halves ε))
    filter_upwards [coeFn_indicatorCLM 𝕜 (hs k) f, coeFn_sub f (ContinuousMap.toLp p μ 𝕜 ψ),
      coeFn_sub (indicatorCLM 𝕜 (hs k) f) f, ContinuousMap.coeFn_toLp (p := p) μ (𝕜 := 𝕜) ψ,
      coeFn_sub f (ContinuousMap.toLp p μ 𝕜 ⟨fun x ↦ (χ x : 𝕜) * ψ x, by fun_prop⟩),
      ContinuousMap.coeFn_toLp (p := p) μ (𝕜 := 𝕜) ⟨fun x ↦ (χ x : 𝕜) * ψ x, by fun_prop⟩]
      with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₂, h₃, h₅, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h₁, h₄, h₆]
    have h₇ : f x - (χ x : 𝕜) * ψ x = (χ x : 𝕜) * (f x - ψ x) + ((1 - χ x : ℝ) : 𝕜) * f x := by
      push_cast; ring
    rw [ContinuousMap.coe_mk, h₇]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hχ₀ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ x)
    · by_cases hx : x ∈ {x | 1 / ((k : ℝ) + 1) ≤ infDist x Uᶜ}
      · have : χ x = 1 := min_eq_left (by rwa [mem_ofPred_eq, div_le_iff₀' hk₀] at hx)
        simp [this]
      · rw [indicator_of_notMem hx, zero_sub, _root_.norm_neg, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (sub_nonneg.2 (hχ₁ x))]
        exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ₀ x))

end MeasureTheory.Lp
