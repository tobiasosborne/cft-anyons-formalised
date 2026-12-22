/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.LpIndicatorCLM
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Convergence of the multiplications by indicators

An element of `Lp` with `p < ∞` is the limit of its products with the indicators of sets that
eventually contain almost every point where the element does not vanish.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.Lp

variable {α E ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If almost every point where `f` does not vanish eventually lies in the sets `s k`, then the
products of `f` with the indicators of these sets converge to `f` in `Lp`, for `p < ∞`. -/
theorem tendsto_indicatorCLM (hp : p ≠ ∞) {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set α}
    (hs : ∀ k, MeasurableSet (s k)) (f : Lp E p μ)
    (h : ∀ᵐ x ∂μ, f x ≠ 0 → ∀ᶠ k in l, x ∈ s k) :
    Tendsto (fun k ↦ indicatorCLM 𝕜 (hs k) f) l (𝓝 f) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp₁ : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hf (k) : eLpNorm (⇑(indicatorCLM 𝕜 (hs k) f) - ⇑f) p μ =
      (∫⁻ x, (s k)ᶜ.indicator (fun x ↦ ‖f x‖ₑ ^ p.toReal) x ∂μ) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_indicatorCLM 𝕜 (hs k) f] with x hx
    rw [Pi.sub_apply, hx]
    by_cases hxs : x ∈ s k <;> simp [hxs, hp₁]
  simp only [hf]
  rw [← ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp₁)]
  refine (ENNReal.continuous_rpow_const.tendsto 0).comp ?_
  rw [← lintegral_zero (μ := μ)]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun x ↦ ‖f x‖ₑ ^ p.toReal)
    (.of_forall fun k ↦ ?_) (.of_forall fun k ↦ .of_forall fun x ↦ ?_) ?_ ?_
  · exact ((Lp.stronglyMeasurable f).eNorm.pow_const _).indicator (hs k).compl
  · exact indicator_le_self _ _ x
  · exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp₀ hp (Lp.eLpNorm_lt_top f)).ne
  · filter_upwards [h] with x hx
    refine tendsto_const_nhds.congr' ?_
    by_cases hx₀ : f x = 0
    · exact .of_forall fun k ↦ by simp [indicator, hx₀, hp₁]
    · filter_upwards [hx hx₀] with k hk
      simp [hk]

end MeasureTheory.Lp
