/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.DensePointwiseLimit
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # Strong operator convergence from a spanning family -/

@[expose] public section

open Filter
open scoped Topology

/-- Under a uniform bound on the differences, pointwise convergence on a family of dense span
implies pointwise convergence everywhere. -/
theorem ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span
    {𝕜 E F α : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {l : Filter α}
    {T : α → E →L[𝕜] F} {S : E →L[𝕜] F} {C : ℝ} (hs : Dense (Submodule.span 𝕜 s : Set E))
    (hC : 0 ≤ C) (hbound : ∀ᶠ i in l, ‖T i - S‖ ≤ C)
    (h : ∀ x ∈ s, Tendsto (fun i ↦ T i x) l (𝓝 (S x))) (x : E) :
    Tendsto (fun i ↦ T i x) l (𝓝 (S x)) := by
  have hz : Tendsto (fun i ↦ (T i - S) x) l (𝓝 0) := by
    refine hs.tendsto_nhds_const_of_eventually_dist_le hC ?_ ?_ x
    · filter_upwards [hbound] with i hi a b
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((T i - S).le_opNorm _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    · intro y hy
      refine Submodule.span_induction (p := fun v _ ↦ Tendsto (fun i ↦ (T i - S) v) l (𝓝 0))
        ?_ ?_ ?_ ?_ hy
      · intro v hv
        simpa only [sub_apply, sub_self] using (h v hv).sub_const (S v)
      · simpa only [map_zero] using tendsto_const_nhds
      · intro a b _ _ ha hb
        simpa only [map_add, zero_add] using ha.add hb
      · intro c v _ hv
        simpa only [map_smul, smul_zero] using hv.const_smul c
  simpa only [sub_apply, sub_add_cancel, zero_add] using hz.add_const (S x)

/-- A strongly continuous family of contractions, applied to a continuous family of vectors, is
continuous. Auxiliary to `module: transition-gate-rules.products_continuous`. -/
theorem ContinuousLinearMap.continuous_apply_of_norm_le_one
    {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X] {T : X → E →L[𝕜] F}
    (hT : ∀ x, ‖T x‖ ≤ 1) (hc : ∀ z, Continuous fun x ↦ T x z) {v : X → E} (hv : Continuous v) :
    Continuous fun x ↦ T x (v x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ : Tendsto (fun x ↦ ‖v x - v x₀‖ + ‖T x (v x₀) - T x₀ (v x₀)‖) (𝓝 x₀)
      (𝓝 0) := by
    have a := tendsto_iff_norm_sub_tendsto_zero.1 (hv.tendsto x₀)
    have b := tendsto_iff_norm_sub_tendsto_zero.1 ((hc (v x₀)).tendsto x₀)
    simpa using a.add b
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) h₁
  calc ‖T x (v x) - T x₀ (v x₀)‖ = ‖T x (v x - v x₀) + (T x (v x₀) - T x₀ (v x₀))‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖T x (v x - v x₀)‖ + ‖T x (v x₀) - T x₀ (v x₀)‖ := norm_add_le _ _
    _ ≤ _ := by
      gcongr
      exact ((T x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hT x))
