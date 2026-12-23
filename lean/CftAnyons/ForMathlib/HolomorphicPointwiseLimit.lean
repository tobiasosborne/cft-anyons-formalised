/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Pointwise limits of bounded sequences of holomorphic functions

A pointwise limit of a uniformly bounded sequence of holomorphic functions is holomorphic: Cauchy's
integral formula passes to the limit by dominated convergence.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On an open set the pointwise limit of a uniformly bounded sequence of holomorphic functions is
holomorphic. -/
theorem differentiableOn_of_tendsto_of_norm_le {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → E}
    {f : ℂ → E} {C : ℝ} (hF : ∀ n, DifferentiableOn ℂ (F n) U) (hC : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ C)
    (h : ∀ z ∈ U, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z))) : DifferentiableOn ℂ f U := by
  intro c hc
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hc)
  have hmem (θ : ℝ) : circleMap c R θ ∈ U := hball (circleMap_mem_closedBall c hR.le θ)
  have hcont (n : ℕ) : Continuous fun θ ↦ F n (circleMap c R θ) :=
    (hF n).continuousOn.comp_continuous (continuous_circleMap c R) hmem
  have hmeas : AEStronglyMeasurable (fun θ ↦ f (circleMap c R θ)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hcont n).aestronglyMeasurable)
      (.of_forall fun θ ↦ h _ (hmem θ))
  have hint : CircleIntegrable f c R :=
    (intervalIntegrable_const (c := C)).mono_fun hmeas.restrict <| .of_forall fun θ ↦
      (le_of_tendsto' (h _ (hmem θ)).norm fun n ↦ hC n _ (hmem θ)).trans (le_abs_self C)
  have hcauchy (w : ℂ) (hw : w ∈ ball c R) :
      f w = (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z := by
    refine tendsto_nhds_unique (h w (hball (ball_subset_closedBall hw))) ?_
    have hn (n : ℕ) : F n w = (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • F n z :=
      (((hF n).diffContOnCl_ball hball).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw).symm
    simp_rw [hn]
    have hne (θ : ℝ) : circleMap c R θ - w ≠ 0 :=
      sub_ne_zero.mpr (circleMap_ne_mem_ball hw θ)
    have hk : Continuous fun θ : ℝ ↦ (circleMap c R θ - w)⁻¹ :=
      ((continuous_circleMap c R).sub continuous_const).inv₀ hne
    have hd : Continuous (deriv (circleMap c R)) := by
      simp_rw [funext (deriv_circleMap c R)]
      fun_prop
    refine Tendsto.const_smul (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun θ ↦ ‖deriv (circleMap c R) θ‖ * (‖(circleMap c R θ - w)⁻¹‖ * C))
      (.of_forall fun n ↦ (hd.smul (hk.smul (hcont n))).aestronglyMeasurable)
      (.of_forall fun n ↦ .of_forall fun θ _ ↦ ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (.of_forall fun θ _ ↦ ((h _ (hmem θ)).const_smul _).const_smul _)) _
    change ‖deriv (circleMap c R) θ • (circleMap c R θ - w)⁻¹ • F n (circleMap c R θ)‖ ≤ _
    rw [norm_smul, norm_smul]
    gcongr
    exact hC n _ (hmem θ)
  lift R to NNReal using hR.le
  have hd := (hasFPowerSeriesOn_cauchy_integral hint hR).differentiableOn
  rw [eball_coe] at hd
  exact ((hd.congr hcauchy).differentiableAt (ball_mem_nhds c hR)).differentiableWithinAt
