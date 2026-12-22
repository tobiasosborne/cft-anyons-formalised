/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrals of strongly measurable families of operators

The integral of an integrable scalar function against a bounded strongly measurable family of
operators, taken vector by vector, is a bounded operator. For a strongly continuous family of
unitaries the ranges of the averages near one point span a dense subspace. -/

@[expose] public section

open MeasureTheory

variable {X 𝕜 E F : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]

omit [IsScalarTower ℝ 𝕜 F] in
/-- The integral of a function against bounded vectors is at most the `L¹` norm times the bound. -/
theorem MeasureTheory.norm_integral_smul_le {f : X → 𝕜} (hf : Integrable f μ) {c : X → F} {M : ℝ}
    (hM : ∀ x, ‖c x‖ ≤ M) : ‖∫ x, f x • c x ∂μ‖ ≤ (∫ x, ‖f x‖ ∂μ) * M := by
  refine (norm_integral_le_of_norm_le (hf.norm.mul_const M) (.of_forall fun x ↦ ?_)).trans_eq
    (integral_mul_const _ _)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

/-- The integral of an integrable function against a bounded strongly measurable family of operators
is a bounded operator. -/
theorem ContinuousLinearMap.exists_integral_smul {f : X → 𝕜} (hf : Integrable f μ)
    {c : X → E →L[𝕜] F} (hc : ∀ ξ, AEStronglyMeasurable (fun x ↦ c x ξ) μ) {M : ℝ}
    (hM : ∀ x ξ, ‖c x ξ‖ ≤ M * ‖ξ‖) : ∃ W : E →L[𝕜] F, ∀ ξ, W ξ = ∫ x, f x • c x ξ ∂μ := by
  have hi ξ : Integrable (fun x ↦ f x • c x ξ) μ :=
    hf.smul_bdd (M * ‖ξ‖) (hc ξ) (.of_forall fun x ↦ hM x ξ)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∫ x, f x • c x ξ ∂μ
      map_add' := fun ξ η ↦ by
        simp only [map_add, smul_add]
        exact integral_add (hi ξ) (hi η)
      map_smul' := fun a ξ ↦ by
        simp only [map_smul, smul_comm (f _) a, RingHom.id_apply]
        exact integral_smul a _ }
    ((∫ x, ‖f x‖ ∂μ) * M) fun ξ ↦ ?_, fun ξ ↦ rfl⟩
  rw [mul_assoc]
  exact norm_integral_smul_le hf fun x ↦ hM x ξ

/-- **Averages of unitaries near one point have dense ranges.** Let `Y` be a strongly continuous
family of unitaries on a compact space. A subspace that contains `∫ φ w • Y w ζ` for all vectors `ζ`
and all continuous cutoffs `φ` supported near the point `β` is dense. -/
theorem LinearIsometryEquiv.dense_of_integral_smul_mem {X H K : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Y : X → H ≃ₗᵢ[ℂ] K} (hY : ∀ ζ, Continuous fun w ↦ Y w ζ) (β : X) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {M : Submodule ℂ K}
    (hM : ∀ φ : X → ℝ, Continuous φ → (∀ w, 0 ≤ φ w) → (∀ w, φ w ≤ 1) →
      (∀ w, φ w ≠ 0 → dist w β < δ₀) → ∀ ζ, ∫ w, (φ w : ℂ) • Y w ζ ∂μ ∈ M) :
    Dense (M : Set K) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro η hη
  by_contra hη₀
  -- The vector `η` is `Y β ζ`, so its product with `Y w ζ` is positive for `w` near `β`.
  set ζ := (Y β).symm η with hζ
  let f (w : X) : ℝ := (inner ℂ η (Y w ζ)).re
  have hf : Continuous f := Complex.continuous_re.comp (continuous_const.inner (hY ζ))
  have hfβ : 0 < f β := by
    have h : f β = ‖η‖ ^ 2 := by
      simp only [f, hζ, apply_symm_apply]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) η
    have := norm_pos_iff.2 hη₀
    rw [h]
    positivity
  obtain ⟨δ', hδ', hfδ⟩ := Metric.eventually_nhds_iff.1 (hf.continuousAt.eventually_const_lt hfβ)
  set δ := min δ' δ₀
  have hδ : 0 < δ := lt_min hδ' hδ₀
  let φ (w : X) : ℝ := max 0 (1 - dist w β / δ)
  have hφ : Continuous φ := by fun_prop
  have hφδ (w) (hw : φ w ≠ 0) : dist w β < δ := by
    by_contra h
    refine hw (max_eq_left ?_)
    linarith [(one_le_div hδ).2 (not_lt.1 h)]
  have h₀ (w) : 0 ≤ φ w := le_max_left _ _
  have hmem := hM φ hφ h₀ (fun w ↦ max_le zero_le_one (sub_le_self _ (by positivity)))
    (fun w hw ↦ (hφδ w hw).trans_le (min_le_right _ _)) ζ
  -- So `η` is orthogonal to the average, but the product is the integral of a positive function.
  have hint : Integrable (fun w ↦ (φ w : ℂ) • Y w ζ) μ :=
    ((Complex.continuous_ofReal.comp hφ).smul (hY ζ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hpos : 0 < ∫ w, φ w * f w ∂μ := by
    refine (hφ.mul hf).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := β)
      (.of_compactSpace _) (fun w ↦ ?_) (mul_ne_zero (by simp [φ]) hfβ.ne')
    by_cases hw : φ w = 0
    · simp [hw]
    · exact mul_nonneg (h₀ w) (hfδ ((hφδ w hw).trans_le (min_le_left _ _))).le
  refine hpos.ne' ?_
  have hre := congrArg (RCLike.re (K := ℂ)) ((Submodule.mem_orthogonal' _ _).1 hη _ hmem)
  rw [← integral_inner hint] at hre
  refine Eq.trans (integral_congr_ae (.of_forall fun w ↦ ?_))
    ((integral_re (hint.const_inner η)).trans (hre.trans (RCLike.zero_re (K := ℂ))))
  change φ w * (inner ℂ η (Y w ζ)).re = (inner ℂ η ((φ w : ℂ) • Y w ζ)).re
  rw [inner_smul_right, Complex.re_ofReal_mul]
