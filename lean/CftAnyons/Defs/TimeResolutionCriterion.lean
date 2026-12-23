/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StageComparison
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TimeResolutionFamily
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import CftAnyons.ForMathlib.ContinuousLinearMapBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A criterion for time resolutions

Averages of stage evolutions that are close to the physical evolution at late stages converge to the
projection onto the physical space. The physical evolution is the group of strip unitaries of a
nonnegative injective heat. Its strong continuity and unitarity, and the rate of convergence of the
comparisons on the bands, enter as hypotheses, because they are outputs of the modules
`output-words` and `vector-limit`.

## Main results

* `CftAnyons.stripUnitary_zero`: the strip unitary at time zero is the identity.
* `CftAnyons.IsTimeResolution.of_late`: the criterion.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace CftAnyons

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, CompleteSpace (K k)] {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The strip unitary at time zero of a nonnegative injective heat is the identity.
`db: strip-unitary` -/
theorem stripUnitary_zero {X : H →L[ℂ] H} (h0 : 0 ≤ X) (hinj : Function.Injective X) :
    stripUnitary X 0 = 1 := by
  have hsa := IsSelfAdjoint.of_nonneg h0
  have h : stripUnitary X 0 ∘L X = X := by
    rw [stripUnitary_comp X 0 (exists_stripUnitary X 0)]
    conv_rhs => rw [← cfc_id ℂ X hsa.isStarNormal]
    exact cfc_congr fun z _ ↦ by simp
  exact ContinuousLinearMap.ext <| congrFun <|
    (hsa.denseRange_of_injective hinj).equalizer (stripUnitary X 0).continuous
      (1 : H →L[ℂ] H).continuous (funext fun z ↦ DFunLike.congr_fun h z)

/-- The adjoint comparisons of the limit space converge strongly to the adjoint of the embedding. -/
private theorem tendsto_adjoint_comparison (T : StageTower K H) {j : ∀ k, K k →ₗᵢ[ℂ] G}
    {J : H →ₗᵢ[ℂ] G}
    (hb : ∀ k, ‖(j k).toContinuousLinearMap ∘L T.Λ k ∘L (adjoint (T.Λ k) ∘L T.Λ k) -
        J.toContinuousLinearMap ∘L (adjoint (T.Λ k) ∘L T.Λ k)‖ ≤
      ∑' i, ‖(T.V (k + i)).toContinuousLinearMap ∘L T.Λ (k + i) -
        T.Λ (k + i + 1) ∘L (adjoint (T.Λ (k + i)) ∘L T.Λ (k + i))‖) (ζ : G) :
    Tendsto (fun k ↦ adjoint (T.Λ k) (adjoint (j k).toContinuousLinearMap ζ)) atTop
      (𝓝 (adjoint J.toContinuousLinearMap ζ)) := by
  let a (k : ℕ) : H →L[ℂ] G := (j k).toContinuousLinearMap ∘L T.Λ k - J.toContinuousLinearMap ∘L
      (adjoint (T.Λ k) ∘L T.Λ k)
  have ha : Tendsto (fun k ↦ ‖a k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_sum_nat_add fun i ↦
      ‖(T.V i).toContinuousLinearMap ∘L T.Λ i - T.Λ (i + 1) ∘L (adjoint (T.Λ i) ∘L T.Λ i)‖)
    have := hb k
    rw [T.comp_adjoint_comp_self] at this
    refine this.trans (le_of_eq (tsum_congr fun i ↦ ?_))
    rw [add_comm k i]
  have h3 : Tendsto (fun k ↦ adjoint (a k) ζ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ (adjoint (a k)).le_opNorm ζ) ?_
    simpa [LinearIsometryEquiv.norm_map] using ha.mul_const ‖ζ‖
  have h4 := h3.add (T.tendsto_adjoint_comp_self (adjoint J.toContinuousLinearMap ζ))
  rw [zero_add] at h4
  refine h4.congr fun k ↦ ?_
  simp only [a, map_sub, adjoint_comp, adjoint_adjoint, sub_apply, ContinuousLinearMap.comp_apply,
      sub_add_cancel]

/-- Averages of the strip unitary over vanishing times converge to the identity, also along a
convergent sequence of vectors. -/
private theorem tendsto_average_stripUnitary {X : H →L[ℂ] H} (h0 : 0 ≤ X)
    (hinj : Function.Injective X) (hUc : ∀ ξ, Continuous fun t : ℝ ↦ stripUnitary X t ξ)
    (hUn : ∀ (t : ℝ) ξ, ‖stripUnitary X t ξ‖ = ‖ξ‖) {g : ℝ → ℂ} (hg : Integrable g)
    (hg1 : ∫ u, g u = 1) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0))
    {x : ℕ → H} {ξ : H} (hx : Tendsto x atTop (𝓝 ξ)) :
    Tendsto (fun k ↦ ∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • stripUnitary X t (x k)) atTop
      (𝓝 ξ) := by
  have hU0 : stripUnitary X 0 ξ = ξ := DFunLike.congr_fun (stripUnitary_zero h0 hinj) ξ
  have hsub (k) : (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • stripUnitary X t (x k)) =
      ∫ u : ℝ, g u • stripUnitary X (η k * u) (x k) := by
    have h := Measure.integral_comp_div (fun u : ℝ ↦
        (η k : ℂ)⁻¹ • (g u • stripUnitary X (η k * u) (x k))) (η k)
    have h' : (fun t : ℝ ↦ ((η k : ℂ)⁻¹ * g (t / η k)) • stripUnitary X t (x k)) =
        fun t ↦ (η k : ℂ)⁻¹ • (g (t / η k) • stripUnitary X (η k * (t / η k)) (x k)) := by
      funext t; rw [mul_div_cancel₀ t (hη k).ne', smul_smul]
    rw [h', h, integral_smul, abs_of_pos (hη k), ← Complex.coe_smul, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast (hη k).ne'), one_smul]
  simp_rw [hsub]
  have hlim : ξ = ∫ u : ℝ, g u • ξ := by rw [integral_smul_const, hg1, one_smul]
  rw [hlim]
  have hbd : ∃ M, ∀ k, ‖x k‖ ≤ M := by
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto x hx).exists_norm_le
    exact ⟨M, fun k ↦ hM _ ⟨k, rfl⟩⟩
  obtain ⟨M, hM⟩ := hbd
  refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖g u‖ * M) (fun k ↦ ?_)
      (hg.norm.mul_const M)
    (fun k ↦ .of_forall fun u ↦ ?_) (.of_forall fun u ↦ ?_)
  · exact hg.aestronglyMeasurable.smul
      ((hUc (x k)).comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable
  · rw [norm_smul, hUn]
    exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)
  · refine Tendsto.const_smul ?_ _
    have hc : Tendsto (fun k ↦ stripUnitary X (η k * u) ξ) atTop (𝓝 ξ) := by
      have := ((hUc ξ).tendsto 0).comp
        (by simpa using hη0.mul_const u : Tendsto (fun k ↦ η k * u) atTop (𝓝 0))
      rwa [hU0] at this
    have hd : Tendsto (fun k ↦ stripUnitary X (η k * u) (x k - ξ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hUn]
      exact tendsto_iff_norm_sub_tendsto_zero.1 hx
    simpa [map_sub] using hd.add hc

/-- If the averages of the stage evolutions are close to those of the physical evolution at late
stages, uniformly on the unit ball, for every integrable weight, then the widths resolve the
physical space. The hypothesis `hb` is the rate of `vector-limit.tower`, and `hUc`, `hUn` hold for
injective positive contractions by `output-words.continuity`. `db: time-resolution-family` -/
theorem IsTimeResolution.of_late (T : StageTower K H) {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    (hJ : ∀ ξ, Tendsto (fun k ↦ j k (T.Λ k ξ)) atTop (𝓝 (J ξ)))
    (hb : ∀ k, ‖(j k).toContinuousLinearMap ∘L T.Λ k ∘L (adjoint (T.Λ k) ∘L T.Λ k) -
        J.toContinuousLinearMap ∘L (adjoint (T.Λ k) ∘L T.Λ k)‖ ≤
      ∑' i, ‖(T.V (k + i)).toContinuousLinearMap ∘L T.Λ (k + i) -
        T.Λ (k + i + 1) ∘L (adjoint (T.Λ (k + i)) ∘L T.Λ (k + i))‖)
    {X : H →L[ℂ] H} (h0 : 0 ≤ X) (hinj : Function.Injective X)
    (hUc : ∀ ξ, Continuous fun t : ℝ ↦ stripUnitary X t ξ)
    (hUn : ∀ (t : ℝ) ξ, ‖stripUnitary X t ξ‖ = ‖ξ‖) {f : ℝ → ℂ} (hf : Integrable f)
    (hf1 : ∫ u, f u = 1) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0))
    (B : ∀ k, K k →L[ℂ] K k)
    (hB : ∀ g : ℝ → ℂ, Integrable g → ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop, ∀ φ : K k,
      ‖(∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • NormedSpace.exp (((t : ℂ) * Complex.I) • B k) φ) -
        T.Λ k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
          stripUnitary X t (adjoint (T.Λ k) φ))‖ ≤ ρ * ‖φ‖) :
    IsTimeResolution B j J f η := by
  suffices main : ∀ g : ℝ → ℂ, Integrable g → ∫ u, g u = 1 → ∀ ζ : G,
      Tendsto (fun k ↦ j k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
        NormedSpace.exp (((t : ℂ) * Complex.I) • B k) (adjoint (j k).toContinuousLinearMap ζ)))
        atTop (𝓝 (J (adjoint J.toContinuousLinearMap ζ))) by
    rintro g (rfl | rfl) ζ
    · exact main _ hf hf1 ζ
    · exact main _ (Complex.conjCLE.toContinuousLinearMap.integrable_comp hf)
        ((integral_conj (f := f)).trans (by rw [hf1, map_one])) ζ
  intro g hg hg1 ζ
  set ξ := adjoint J.toContinuousLinearMap ζ
  have hA := tendsto_average_stripUnitary h0 hinj hUc hUn hg hg1 hη hη0
    (tendsto_adjoint_comparison T hb ζ)
  set y : ℕ → H := fun k ↦ ∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
    stripUnitary X t (adjoint (T.Λ k) (adjoint (j k).toContinuousLinearMap ζ))
  have h2 : Tendsto (fun k ↦ j k (T.Λ k (y k))) atTop (𝓝 (J ξ)) := by
    have h3 : Tendsto (fun k ↦ j k (T.Λ k (y k - ξ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hA)
      rw [LinearIsometry.norm_map]; exact T.norm_Λ_apply_le k _
    simpa [map_sub] using h3.add (hJ ξ)
  refine h2.congr_dist (Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hB g hg (ε / (‖ζ‖ + 1)) (by positivity))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, ← map_sub,
      LinearIsometry.norm_map]
  refine (hN k hk _).trans_lt ?_
  have hz : ‖adjoint (j k).toContinuousLinearMap ζ‖ ≤ ‖ζ‖ := by
    refine (le_of_opNorm_le _ ((LinearIsometryEquiv.norm_map _ _).trans_le
        (j k).norm_toContinuousLinearMap_le) ζ).trans_eq (one_mul _)
  calc _ ≤ ε / (‖ζ‖ + 1) * ‖ζ‖ := mul_le_mul_of_nonneg_left hz (by positivity)
    _ < ε / (‖ζ‖ + 1) * (‖ζ‖ + 1) := by gcongr; linarith
    _ = ε := by field_simp

end CftAnyons
