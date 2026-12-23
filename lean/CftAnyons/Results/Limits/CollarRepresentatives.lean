/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HasWeakLimit
public import CftAnyons.Defs.SmearedProbe
import CftAnyons.ForMathlib.CfcIsometryComp
import CftAnyons.ForMathlib.CompactErrorSelection
import CftAnyons.ForMathlib.DensePointwiseLimit
import CftAnyons.Results.Limits.OutputWords
import CftAnyons.Results.Limits.SmearedConvergence
import CftAnyons.Results.Limits.SmearedProbe
import CftAnyons.Results.Limits.StripGeneratorCalculus
import CftAnyons.Results.Nets.HeatSeparability

/-! # Representatives in a collar -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

section Average

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : H →L[ℂ] H}

/-- Step ⟨2⟩2 of the width to zero: time translates tend strongly to the operator at time zero. -/
private theorem tendsto_timeTranslate_apply (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (c : H →L[ℂ] H) (ξ : H) :
    Tendsto (fun t : ℝ ↦ timeTranslate X t c ξ) (𝓝 0) (𝓝 (c ξ)) := by
  have hzero (v : H) : stripUnitary X 0 v = v := by
    have hadd := (stripGenerator_isSelfAdjoint X h0 h1 hinj).2.2.2.2.2.2.2.2 0 0
    rw [add_zero] at hadd
    refine (LinearIsometry.mk (stripUnitary X 0).toLinearMap
      (norm_stripUnitary_apply X h0 h1 hinj 0)).injective ?_
    exact (congr($hadd v)).symm
  have hU (v : H) : Tendsto (fun t : ℝ ↦ stripUnitary X t v) (𝓝 0) (𝓝 v) := by
    simpa only [hzero] using (continuous_stripUnitary_apply X h0 h1 hinj v).tendsto 0
  have h2 : Tendsto (fun t : ℝ ↦ c (stripUnitary X (-t) ξ)) (𝓝 0) (𝓝 (c ξ)) :=
    (c.continuous.tendsto ξ).comp ((hU ξ).comp (by simpa using (continuous_neg (G := ℝ)).tendsto 0))
  rw [tendsto_iff_norm_sub_tendsto_zero] at h2 ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    (by simpa using h2.add (tendsto_iff_norm_sub_tendsto_zero.mp (hU (c ξ))))
  rw [← norm_stripUnitary_apply X h0 h1 hinj t (c (stripUnitary X (-t) ξ) - c ξ), map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- The kernel of the average over the times `[-s, s]`. -/
private noncomputable def boxKernel (s : ℝ) : ℝ → ℂ :=
  (Set.Icc (-s) s).indicator fun _ ↦ ((2 * s)⁻¹ : ℂ)

private theorem integrable_boxKernel (s : ℝ) : Integrable (boxKernel s) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))

private theorem integral_boxKernel {s : ℝ} (hs : 0 < s) : ∫ t, boxKernel s t = 1 := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [boxKernel, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    sub_neg_eq_add, max_eq_left (by linarith), Complex.real_smul]
  push_cast
  field_simp
  ring

private theorem integral_norm_boxKernel {s : ℝ} (hs : 0 < s) : ∫ t, ‖boxKernel s t‖ = 1 := by
  have h (t : ℝ) : (‖boxKernel s t‖ : ℂ) = boxKernel s t := by
    by_cases ht : t ∈ Set.Icc (-s) s
    · simp [boxKernel, ht, abs_of_pos hs]
    · simp [boxKernel, ht]
  have : ∫ t, (‖boxKernel s t‖ : ℂ) = 1 := by simp only [h, integral_boxKernel hs]
  rw [integral_complex_ofReal] at this
  exact_mod_cast this

private theorem conj_boxKernel (s : ℝ) : (fun t ↦ starRingEnd ℂ (boxKernel s t)) = boxKernel s := by
  ext t
  by_cases ht : t ∈ Set.Icc (-s) s <;> simp [boxKernel, ht, Complex.conj_ofNat]

/-- Step ⟨2⟩3 of the width to zero: averages over `[-s, s]` tend strongly to the operator. -/
private theorem tendsto_smearedProbe_boxKernel (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (c : H →L[ℂ] H) (ξ : H) :
    Tendsto (fun s ↦ smearedProbe X c (boxKernel s) ξ) (𝓝[>] 0) (𝓝 (c ξ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hc⟩ := Metric.eventually_nhds_iff.mp <| Metric.tendsto_nhds.mp
    (tendsto_timeTranslate_apply h0 h1 hinj c ξ) _ (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  have hk := integrable_boxKernel s
  obtain ⟨hi, ha, -⟩ := smearedProbe_apply X h0 h1 hinj c _ hk
  have he : smearedProbe X c (boxKernel s) ξ - c ξ =
      ∫ t, boxKernel s t • (timeTranslate X t c ξ - c ξ) := by
    simp only [smul_sub]
    rw [ha, integral_sub (hi ξ) (hk.smul_const _), integral_smul_const, integral_boxKernel hs.1,
      one_smul]
  rw [dist_eq_norm, he]
  refine (norm_integral_le_of_norm_le (hk.norm.mul_const (ε / 2)) (.of_forall fun t ↦ ?_)).trans_lt
    (by rw [integral_mul_const, integral_norm_boxKernel hs.1]; linarith)
  rw [norm_smul]
  by_cases ht : t ∈ Set.Icc (-s) s
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← dist_eq_norm]
    exact (hc (by rw [Real.dist_0_eq_abs]; exact (abs_le.mpr ht).trans_lt hs.2)).le
  · simp [boxKernel, ht]

end Average

variable {ι : Type*} {l : Filter ι} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- The difference between the outputs of an operator of stage `i` and of an operator on the limit
space, on the vector `ξ`. -/
private noncomputable def outputError (P : HeatLimit l K G 𝓗) (i : ι) (T : K i →L[ℂ] K i)
    (c : 𝓗 →L[ℂ] 𝓗) (ξ : 𝓗) : G :=
  (P.emb i).toContinuousLinearMap (T (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
    (P.limitEmb.toContinuousLinearMap ξ))) - P.limitEmb.toContinuousLinearMap (c ξ)

private theorem norm_input_le (P : HeatLimit l K G 𝓗) (i : ι) (ξ : 𝓗) :
    ‖ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
      (P.limitEmb.toContinuousLinearMap ξ)‖ ≤ ‖ξ‖ :=
  ((P.emb i).norm_adjoint_toContinuousLinearMap_apply_le _).trans_eq (P.limitEmb.norm_map ξ)

/-- Step ⟨1⟩2(a). -/
private theorem norm_outputError_le_add_op (P : HeatLimit l K G 𝓗) (i : ι) (T T' : K i →L[ℂ] K i)
    (c : 𝓗 →L[ℂ] 𝓗) (ξ : 𝓗) :
    ‖outputError P i T c ξ‖ ≤ ‖outputError P i T' c ξ‖ + ‖T' - T‖ * ‖ξ‖ := by
  refine (norm_le_norm_add_norm_sub (outputError P i T' c ξ) _).trans ?_
  refine add_le_add_right ?_ _
  rw [outputError, outputError, sub_sub_sub_cancel_right, ← map_sub, ← sub_apply]
  exact ((P.emb i).norm_map _).trans_le
    ((T' - T).le_of_opNorm_le_of_le le_rfl (norm_input_le P i ξ))

/-- Step ⟨1⟩2(b). -/
private theorem norm_outputError_le_add_limit (P : HeatLimit l K G 𝓗) (i : ι) (T : K i →L[ℂ] K i)
    (c c' : 𝓗 →L[ℂ] 𝓗) (ξ : 𝓗) :
    ‖outputError P i T c ξ‖ ≤ ‖outputError P i T c' ξ‖ + ‖c' ξ - c ξ‖ := by
  have h : outputError P i T c ξ =
      outputError P i T c' ξ + P.limitEmb.toContinuousLinearMap (c' ξ - c ξ) := by
    rw [outputError, outputError, map_sub, sub_add_sub_cancel]
  rw [h]
  exact (norm_add_le _ _).trans_eq (congrArg _ (P.limitEmb.norm_map _))

/-- Step ⟨1⟩2(c). -/
private theorem dist_outputError_le (P : HeatLimit l K G 𝓗) (i : ι) {T : K i →L[ℂ] K i}
    (hT : ‖T‖ ≤ 1) (c : 𝓗 →L[ℂ] 𝓗) (ξ ξ' : 𝓗) :
    dist (outputError P i T c ξ) (outputError P i T c ξ') ≤ (1 + ‖c‖) * dist ξ ξ' := by
  rw [dist_eq_norm, dist_eq_norm, outputError, outputError, sub_sub_sub_comm]
  simp only [← map_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add
    (((P.emb i).norm_map _).trans_le (T.le_of_opNorm_le_of_le hT (norm_input_le P i _)))
    ((P.limitEmb.norm_map _).trans_le (c.le_opNorm _))

private theorem continuous_outputError (P : HeatLimit l K G 𝓗) (i : ι) (c : 𝓗 →L[ℂ] 𝓗) (ξ : 𝓗) :
    Continuous fun T ↦ outputError P i T c ξ := by
  unfold outputError
  fun_prop

/-- Step ⟨1⟩3: at a fixed width the approximating contractions converge to the average of `b`. -/
private theorem tendsto_outputError_of_width {P : HeatLimit l K G 𝓗} {B : ∀ i, K i →L[ℂ] K i}
    (hB : ∀ i, ‖B i‖ ≤ 1) {b : 𝓗 →L[ℂ] 𝓗} (hw : P.HasWeakLimit B b) (s : ℝ)
    {C : ∀ i, K i →L[ℂ] K i}
    (hC : Tendsto (fun i ↦ ‖smearedProbe (P.heat i) (B i) (boxKernel s) - C i‖) l (𝓝 0)) (ξ : 𝓗) :
    Tendsto (fun i ↦ ‖outputError P i (C i) (smearedProbe P.limitHeat b (boxKernel s)) ξ‖ +
      ‖outputError P i (ContinuousLinearMap.adjoint (C i))
        (ContinuousLinearMap.adjoint (smearedProbe P.limitHeat b (boxKernel s))) ξ‖) l (𝓝 0) := by
  have h := P.fullOutput_smearedProbe B ⟨1, hB⟩ b hw (fun _ : Unit ↦ boxKernel s)
    (fun _ ↦ integrable_boxKernel s) fun ε hε ↦ ⟨{()}, fun _ ↦ ⟨(), by simp, by simpa using hε⟩⟩
  have hξ : Tendsto (fun i ↦ ‖smearedProbe (P.heat i) (B i) (boxKernel s) - C i‖ * ‖ξ‖) l
      (𝓝 0) := by simpa using hC.mul_const ‖ξ‖
  have key {T T' : ∀ i, K i →L[ℂ] K i} {c : 𝓗 →L[ℂ] 𝓗}
      (hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ‖outputError P i (T i) c ξ‖ < ε)
      (hTT' : ∀ i, ‖T i - T' i‖ = ‖smearedProbe (P.heat i) (B i) (boxKernel s) - C i‖) :
      Tendsto (fun i ↦ ‖outputError P i (T' i) c ξ‖) l (𝓝 0) := by
    have hT0 : Tendsto (fun i ↦ ‖outputError P i (T i) c ξ‖) l (𝓝 0) :=
      Metric.tendsto_nhds.mpr fun ε hε ↦ by simpa using hT ε hε
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hT0.add hξ)
    rw [← hTT']
    exact norm_outputError_le_add_op P i _ _ c ξ
  rw [← add_zero (0 : ℝ)]
  exact (key (fun ε hε ↦ (h.tendsto ξ ε hε).mono fun _ hi ↦ hi ()) fun _ ↦ rfl).add
    (key (fun ε hε ↦ (h.tendsto_adjoint ξ ε hε).mono fun _ hi ↦ hi ()) fun i ↦ by
      rw [← map_sub, LinearIsometryEquiv.norm_map])

/-- Let contractions `B i` have the weak limit `b`, and let their averages over the times `[-s, s]`
be approximated in norm by contractions from given closed sets `S i`, for every small width `s`.
Then `b` is the full output limit of contractions from the sets `S i`. At every stage the proof
takes a best contraction in `S i`; closedness is needed if a stage lies in every set of the filter.
`module: collar-representatives.representatives` -/
theorem HeatLimit.exists_fullOutput_of_average (P : HeatLimit l K G 𝓗)
    (S : ∀ i, Set (K i →L[ℂ] K i)) (hS : ∀ i, IsClosed (S i))
    (B : ∀ i, K i →L[ℂ] K i) (hB : ∀ i, ‖B i‖ ≤ 1)
    (b : 𝓗 →L[ℂ] 𝓗) (hw : P.HasWeakLimit B b) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (h : ∀ s : ℝ, 0 < s → s < s₀ → ∃ C : ∀ i, K i →L[ℂ] K i, (∀ i, C i ∈ S i ∧ ‖C i‖ ≤ 1) ∧
      Tendsto (fun i ↦ ‖smearedProbe (P.heat i) (B i)
        ((Set.Icc (-s) s).indicator fun _ ↦ ((2 * s)⁻¹ : ℂ)) - C i‖) l (𝓝 0)) :
    ∃ C : ∀ i, K i →L[ℂ] K i, (∀ i, C i ∈ S i ∧ ‖C i‖ ≤ 1) ∧
      P.FullOutput (fun _ : Unit ↦ C) (fun _ ↦ b) := by
  have := separableSpace_of_extendedTraceNorm_ne_top P.limitHeat_nonneg P.limitHeat_injective
    P.extendedTraceNorm_limitHeat_ne_top
  let x := TopologicalSpace.denseSeq 𝓗
  let Q (i : ι) : Set (K i →L[ℂ] K i) := {C | C ∈ S i ∧ ‖C‖ ≤ 1}
  have hQ (i : ι) : IsCompact (Q i) := by
    have : ProperSpace (K i →L[ℂ] K i) := FiniteDimensional.proper ℂ _
    refine ((isCompact_closedBall (0 : K i →L[ℂ] K i) 1).inter_left (hS i)).of_isClosed_subset
      ((hS i).inter (isClosed_le continuous_norm continuous_const)) fun C hC ↦
        ⟨hC.1, mem_closedBall_zero_iff.mpr hC.2⟩
  obtain ⟨C₀, hC₀, -⟩ := h (s₀ / 2) (half_pos hs₀) (half_lt_self hs₀)
  -- for finitely many vectors one small width is good enough
  have hfin (F : Finset ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ T : ∀ i, K i →L[ℂ] K i, (∀ i, T i ∈ Q i) ∧
      ∀ᶠ i in l, ∀ p ∈ F, ‖outputError P i (T i) b (x p)‖ +
        ‖outputError P i (ContinuousLinearMap.adjoint (T i))
          (ContinuousLinearMap.adjoint b) (x p)‖ < ε := by
    have hsmall (c : 𝓗 →L[ℂ] 𝓗) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p ∈ F,
        ‖smearedProbe P.limitHeat c (boxKernel s) (x p) - c (x p)‖ < ε / 3 := by
      refine (eventually_all_finset F).mpr fun p _ ↦ ?_
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (tendsto_smearedProbe_boxKernel
        P.limitHeat_nonneg P.limitHeat_le_one P.limitHeat_injective c (x p)) _ (by positivity)
    obtain ⟨s, ⟨hs, hs'⟩, hb, hb'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hs₀)
      ((hsmall b).and (hsmall (ContinuousLinearMap.adjoint b)))).exists
    obtain ⟨T, hT, hTB⟩ := h s hs hs'
    refine ⟨T, hT, (eventually_all_finset F).mpr fun p hp ↦ ?_⟩
    filter_upwards [(tendsto_outputError_of_width hB hw s hTB (x p)).eventually_lt_const
      (show (0 : ℝ) < ε / 3 by positivity)] with i hi
    have hadj := adjoint_smearedProbe P.limitHeat P.limitHeat_nonneg P.limitHeat_le_one
      P.limitHeat_injective b _ (integrable_boxKernel s)
    rw [conj_boxKernel] at hadj
    have h2 := hb' p hp
    rw [← hadj] at h2
    linarith [hb p hp, norm_outputError_le_add_limit P i (T i) b
        (smearedProbe P.limitHeat b (boxKernel s)) (x p),
      norm_outputError_le_add_limit P i (ContinuousLinearMap.adjoint (T i))
        (ContinuousLinearMap.adjoint b)
        (ContinuousLinearMap.adjoint (smearedProbe P.limitHeat b (boxKernel s))) (x p)]
  obtain ⟨C, hC, hCx⟩ := exists_forall_tendsto_zero_of_finset_approx (l := l) hQ
    (fun i ↦ ⟨C₀ i, hC₀ i⟩)
    (e := fun i p T ↦ ‖outputError P i T b (x p)‖ + ‖outputError P i (ContinuousLinearMap.adjoint T)
      (ContinuousLinearMap.adjoint b) (x p)‖)
    (fun i p ↦ ((continuous_outputError P i b (x p)).norm.add
      ((continuous_outputError P i _ (x p)).comp
        ContinuousLinearMap.adjoint.continuous).norm).continuousOn)
    (fun i p T _ ↦ by positivity) hfin
  -- the minimisers converge on the dense sequence, hence everywhere
  have hlim {T : ∀ i, K i →L[ℂ] K i} (hT : ∀ i, ‖T i‖ ≤ 1) {c : 𝓗 →L[ℂ] 𝓗}
      (hx : ∀ p, Tendsto (fun i ↦ ‖outputError P i (T i) c (x p)‖) l (𝓝 0)) (ξ : 𝓗) (ε : ℝ)
      (hε : 0 < ε) : ∀ᶠ i in l, ‖outputError P i (T i) c ξ‖ < ε := by
    have := (TopologicalSpace.denseRange_denseSeq 𝓗).tendsto_nhds_const_of_eventually_dist_le
      (by positivity) (.of_forall fun i ↦ dist_outputError_le P i (hT i) c)
      (by rintro _ ⟨p, rfl⟩; exact tendsto_zero_iff_norm_tendsto_zero.mpr (hx p)) ξ
    simpa using Metric.tendsto_nhds.mp this ε hε
  refine ⟨C, hC, ⟨max 1 ‖b‖, fun _ i ↦ (hC i).2.trans (le_max_left _ _), fun _ ↦
    le_max_right _ _⟩, fun ξ ↦ (Set.finite_range _).totallyBounded, fun ξ ↦
    (Set.finite_range _).totallyBounded, fun ξ ε hε ↦ ?_, fun ξ ε hε ↦ ?_⟩
  · exact (hlim (fun i ↦ (hC i).2) (fun p ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)) (hCx p)) ξ ε hε).mono fun _ hi _ ↦ hi
  · exact (hlim (fun i ↦ (LinearIsometryEquiv.norm_map _ _).trans_le (hC i).2)
      (fun p ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)) (hCx p)) ξ ε hε).mono fun _ hi _ ↦ hi

end CftAnyons
