/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.SmearedProbe
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TimeTranslate
public import CftAnyons.ForMathlib.CfcIsometryComp
public import CftAnyons.Results.Limits.HeatFunctions
public import CftAnyons.Results.Limits.OutputWords
public import CftAnyons.Results.Limits.SmearedProbe
public import CftAnyons.Results.Limits.StripGeneratorCalculus
public import CftAnyons.Results.Limits.TimeResolution

/-! # Probes averaged over a vanishing time window

Along a heat limit over `ℕ`, let the bounded probes `B k` converge with their adjoints on the limit
space to an operator `A` of the comparison space. Their averages over the time window of width `ε k`
against an integrable function `f` converge in full output to the compression `J† A J`, together
with their time translates, uniformly for bounded times. The widths must tend to `0` so slowly that
the averaged evolution tends to the projection `J J†`. If `f` has integral one, such widths exist,
and one choice serves all probes.

In a short window the evolution on the right of the probe does not move the physical vector, so the
average acts on the output of the probe only, and there it removes the part outside the limit space.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped InnerProduct

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
  [∀ k, InnerProductSpace ℂ (K k)] [∀ k, FiniteDimensional ℂ (K k)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

section Kernel

private theorem integrable_dilation {h : ℝ → ℂ} (hh : Integrable h) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun t : ℝ ↦ (ε : ℂ)⁻¹ * h (t / ε) :=
  (hh.comp_div hε.ne').const_mul _

/-- Step <1>3: the substitution `s = ε u` in an integral against a rescaled kernel. -/
private theorem integral_norm_dilation_mul (h : ℝ → ℂ) (p : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ s, ‖(ε : ℂ)⁻¹ * h (s / ε)‖ * p s = ∫ u, ‖h u‖ * p (ε * u) := by
  have hs := Measure.integral_comp_div (fun u ↦ ε⁻¹ * (‖h u‖ * p (ε * u))) ε
  rw [integral_const_mul ε⁻¹ fun u ↦ ‖h u‖ * p (ε * u), smul_eq_mul, abs_of_pos hε,
    mul_inv_cancel_left₀ hε.ne'] at hs
  rw [← hs]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε.le,
    mul_div_cancel₀ s hε.ne', mul_assoc]

private theorem integral_norm_dilation (h : ℝ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ s, ‖(ε : ℂ)⁻¹ * h (s / ε)‖ = ∫ u, ‖h u‖ := by
  simpa using integral_norm_dilation_mul h (fun _ ↦ 1) hε

end Kernel

section Heat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem norm_stripUnitary_apply (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (t : ℝ) (v : H) : ‖stripUnitary X t v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    ((stripGenerator_isSelfAdjoint X h0 h1 hinj).2.2.2.2.2.2.2.1 t).2.2 v

private theorem stripUnitary_zero_apply (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (v : H) : stripUnitary X 0 v = v := by
  have hadd := (stripGenerator_isSelfAdjoint X h0 h1 hinj).2.2.2.2.2.2.2.2 0 0
  rw [add_zero] at hadd
  have h := norm_stripUnitary_apply X h0 h1 hinj 0 (stripUnitary X 0 v - v)
  have hv : stripUnitary X 0 (stripUnitary X 0 v) = stripUnitary X 0 v :=
    (DFunLike.congr_fun hadd v).symm
  rw [map_sub, hv, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

private theorem integrable_smul_stripUnitary (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) {h : ℝ → ℂ} (hh : Integrable h) (φ : H) :
    Integrable fun s ↦ h s • stripUnitary X s φ :=
  hh.smul_bdd ‖φ‖ (continuous_stripUnitary_apply X h0 h1 hinj φ).aestronglyMeasurable
    (.of_forall fun s ↦ (norm_stripUnitary_apply X h0 h1 hinj s φ).le)

/-- Step <1>4: the averaged evolution is bounded by the `L¹` norm of the kernel. -/
private theorem norm_integral_smul_stripUnitary_le (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) {h : ℝ → ℂ} (hh : Integrable h) (φ : H) :
    ‖∫ s, h s • stripUnitary X s φ‖ ≤ (∫ s, ‖h s‖) * ‖φ‖ := by
  refine (norm_integral_le_of_norm_le (hh.norm.mul_const ‖φ‖) (.of_forall fun s ↦ ?_)).trans_eq
    (integral_mul_const _ _)
  rw [norm_smul, norm_stripUnitary_apply X h0 h1 hinj]

/-- Step <1>5: the price of removing the evolution on the right of the probe. -/
private theorem norm_smearedProbe_apply_sub_le (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) {h : ℝ → ℂ} (hh : Integrable h) {ε : ℝ} (hε : 0 < ε)
    (D : H →L[ℂ] H) {N : ℝ} (hD : ‖D‖ ≤ N) (φ : H) :
    ‖smearedProbe X D (fun s ↦ (ε : ℂ)⁻¹ * h (s / ε)) φ -
        ∫ s, ((ε : ℂ)⁻¹ * h (s / ε)) • stripUnitary X s (D φ)‖ ≤
      N * ∫ u, ‖h u‖ * ‖stripUnitary X (-(ε * u)) φ - φ‖ := by
  have hi := integrable_dilation hh hε
  obtain ⟨ha, ha', -⟩ := smearedProbe_apply X h0 h1 hinj D _ hi
  have hU := norm_stripUnitary_apply X h0 h1 hinj
  have hc : Continuous fun s : ℝ ↦ ‖stripUnitary X (-s) φ - φ‖ :=
    (((continuous_stripUnitary_apply X h0 h1 hinj φ).comp continuous_neg).sub
      continuous_const).norm
  have hb : Integrable fun s : ℝ ↦
      ‖(ε : ℂ)⁻¹ * h (s / ε)‖ * ‖stripUnitary X (-s) φ - φ‖ := by
    refine hi.norm.mul_bdd (c := 2 * ‖φ‖) hc.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [norm_norm]
    linarith [norm_sub_le (stripUnitary X (-s) φ) φ, hU (-s) φ]
  rw [ha', ← integral_sub (ha φ) (integrable_smul_stripUnitary X h0 h1 hinj hi (D φ)),
    ← integral_norm_dilation_mul h (fun s ↦ ‖stripUnitary X (-s) φ - φ‖) hε,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hb.const_mul N) (.of_forall fun s ↦ ?_)
  change ‖_ • stripUnitary X s (D (stripUnitary X (-s) φ)) - _‖ ≤ _
  rw [← smul_sub, ← map_sub, ← map_sub, norm_smul, hU, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hD _) (norm_nonneg _)

end Heat

/-- Step <1>6: the stage evolutions over times that tend to `0` do not move physical vectors. -/
private theorem tendsto_norm_stripUnitary_sub (P : HeatLimit atTop K G 𝓗) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (ξ : 𝓗) :
    Tendsto (fun k ↦ ‖stripUnitary (P.heat k) (-s k)
        (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ)) -
      ((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ)‖) atTop (𝓝 0) := by
  have hs' : Tendsto (fun k ↦ -s k) atTop (𝓝 0) := by simpa using hs.neg
  have h1 : Tendsto (fun k ↦ P.emb k (stripUnitary (P.heat k) (-s k)
        (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))) -
      P.limitEmb (stripUnitary P.limitHeat (-s k) ξ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [P.tendsto_stripUnitary 1 ξ η hη,
      hs'.eventually (Icc_mem_nhds (neg_lt_zero.mpr one_pos) one_pos)] with k hk hk'
    rw [dist_zero_right]
    exact hk _ hk'
  have h2 : Tendsto (fun k ↦ P.limitEmb (stripUnitary P.limitHeat (-s k) ξ)) atTop
      (𝓝 (P.limitEmb ξ)) := by
    have hc := P.limitEmb.continuous.comp (continuous_stripUnitary_apply P.limitHeat
      P.limitHeat_nonneg P.limitHeat_le_one P.limitHeat_injective ξ)
    simpa [Function.comp_def, stripUnitary_zero_apply P.limitHeat P.limitHeat_nonneg
      P.limitHeat_le_one P.limitHeat_injective] using (hc.tendsto 0).comp hs'
  have h3 := ((h1.add h2).sub (P.tendsto_proj ξ)).norm
  rw [zero_add, sub_self, norm_zero] at h3
  refine h3.congr fun k ↦ ?_
  rw [sub_add_cancel, ← map_sub, (P.emb k).norm_map]

/-- Step <1>8: the mean displacement of a physical vector over the closing window tends to `0`. -/
private theorem tendsto_integral_displacement (P : HeatLimit atTop K G 𝓗) {h : ℝ → ℂ}
    (hh : Integrable h) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (ξ : 𝓗) :
    Tendsto (fun k ↦ ∫ u, ‖h u‖ * ‖stripUnitary (P.heat k) (-(ε k * u))
        (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ)) -
      ((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ)‖) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖h u‖ * (2 * ‖ξ‖)) (fun k ↦ ?_)
    (hh.norm.mul_const _) (fun k ↦ .of_forall fun u ↦ ?_) (.of_forall fun u ↦ ?_)
  · have hc := continuous_stripUnitary_apply (P.heat k) (P.heat_nonneg k) (P.heat_le_one k)
      (P.heat_injective k) (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))
    exact hh.norm.aestronglyMeasurable.mul
      ((hc.comp (continuous_const_mul (ε k)).neg).sub continuous_const).norm.aestronglyMeasurable
  · rw [norm_mul, norm_norm, norm_norm]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_stripUnitary_apply _ (P.heat_nonneg k) (P.heat_le_one k) (P.heat_injective k)]
    have := (P.emb k).norm_adjoint_toContinuousLinearMap_apply_le (P.limitEmb ξ)
    rw [P.limitEmb.norm_map] at this
    linarith
  · have hu : Tendsto (fun k ↦ ε k * u) atTop (𝓝 0) := by simpa using hε.mul_const u
    simpa using (tendsto_norm_stripUnitary_sub P hu ξ).const_mul ‖h u‖

/-- Step <1>9: the averages of one family of probes, at time `0`. -/
private theorem tendsto_smearedProbe_apply (P : HeatLimit atTop K G 𝓗) {h : ℝ → ℂ}
    (hh : Integrable h) {ε : ℕ → ℝ} (hε0 : ∀ k, 0 < ε k) (hε : Tendsto ε atTop (𝓝 0))
    (hres : ∀ ζ : G, Tendsto (fun k ↦ P.emb k (∫ t, ((ε k : ℂ)⁻¹ * h (t / ε k)) •
          stripUnitary (P.heat k) t (((P.emb k).toContinuousLinearMap†) ζ)))
        atTop (𝓝 (P.limitEmb ((P.limitEmb.toContinuousLinearMap†) ζ))))
    {D : ∀ k, K k →L[ℂ] K k} {N : ℝ} (hD : ∀ k, ‖D k‖ ≤ N) {V : G →L[ℂ] G} {ξ : 𝓗}
    (hV : Tendsto (fun k ↦ P.emb k (D k (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))))
        atTop (𝓝 (V (P.limitEmb ξ)))) :
    Tendsto (fun k ↦ P.emb k (smearedProbe (P.heat k) (D k) (fun s ↦ (ε k : ℂ)⁻¹ * h (s / ε k))
        (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))))
      atTop (𝓝 (P.limitEmb ((P.limitEmb.toContinuousLinearMap†) (V (P.limitEmb ξ))))) := by
  set ψ : ∀ k, K k := fun k ↦ ((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ) with hψ
  set ζ := V (P.limitEmb ξ) with hζ
  let R : ∀ k, K k → K k := fun k φ ↦
    ∫ t, ((ε k : ℂ)⁻¹ * h (t / ε k)) • stripUnitary (P.heat k) t φ
  have h1 : Tendsto (fun k ↦ P.emb k (smearedProbe (P.heat k) (D k)
      (fun s ↦ (ε k : ℂ)⁻¹ * h (s / ε k)) (ψ k) - R k (D k (ψ k)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa using (tendsto_integral_displacement P hh hε ξ).const_mul N)
    rw [(P.emb k).norm_map]
    exact norm_smearedProbe_apply_sub_le _ (P.heat_nonneg k) (P.heat_le_one k)
      (P.heat_injective k) hh (hε0 k) (D k) (hD k) (ψ k)
  have h2 : Tendsto (fun k ↦ P.emb k (R k (D k (ψ k)) -
      R k (((P.emb k).toContinuousLinearMap†) ζ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hV).const_mul (∫ u, ‖h u‖))
    have hi := integrable_dilation hh (hε0 k)
    have hU := integrable_smul_stripUnitary (P.heat k) (P.heat_nonneg k) (P.heat_le_one k)
      (P.heat_injective k) hi
    have hadj : ((P.emb k).toContinuousLinearMap†) (P.emb k (D k (ψ k))) = D k (ψ k) :=
      DFunLike.congr_fun (P.emb k).adjoint_comp_self (D k (ψ k))
    have hsub : R k (D k (ψ k)) - R k (((P.emb k).toContinuousLinearMap†) ζ) =
        R k (((P.emb k).toContinuousLinearMap†) (P.emb k (D k (ψ k)) - ζ)) := by
      rw [map_sub, hadj]
      simp only [R]
      rw [← integral_sub (hU _) (hU _)]
      simp only [map_sub, smul_sub]
    rw [(P.emb k).norm_map, hsub]
    refine (norm_integral_smul_stripUnitary_le (P.heat k) (P.heat_nonneg k) (P.heat_le_one k)
      (P.heat_injective k) hi _).trans ?_
    rw [integral_norm_dilation h (hε0 k)]
    exact mul_le_mul_of_nonneg_left ((P.emb k).norm_adjoint_toContinuousLinearMap_apply_le _)
      (integral_nonneg fun _ ↦ norm_nonneg _)
  have h3 := (h1.add h2).add (hres ζ)
  rw [add_zero, zero_add] at h3
  refine h3.congr fun k ↦ ?_
  simp only [map_sub, R]
  abel

/-- Let the probes `B k` be bounded and converge with their adjoints on the limit space to `A`, and
let the averaged evolutions at the widths `ε k → 0` tend strongly to the projection onto the limit
space, for the kernel `f` and for its conjugate. Then the averaged probes converge in full output to
the compression of `A`, with their time translates, uniformly for bounded times.
`module: averaged-probes.average` -/
theorem HeatLimit.fullOutput_averaged (P : HeatLimit atTop K G 𝓗) (f : ℝ → ℂ) (hf : Integrable f)
    (ε : ℕ → ℝ) (hε0 : ∀ k, 0 < ε k) (hε : Tendsto ε atTop (𝓝 0))
    (hres : ∀ ζ : G, Tendsto (fun k ↦ P.emb k (∫ t, ((ε k : ℂ)⁻¹ * f (t / ε k)) •
          stripUnitary (P.heat k) t (((P.emb k).toContinuousLinearMap†) ζ)))
        atTop (𝓝 (P.limitEmb ((P.limitEmb.toContinuousLinearMap†) ζ))))
    (hres' : ∀ ζ : G, Tendsto (fun k ↦ P.emb k (∫ t,
          ((ε k : ℂ)⁻¹ * starRingEnd ℂ (f (t / ε k))) •
            stripUnitary (P.heat k) t (((P.emb k).toContinuousLinearMap†) ζ)))
        atTop (𝓝 (P.limitEmb ((P.limitEmb.toContinuousLinearMap†) ζ))))
    (B : ∀ k, K k →L[ℂ] K k) (M : ℝ) (hM : ∀ k, ‖B k‖ ≤ M) (A : G →L[ℂ] G)
    (hA : ∀ ξ : 𝓗, Tendsto
        (fun k ↦ P.emb k (B k (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))))
        atTop (𝓝 (A (P.limitEmb ξ))))
    (hA' : ∀ ξ : 𝓗, Tendsto
        (fun k ↦ P.emb k (((B k)†) (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))))
        atTop (𝓝 ((A†) (P.limitEmb ξ))))
    (T : ℝ) :
    P.FullOutput (Θ := Set.Icc (-T) T)
      (fun t k ↦ timeTranslate (P.heat k) t
        (smearedProbe (P.heat k) (B k) (fun s ↦ (ε k : ℂ)⁻¹ * f (s / ε k))))
      (fun t ↦ timeTranslate P.limitHeat t
        (P.limitEmb.toContinuousLinearMap† ∘L A ∘L P.limitEmb.toContinuousLinearMap)) := by
  have hprobe (k : ℕ) := smearedProbe_apply (P.heat k) (P.heat_nonneg k) (P.heat_le_one k)
    (P.heat_injective k) (B k) _ (integrable_dilation hf (hε0 k))
  have hadj (k : ℕ) : (smearedProbe (P.heat k) (B k) (fun s ↦ (ε k : ℂ)⁻¹ * f (s / ε k)))† =
      smearedProbe (P.heat k) ((B k)†)
        (fun s ↦ (ε k : ℂ)⁻¹ * starRingEnd ℂ (f (s / ε k))) := by
    rw [adjoint_smearedProbe (P.heat k) (P.heat_nonneg k) (P.heat_le_one k) (P.heat_injective k)
      (B k) _ (integrable_dilation hf (hε0 k))]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  have hf' : Integrable fun t ↦ starRingEnd ℂ (f t) :=
    (RCLike.conjLIE (K := ℂ)).integrable_comp_iff.mpr hf
  have h0 : P.FullOutput (Θ := Unit)
      (fun _ k ↦ smearedProbe (P.heat k) (B k) (fun s ↦ (ε k : ℂ)⁻¹ * f (s / ε k)))
      (fun _ ↦ P.limitEmb.toContinuousLinearMap† ∘L A ∘L P.limitEmb.toContinuousLinearMap) := by
    refine ⟨⟨max ((∫ u, ‖f u‖) * M) ‖P.limitEmb.toContinuousLinearMap† ∘L A ∘L
        P.limitEmb.toContinuousLinearMap‖, fun _ k ↦ le_max_of_le_left ?_,
        fun _ ↦ le_max_right _ _⟩,
      fun ξ ↦ (Set.finite_range _).totallyBounded, fun ξ ↦ (Set.finite_range _).totallyBounded,
      fun ξ η hη ↦ ?_, fun ξ η hη ↦ ?_⟩
    · refine (hprobe k).2.2.trans ?_
      rw [integral_norm_dilation f (hε0 k)]
      exact mul_le_mul_of_nonneg_left (hM k) (integral_nonneg fun _ ↦ norm_nonneg _)
    · filter_upwards [Metric.tendsto_nhds.mp
        (tendsto_smearedProbe_apply P hf hε0 hε hres hM (hA ξ)) η hη] with k hk _
      rwa [dist_eq_norm] at hk
    · filter_upwards [Metric.tendsto_nhds.mp (tendsto_smearedProbe_apply P hf' hε0 hε hres'
        (fun k ↦ (LinearIsometryEquiv.norm_map _ (B k)).trans_le (hM k)) (hA' ξ)) η hη] with k hk _
      rw [hadj k]
      simpa [dist_eq_norm, ContinuousLinearMap.adjoint_comp] using hk
  exact (h0.timeTranslate T).reindex fun t ↦ ((), t)

/-- For an integrable function `f` of integral one there is one sequence of widths `ε₀ k → 0` such
that the averages of all bounded probes that converge with their adjoints on the limit space, at any
widths `ε k → 0` with `ε₀ k ≤ ε k`, converge in full output to the compression of the limit, with
their time translates, uniformly for bounded times. `module: averaged-probes.exists` -/
theorem HeatLimit.exists_fullOutput_averaged (P : HeatLimit atTop K G 𝓗) (f : ℝ → ℂ)
    (hf : Integrable f) (hf1 : ∫ u, f u = 1) :
    ∃ ε₀ : ℕ → ℝ, (∀ k, 0 < ε₀ k) ∧ Tendsto ε₀ atTop (𝓝 0) ∧
      ∀ ε : ℕ → ℝ, (∀ k, ε₀ k ≤ ε k) → Tendsto ε atTop (𝓝 0) →
        ∀ (B : ∀ k, K k →L[ℂ] K k) (M : ℝ) (A : G →L[ℂ] G), (∀ k, ‖B k‖ ≤ M) →
          (∀ ξ : 𝓗, Tendsto
            (fun k ↦ P.emb k (B k (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))))
            atTop (𝓝 (A (P.limitEmb ξ)))) →
          (∀ ξ : 𝓗, Tendsto
            (fun k ↦ P.emb k (((B k)†) (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))))
            atTop (𝓝 ((A†) (P.limitEmb ξ)))) →
          ∀ T : ℝ, P.FullOutput (Θ := Set.Icc (-T) T)
            (fun t k ↦ timeTranslate (P.heat k) t
              (smearedProbe (P.heat k) (B k) (fun s ↦ (ε k : ℂ)⁻¹ * f (s / ε k))))
            (fun t ↦ timeTranslate P.limitHeat t
              (P.limitEmb.toContinuousLinearMap† ∘L A ∘L P.limitEmb.toContinuousLinearMap)) := by
  have hf' : Integrable fun t ↦ starRingEnd ℂ (f t) :=
    (RCLike.conjLIE (K := ℂ)).integrable_comp_iff.mpr hf
  obtain ⟨ε₁, h₁, hl₁, H₁⟩ := P.exists_time_resolution f hf hf1
  obtain ⟨ε₂, -, hl₂, H₂⟩ := P.exists_time_resolution (fun t ↦ starRingEnd ℂ (f t)) hf'
    (by rw [integral_conj, hf1, map_one])
  refine ⟨fun k ↦ max (ε₁ k) (ε₂ k), fun k ↦ lt_max_of_lt_left (h₁ k),
    by simpa using hl₁.max hl₂, fun ε hε hε0 B M A hM hA hA' T ↦ ?_⟩
  have hle₁ (k : ℕ) : ε₁ k ≤ ε k := (le_max_left _ _).trans (hε k)
  exact P.fullOutput_averaged f hf ε (fun k ↦ (h₁ k).trans_le (hle₁ k)) hε0 (H₁ ε hle₁ hε0)
    (H₂ ε (fun k ↦ (le_max_right _ _).trans (hε k)) hε0) B M hM A hA hA' T

end CftAnyons
