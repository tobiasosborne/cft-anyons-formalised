/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HasWeakLimit
public import CftAnyons.Defs.SmearedProbe
public import CftAnyons.ForMathlib.CfcIsometryComp
public import CftAnyons.ForMathlib.DensePointwiseLimit
public import CftAnyons.ForMathlib.IntegrableTail
public import CftAnyons.Results.Limits.HeatFunctions
public import CftAnyons.Results.Limits.SmearedConvergence.Multiplier
public import CftAnyons.Results.Limits.SmearedProbe
public import CftAnyons.Results.Limits.TraceInBases

/-! # One time smearing removes the escape to high energy

A bounded family of probes on a heat limit with a weak physical limit `b`, smeared in time against
integrable functions `f θ`, converges in full output to the smearings of `b`. The convergence is
uniform in `θ` if the family `f` is totally bounded in the `L¹` distance. The filter is arbitrary.

On an eigenvector of the limit heat the smearing is, up to a small error, a continuous function of
the heat that vanishes at `0`, applied to the output of the probe. Such functions converge in norm,
and on the limit space they are norm limits of operators of finite rank, so that they turn the weak
limit of the probes into a norm limit.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- Step <1>2: the adjoints have the adjoint weak limit. -/
private theorem hasWeakLimit_adjoint {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗} (h : P.HasWeakLimit C c) :
    P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (C i)) (ContinuousLinearMap.adjoint c) := by
  intro ξ η
  have h1 := (Complex.continuous_conj.tendsto _).comp (h η ξ)
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right] at h1
  refine h1.congr fun i ↦ ?_
  rw [Function.comp_apply, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Step <1>6: the times of the stages move onto an eigenvector of the limit heat. -/
private theorem eventually_norm_stripUnitary_sub_lt (P : HeatLimit l K G 𝓗) {E : ℝ} {ξ : 𝓗}
    (hξ : P.limitHeat ξ = (Real.exp (-E) : ℂ) • ξ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ Set.Icc (-T) T,
      ‖stripUnitary (P.heat i) (-t)
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ)) -
        Complex.exp (-(t * E) * Complex.I) •
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ)‖ < ε := by
  filter_upwards [P.tendsto_stripUnitary T ξ (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp (P.tendsto_proj ξ) (ε / 2) (half_pos hε)] with i h1 h2 t ht
  have h3 := h1 (-t) ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  rw [dist_eq_norm] at h2
  set u := ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ)
  set e := Complex.exp (-(t * E) * Complex.I) with he
  have hen : ‖e‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (-(t * E))
    push_cast at this
    exact this
  have hU : stripUnitary P.limitHeat (-t) ξ = e • ξ := by
    rw [stripUnitary_apply_of_apply_eq_smul P.limitHeat P.limitHeat_nonneg P.limitHeat_le_one
      P.limitHeat_injective _ (Real.exp_pos _) ξ hξ, Real.log_exp, he]
    congr 3
    push_cast
    ring
  rw [hU, map_smul] at h3
  have hsplit : P.emb i (stripUnitary (P.heat i) (-t) u - e • u) =
      (P.emb i (stripUnitary (P.heat i) (-t) u) - e • P.limitEmb ξ) -
        e • (P.emb i u - P.limitEmb ξ) := by
    rw [map_sub, map_smul, smul_sub]
    abel
  rw [← (P.emb i).norm_map, hsplit]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_smul, hen, one_mul]
  linarith

/-- The embedded error of the smearing at the stage `i`: the operator `D_i(f)` of the proof. -/
private noncomputable def smearingError (P : HeatLimit l K G 𝓗) (C : ∀ i, K i →L[ℂ] K i)
    (c : 𝓗 →L[ℂ] 𝓗) (f : ℝ → ℂ) (i : ι) : 𝓗 →L[ℂ] G :=
  (P.emb i).toContinuousLinearMap ∘L smearedProbe (P.heat i) (C i) f ∘L
      ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap ∘L
        P.limitEmb.toContinuousLinearMap -
    P.limitEmb.toContinuousLinearMap ∘L smearedProbe P.limitHeat c f

private theorem smearingError_apply (P : HeatLimit l K G 𝓗) (C : ∀ i, K i →L[ℂ] K i)
    (c : 𝓗 →L[ℂ] 𝓗) (f : ℝ → ℂ) (i : ι) (ξ : 𝓗) :
    smearingError P C c f i ξ =
      P.emb i (smearedProbe (P.heat i) (C i) f
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ))) -
      P.limitEmb (smearedProbe P.limitHeat c f ξ) := rfl

private theorem norm_adjoint_emb_limitEmb_le (P : HeatLimit l K G 𝓗) (i : ι) (ξ : 𝓗) :
    ‖ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ)‖ ≤ ‖ξ‖ :=
  ((P.emb i).norm_adjoint_toContinuousLinearMap_apply_le _).trans_eq (P.limitEmb.norm_map ξ)

/-- Step <1>7: one kernel on an eigenvector of the limit heat. -/
private theorem tendsto_smearingError_eigenvector {P : HeatLimit l K G 𝓗}
    {C : ∀ i, K i →L[ℂ] K i} {c : 𝓗 →L[ℂ] 𝓗} {N : ℝ} (hN : 0 ≤ N) (hC : ∀ i, ‖C i‖ ≤ N)
    (hw : P.HasWeakLimit C c) {f : ℝ → ℂ} (hf : Integrable f) {E : ℝ} {ξ : 𝓗}
    (hξ : P.limitHeat ξ = (Real.exp (-E) : ℂ) • ξ) :
    Tendsto (fun i ↦ smearingError P C c f i ξ) l (𝓝 0) := by
  set u : ∀ i, K i := fun i ↦
    ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ) with hu
  have hun (i : ι) : ‖u i‖ ≤ ‖ξ‖ := norm_adjoint_emb_limitEmb_le P i ξ
  obtain ⟨g, hg0, hg⟩ := exists_smearing_symbol f hf E
  set φ : ℂ → ℂ := fun z ↦ Set.IccExtend zero_le_one g z.re with hφdef
  have hφ : Continuous φ := g.continuous.Icc_extend'.comp Complex.continuous_re
  have hφ0 : φ 0 = 0 := (Set.IccExtend_of_mem _ _ ⟨le_rfl, zero_le_one⟩).trans hg0
  -- step <2>3
  have h1 : Tendsto (fun i ↦ P.emb i (smearedProbe (P.heat i) (C i) f (u i) -
      cfc φ (P.heat i) (C i (u i)))) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨T, hT⟩ := hf.exists_integral_indicator_compl_lt
      (ε := ε / (4 * (N * ‖ξ‖ + 1))) (by positivity)
    have hfn : 0 ≤ ∫ t, ‖f t‖ := by positivity
    set ε₁ := ε / (2 * (N * (∫ t, ‖f t‖) + 1)) with hε₁
    have hε₁0 : 0 < ε₁ := by positivity
    filter_upwards [eventually_norm_stripUnitary_sub_lt P hξ T hε₁0] with i hi
    have hfin : extendedTraceNorm (P.heat i) ≠ ⊤ := by
      rw [(extendedTraceNorm_eq_trace (P.heat i) (P.heat_nonneg i)).1]
      exact ENNReal.ofReal_ne_top
    have h := norm_smearedProbe_apply_sub_cfc_le (P.heat i) (P.heat_nonneg i) (P.heat_le_one i)
      (P.heat_injective i) hfin (C i) (hC i) hf E g hg (u i) hε₁0.le fun t ht ↦ (hi t ht).le
    rw [dist_zero_right, (P.emb i).norm_map]
    refine h.trans_lt ?_
    set τ := ∫ t, (Set.Icc (-T) T)ᶜ.indicator (fun t ↦ ‖f t‖) t
    have hτ : 0 ≤ τ := integral_nonneg fun t ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) t
    have e1 : N * ε₁ * (∫ t, ‖f t‖) < ε / 2 := by
      have : (N * (∫ t, ‖f t‖) + 1) * ε₁ = ε / 2 := by rw [hε₁]; field_simp
      linarith
    have e2 : 2 * N * ‖u i‖ * τ ≤ 2 * (N * ‖ξ‖) * τ := by
      rw [mul_assoc 2 N]
      gcongr
      exact hun i
    have e3 : (N * ‖ξ‖ + 1) * τ < ε / 4 := by
      have := (lt_div_iff₀ (by positivity)).mp hT
      linarith
    linarith
  -- steps <2>4 and <2>5
  set v : ι → G := fun i ↦ P.emb i (C i (u i)) with hv
  have hvn (i : ι) : ‖v i‖ ≤ N * ‖ξ‖ := by
    rw [hv, (P.emb i).norm_map]
    exact ((C i).le_of_opNorm_le (hC i) _).trans (mul_le_mul_of_nonneg_left (hun i) hN)
  set w : ι → 𝓗 := fun i ↦ ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap (v i)
  have hwn (i : ι) : ‖w i‖ ≤ N * ‖ξ‖ :=
    (P.limitEmb.norm_adjoint_toContinuousLinearMap_apply_le _).trans (hvn i)
  have h2 : Tendsto (fun i ↦ P.emb i (cfc φ (P.heat i) (C i (u i))) -
      P.limitEmb (cfc φ P.limitHeat (w i))) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [P.tendsto_cfc {g} isCompact_singleton (by rintro _ rfl; exact hg0)
      (ε / (N * ‖ξ‖ + 1)) (by positivity)] with i hi
    have h := (ContinuousLinearMap.le_of_opNorm_le _ (hi g rfl).le (v i)).trans
      (mul_le_mul_of_nonneg_left (hvn i) (by positivity))
    have hjj : ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (v i) = C i (u i) :=
      DFunLike.congr_fun (LinearIsometry.adjoint_comp_self (P.emb i)) _
    rw [dist_zero_right, ← hjj]
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  -- step <2>6
  have h3 : Tendsto (fun i ↦ P.limitEmb (cfc φ P.limitHeat (w i))) l
      (𝓝 (P.limitEmb (cfc φ P.limitHeat (c ξ)))) := by
    refine (P.limitEmb.continuous.tendsto _).comp (tendsto_cfc_apply_of_tendsto_inner
      P.limitHeat_nonneg P.limitHeat_le_one P.extendedTraceNorm_limitHeat_ne_top hφ hφ0 hwn
      fun η ↦ ?_)
    simp only [w, ContinuousLinearMap.adjoint_inner_right]
    exact hw ξ η
  -- step <2>7
  have h4 : smearedProbe P.limitHeat c f ξ = cfc φ P.limitHeat (c ξ) :=
    (smearedProbe_apply_eigenvector P.limitHeat P.limitHeat_nonneg P.limitHeat_le_one
      P.limitHeat_injective P.extendedTraceNorm_limitHeat_ne_top f hf E g hg).2 c ξ hξ
  have h5 := ((h1.add h2).add h3).sub_const (P.limitEmb (cfc φ P.limitHeat (c ξ)))
  simp only [zero_add, sub_self] at h5
  refine h5.congr fun i ↦ ?_
  rw [smearingError_apply, h4, map_sub]
  abel

/-- Step <1>8 <2>1: the uniform bound of the errors. -/
private theorem norm_smearingError_le {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗} {N : ℝ} (hC : ∀ i, ‖C i‖ ≤ N) (hc : ‖c‖ ≤ N) {f : ℝ → ℂ}
    (hf : Integrable f) (i : ι) (ξ : 𝓗) :
    ‖smearingError P C c f i ξ‖ ≤ 2 * N * (∫ t, ‖f t‖) * ‖ξ‖ := by
  have hN : 0 ≤ N := (norm_nonneg c).trans hc
  have hfn : 0 ≤ ∫ t, ‖f t‖ := by positivity
  have e1 := ((smearedProbe_apply (P.heat i) (P.heat_nonneg i) (P.heat_le_one i)
    (P.heat_injective i) (C i) f hf).2.2).trans (mul_le_mul_of_nonneg_left (hC i) hfn)
  have e2 := ((smearedProbe_apply P.limitHeat P.limitHeat_nonneg P.limitHeat_le_one
    P.limitHeat_injective c f hf).2.2).trans (mul_le_mul_of_nonneg_left hc hfn)
  rw [smearingError_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [(P.emb i).norm_map, P.limitEmb.norm_map]
  have e3 := (ContinuousLinearMap.le_of_opNorm_le _ e1
    (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ))).trans
      (mul_le_mul_of_nonneg_left (norm_adjoint_emb_limitEmb_le P i ξ) (by positivity))
  have e4 := ContinuousLinearMap.le_of_opNorm_le _ e2 ξ
  linarith

/-- Step <1>8: one kernel on every vector. -/
private theorem tendsto_smearingError {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗} {N : ℝ} (hC : ∀ i, ‖C i‖ ≤ N) (hc : ‖c‖ ≤ N) (hw : P.HasWeakLimit C c)
    {f : ℝ → ℂ} (hf : Integrable f) (ξ : 𝓗) :
    Tendsto (fun i ↦ smearingError P C c f i ξ) l (𝓝 0) := by
  have hN : 0 ≤ N := (norm_nonneg c).trans hc
  refine (dense_span_eigenvectors_of_extendedTraceNorm P.limitHeat P.limitHeat_nonneg
    P.limitHeat_le_one P.limitHeat_injective
    P.extendedTraceNorm_limitHeat_ne_top).tendsto_nhds_const_of_eventually_dist_le
    (K := 2 * N * ∫ t, ‖f t‖) (by positivity) (.of_forall fun i x x' ↦ ?_) (fun x hx ↦ ?_) ξ
  · rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_smearingError_le hC hc hf i _
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, -, hx⟩ := hx
      refine tendsto_smearingError_eigenvector hN hC hw hf (E := -Real.log y) ?_
      rw [neg_neg, Real.exp_log hy, hx]
    | zero => simp only [map_zero, tendsto_const_nhds]
    | add x y _ _ hx hy => simpa only [map_add, add_zero] using hx.add hy
    | smul a x _ hx => simpa only [map_smul, smul_zero] using hx.const_smul a

/-- Step <1>9: change of the kernel. -/
private theorem norm_smearedProbe_apply_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : H →L[ℂ] H} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) {C : H →L[ℂ] H} {N : ℝ} (hC : ‖C‖ ≤ N) {f f' : ℝ → ℂ}
    (hf : Integrable f) (hf' : Integrable f') {ξ : H} {r : ℝ} (hξ : ‖ξ‖ ≤ r) :
    ‖smearedProbe X C f ξ - smearedProbe X C f' ξ‖ ≤ N * r * ∫ t, ‖f t - f' t‖ := by
  have hN : 0 ≤ N := (norm_nonneg C).trans hC
  have hn : 0 ≤ ∫ t, ‖f t - f' t‖ := by positivity
  have h := ((smearedProbe X C f - smearedProbe X C f').le_of_opNorm_le
    ((norm_smearedProbe_sub_le X h0 h1 hinj C f f' hf hf').trans
      (mul_le_mul_of_nonneg_left hC hn)) ξ).trans
    (mul_le_mul_of_nonneg_left hξ (by positivity))
  rw [sub_apply] at h
  linarith

/-- Steps <1>10 and <1>11: for a totally bounded family of kernels the limit outputs are totally
bounded, and the outputs converge uniformly in the kernel. -/
private theorem totallyBounded_and_eventually {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗} {N : ℝ} (hC : ∀ i, ‖C i‖ ≤ N) (hc : ‖c‖ ≤ N) (hw : P.HasWeakLimit C c)
    {Θ : Type*} {f : Θ → ℝ → ℂ} (hf : ∀ θ, Integrable (f θ))
    (htb : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Θ, ∀ θ, ∃ σ ∈ S, ∫ t, ‖f θ t - f σ t‖ < ε) (ξ : 𝓗) :
    TotallyBounded (Set.range fun θ ↦ smearedProbe P.limitHeat c (f θ) ξ) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ, ‖smearingError P C c (f θ) i ξ‖ < ε := by
  have hN : 0 ≤ N := (norm_nonneg c).trans hc
  have hlim (θ σ : Θ) := norm_smearedProbe_apply_sub_le P.limitHeat_nonneg P.limitHeat_le_one
    P.limitHeat_injective hc (hf θ) (hf σ) (le_refl ‖ξ‖)
  constructor
  · refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
    obtain ⟨S, hS⟩ := htb (ε / (N * ‖ξ‖ + 1)) (by positivity)
    refine ⟨(fun σ ↦ smearedProbe P.limitHeat c (f σ) ξ) '' S, S.finite_toSet.image _, ?_⟩
    rintro _ ⟨θ, rfl⟩
    obtain ⟨σ, hσ, h⟩ := hS θ
    refine Set.mem_biUnion (Set.mem_image_of_mem _ hσ) ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have h' := (lt_div_iff₀ (by positivity)).mp h
    have hn : 0 ≤ ∫ t, ‖f θ t - f σ t‖ := by positivity
    linarith [hlim θ σ]
  · intro ε hε
    obtain ⟨S, hS⟩ := htb (ε / (4 * (N * ‖ξ‖ + 1))) (by positivity)
    have hev : ∀ᶠ i in l, ∀ σ ∈ S, ‖smearingError P C c (f σ) i ξ‖ < ε / 2 := by
      refine (Filter.eventually_all_finset S).mpr fun σ _ ↦ ?_
      simpa only [dist_zero_right] using
        Metric.tendsto_nhds.mp (tendsto_smearingError hC hc hw (hf σ) ξ) (ε / 2) (half_pos hε)
    filter_upwards [hev] with i hi θ
    obtain ⟨σ, hσ, h⟩ := hS θ
    have h' := (lt_div_iff₀ (by positivity)).mp h
    have hn : 0 ≤ ∫ t, ‖f θ t - f σ t‖ := by positivity
    have e1 := norm_smearedProbe_apply_sub_le (P.heat_nonneg i) (P.heat_le_one i)
      (P.heat_injective i) (hC i) (hf θ) (hf σ) (norm_adjoint_emb_limitEmb_le P i ξ)
    have e2 := hlim θ σ
    rw [← (P.emb i).norm_map, map_sub] at e1
    rw [← P.limitEmb.norm_map, map_sub] at e2
    have hsplit : smearingError P C c (f θ) i ξ =
        smearingError P C c (f σ) i ξ +
          (P.emb i (smearedProbe (P.heat i) (C i) (f θ)
              (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ))) -
            P.emb i (smearedProbe (P.heat i) (C i) (f σ)
              (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ)))) -
          (P.limitEmb (smearedProbe P.limitHeat c (f θ) ξ) -
            P.limitEmb (smearedProbe P.limitHeat c (f σ) ξ)) := by
      rw [smearingError_apply, smearingError_apply]
      abel
    rw [hsplit]
    have e3 := hi σ hσ
    refine (norm_sub_le _ _).trans_lt ((add_le_add_left (norm_add_le _ _) _).trans_lt ?_)
    linarith

/-- A bounded family of probes on a heat limit along any filter, with weak physical limit `b`,
smeared in time against a family of integrable functions that is totally bounded in the `L¹`
distance, converges in full output to the smearings of `b`, uniformly over the family.
`module: smeared-convergence.convergence` -/
theorem HeatLimit.fullOutput_smearedProbe (P : HeatLimit l K G 𝓗) (B : ∀ i, K i →L[ℂ] K i)
    (hB : ∃ M : ℝ, ∀ i, ‖B i‖ ≤ M) (b : 𝓗 →L[ℂ] 𝓗) (hw : P.HasWeakLimit B b) {Θ : Type*}
    (f : Θ → ℝ → ℂ) (hf : ∀ θ, Integrable (f θ))
    (htb : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Θ, ∀ θ, ∃ σ ∈ S, ∫ t, ‖f θ t - f σ t‖ < ε) :
    P.FullOutput (fun θ i ↦ smearedProbe (P.heat i) (B i) (f θ))
      (fun θ ↦ smearedProbe P.limitHeat b (f θ)) := by
  obtain ⟨M, hM⟩ := hB
  set N := max M ‖b‖
  have hBN (i : ι) : ‖B i‖ ≤ N := (hM i).trans (le_max_left _ _)
  have hbN : ‖b‖ ≤ N := le_max_right _ _
  have hN : 0 ≤ N := (norm_nonneg b).trans hbN
  have hf' (θ : Θ) : Integrable fun t ↦ starRingEnd ℂ (f θ t) :=
    (RCLike.conjLIE (K := ℂ)).integrable_comp_iff.mpr (hf θ)
  have h1 := totallyBounded_and_eventually hBN hbN hw hf htb
  have h2 := totallyBounded_and_eventually (P := P)
    (fun i ↦ (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (B i)).trans_le (hBN i))
    ((LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint b).trans_le hbN)
    (hasWeakLimit_adjoint hw) hf' (by simpa only [← map_sub, RCLike.norm_conj] using htb)
  have hadj (θ : Θ) := adjoint_smearedProbe P.limitHeat P.limitHeat_nonneg P.limitHeat_le_one
    P.limitHeat_injective b (f θ) (hf θ)
  have hadj' (θ : Θ) (i : ι) := adjoint_smearedProbe (P.heat i) (P.heat_nonneg i)
    (P.heat_le_one i) (P.heat_injective i) (B i) (f θ) (hf θ)
  refine ⟨?_, fun ξ ↦ (h1 ξ).1, fun ξ ↦ ?_, fun ξ ↦ (h1 ξ).2, fun ξ ↦ ?_⟩
  · -- step <1>13
    obtain ⟨S, hS⟩ := htb 1 one_pos
    have hL (θ : Θ) : ∫ t, ‖f θ t‖ ≤ 1 + ∑ σ ∈ S, ∫ t, ‖f σ t‖ := by
      obtain ⟨σ, hσ, h⟩ := hS θ
      have e1 : ∫ t, ‖f θ t‖ ≤ (∫ t, ‖f θ t - f σ t‖) + ∫ t, ‖f σ t‖ := by
        have hd : Integrable fun t ↦ ‖f θ t - f σ t‖ := ((hf θ).sub (hf σ)).norm
        rw [← integral_add hd (hf σ).norm]
        exact integral_mono (hf θ).norm (hd.add (hf σ).norm) fun t ↦ norm_le_norm_sub_add _ _
      have e2 := Finset.single_le_sum (f := fun σ ↦ ∫ t, ‖f σ t‖)
        (fun σ _ ↦ integral_nonneg fun t ↦ norm_nonneg (f σ t)) hσ
      linarith
    have hL0 : 0 ≤ 1 + ∑ σ ∈ S, ∫ t, ‖f σ t‖ :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun σ _ ↦ integral_nonneg fun t ↦ norm_nonneg _)
    refine ⟨(1 + ∑ σ ∈ S, ∫ t, ‖f σ t‖) * N, fun θ i ↦ ?_, fun θ ↦ ?_⟩
    · exact (smearedProbe_apply (P.heat i) (P.heat_nonneg i) (P.heat_le_one i)
        (P.heat_injective i) (B i) _ (hf θ)).2.2.trans
          (mul_le_mul (hL θ) (hBN i) (norm_nonneg _) hL0)
    · exact (smearedProbe_apply P.limitHeat P.limitHeat_nonneg P.limitHeat_le_one
        P.limitHeat_injective b _ (hf θ)).2.2.trans
          (mul_le_mul (hL θ) hbN (norm_nonneg _) hL0)
  · simp only [hadj]
    exact (h2 ξ).1
  · simp only [hadj, hadj']
    exact (h2 ξ).2

end CftAnyons
