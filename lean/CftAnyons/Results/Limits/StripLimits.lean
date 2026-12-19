/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripSystem
public import CftAnyons.Results.Limits.StripGeneratorCalculus
public import CftAnyons.Results.Limits.StripTransfer

/-! # Limit strips and their generator domains -/

@[expose] public section

open Filter Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace CftAnyons.StripSystem

variable {ι : Type*} {l : Filter ι} {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {κ : Type*} [Zero κ] {R : ℕ}

variable [l.NeBot] (M : StripSystem l H 𝓗 κ R)

private theorem limit_bounds (p : κ) : 0 ≤ M.X p ∧ M.X p ≤ 1 :=
  M.S.limit_nonneg_le_one _ (M.T_nonneg · p) (M.T_le_one · p) _ (M.tendsto_T p)

private theorem tendsto_power_apply (p : κ) (h : ℝ) (hh : 0 < h)
    (y : ∀ i, H i) (y₀ : 𝓗) (hy : Tendsto (fun i ↦ M.S.J i (y i)) l (𝓝 y₀)) :
    Tendsto (fun i ↦ M.S.J i ((M.T i p ^ h) (y i))) l (𝓝 ((M.X p ^ h) y₀)) := by
  simpa only [← CFC.rpow_eq_cfc_real (M.T_nonneg _ p), ← CFC.rpow_eq_cfc_real (M.limit_bounds p).1]
    using M.S.tendsto_cfc_real_apply _ (M.T_nonneg · p) (M.T_le_one · p) _
      (M.tendsto_T p) y y₀ hy (fun u ↦ u ^ h) (Real.continuous_rpow_const hh.le).continuousOn

omit [l.NeBot] in
private theorem norm_rpow_le_one {Q : 𝓗 →L[ℂ] 𝓗} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    {h : ℝ} (hh : 0 < h) : ‖Q ^ h‖ ≤ 1 := by
  rw [CFC.rpow_eq_cfc_real h0]
  apply norm_cfc_le zero_le_one
  intro u hu
  obtain ⟨hu0, hu1⟩ := StripGeneratorCalculus.spectrum_subset h0 h1 hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0 _)]
  exact Real.rpow_le_one hu0 hu1 hh.le

omit [l.NeBot] in
private theorem rpow_apply_eq_zero {Q : 𝓗 →L[ℂ] 𝓗} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    {x : 𝓗} (hx : Q x = 0) {h : ℝ} (hh : 0 < h) : (Q ^ h) x = 0 := by
  have hsa := IsSelfAdjoint.of_nonneg h0
  have hb (δ : ℝ) (hδ : 0 < δ) : ‖(Q ^ h) x‖ ≤ δ ^ h * ‖x‖ := by
    let g : ℝ → ℝ := fun u ↦ δ ^ h + δ⁻¹ * u
    have hg : Continuous g := by unfold g; fun_prop
    have he : cfc g Q x = (δ ^ h : ℝ) • x := by
      have hmul := cfc_const_mul (δ⁻¹) (id : ℝ → ℝ) Q continuous_id.continuousOn
      rw [show g = fun u ↦ δ ^ h + δ⁻¹ * id u from rfl, cfc_add _ _ _ (by fun_prop)
        (by fun_prop), hmul, cfc_id ℝ Q hsa, cfc_const (δ ^ h) Q hsa, add_apply, smul_apply,
        hx, smul_zero, add_zero, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    rw [CFC.rpow_eq_cfc_real h0]
    refine (norm_cfc_apply_le_of_abs_le hsa (Real.continuous_rpow_const hh.le).continuousOn
      hg.continuousOn ?_ x).trans ?_
    · intro u hu
      obtain ⟨hu0, hu1⟩ := StripGeneratorCalculus.spectrum_subset h0 h1 hu
      have hn : 0 ≤ δ⁻¹ * u := mul_nonneg (inv_nonneg.mpr hδ.le) hu0
      rw [abs_of_nonneg (Real.rpow_nonneg hu0 _), abs_of_nonneg (add_nonneg
        (Real.rpow_nonneg hδ.le _) hn)]
      rcases le_total u δ with hud | hdu
      · exact (Real.rpow_le_rpow hu0 hud hh.le).trans (le_add_of_nonneg_right hn)
      · refine (Real.rpow_le_one hu0 hu1 hh.le).trans ?_
        have hle := mul_le_mul_of_nonneg_left hdu (inv_nonneg.mpr hδ.le)
        rw [inv_mul_cancel₀ hδ.ne'] at hle
        exact hle.trans (le_add_of_nonneg_left (Real.rpow_nonneg hδ.le _))
    · rw [he, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
  have ht : Tendsto (fun δ : ℝ ↦ δ ^ h * ‖x‖) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hh.ne'] using
      (((Real.continuous_rpow_const hh.le).tendsto 0).mul_const ‖x‖).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (eventually_mem_nhdsWithin.mono hb))

omit [l.NeBot] in
private theorem injective_of_dense_rpow_tendsto {Q : 𝓗 →L[ℂ] 𝓗} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    {D : Set 𝓗} (hD : Dense D)
    (ht : ∀ x ∈ D, Tendsto (fun h : ℝ ↦ (Q ^ h) x) (𝓝[>] 0) (𝓝 x)) :
    Function.Injective Q := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hxlim : Tendsto (fun h : ℝ ↦ (Q ^ h) x - x) (𝓝[>] 0) (𝓝 0) := by
    refine hD.tendsto_nhds_const_of_eventually_dist_le (K := 2)
      (f := fun (h : ℝ) z ↦ (Q ^ h) z - z) (by norm_num) ?_
      (fun z hz ↦ by simpa using (ht z hz).sub_const z) x
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh u v
    have hone : ‖(1 : 𝓗 →L[ℂ] 𝓗)‖ ≤ 1 := norm_id_le
    have hn : ‖Q ^ h - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [norm_rpow_le_one h0 h1 hh])
    have hb := ((Q ^ h - 1).le_opNorm (u - v)).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    simpa only [dist_eq_norm, map_sub, sub_apply, one_apply_eq_self] using hb
  have hxlim' : Tendsto (fun h : ℝ ↦ (Q ^ h) x) (𝓝[>] 0) (𝓝 x) := by
    simpa using hxlim.add_const x
  exact tendsto_nhds_unique hxlim' (tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun h hh ↦ (rpow_apply_eq_zero h0 h1 hx hh).symm))

private theorem reference_injective : Function.Injective (M.X 0) := by
  obtain ⟨h0, h1⟩ := M.limit_bounds 0
  refine injective_of_dense_rpow_tendsto h0 h1 M.dense_N fun x hx ↦ ?_
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨h₀, hh₀, hb⟩ := M.norm_sq_sub_le x hx (ε ^ 2 / 4) (by positivity)
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 h₀ :=
    eventually_mem_nhdsWithin.and ((gt_mem_nhds hh₀).filter_mono nhdsWithin_le_nhds)
  filter_upwards [he] with h hh
  have hc := M.tendsto_power_apply 0 h hh.1 (fun i ↦ M.S.Λ i x) x (M.S.tendsto_J_Λ x)
  have hinner : Tendsto (fun i ↦ (⟪M.S.Λ i x, (M.T i 0 ^ h) (M.S.Λ i x)⟫_ℂ).re) l
      (𝓝 (⟪x, (M.X 0 ^ h) x⟫_ℂ).re) := by
    simpa only [Function.comp_def, ← M.S.inner_Λ_left] using
      (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner hc)
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hinner (hb h hh)
  have hn : ‖(M.X 0 ^ h) x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using (M.X 0 ^ h).le_of_opNorm_le (norm_rpow_le_one h0 h1 hh.1) x
  rw [dist_eq_norm]
  have hsq := @norm_sub_sq ℂ _ _ _ _ ((M.X 0 ^ h) x) x
  rw [inner_re_symm] at hsq
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  have hnorm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  change ‖x‖ ^ 2 - ε ^ 2 / 4 ≤ RCLike.re ⟪x, (M.X 0 ^ h) x⟫_ℂ at hle
  nlinarith only [hsq, hle, hnorm, sq_pos_of_pos hε]

/-- Heat lifts lie in the stage smooth domains, and their generator powers converge.
`module: strip-limits.heat_lifts` -/
theorem tendsto_heat_lift (τ : ℝ) (hτ : 0 < τ) (ξ : 𝓗) (s : ℕ) :
    (∀ i, (M.T i 0 ^ τ) (M.S.Λ i ξ) ∈ smoothDomain (M.T i 0)) ∧
    ∃ (y : ∀ i, H i) (y₀ : 𝓗),
      (∀ i, ((M.T i 0 ^ τ) (M.S.Λ i ξ), y i) ∈ (generatorPower (M.T i 0) s).graph) ∧
      ((M.X 0 ^ τ) ξ, y₀) ∈ (generatorPower (M.X 0) s).graph ∧
      Tendsto (fun i ↦ M.S.J i (y i)) l (𝓝 y₀) := by
  obtain ⟨h0, h1⟩ := M.limit_bounds 0
  have hStage i := powerDomain_core (M.T i 0) (M.T_nonneg i 0) (M.T_le_one i 0)
    (M.T_injective i 0) s τ hτ
  have hLimit := powerDomain_core (M.X 0) h0 h1 M.reference_injective s τ hτ
  refine ⟨fun i ↦ (hStage i).1 ⟨M.S.Λ i ξ, rfl⟩, _, _,
    fun i ↦ (hStage i).2.1 (M.S.Λ i ξ), hLimit.2.1 ξ, ?_⟩
  exact M.S.tendsto_cfc_real_apply _ (M.T_nonneg · 0) (M.T_le_one · 0) _ (M.tendsto_T 0)
    _ _ (M.S.tendsto_J_Λ ξ) _ (StripGeneratorCalculus.continuousOn_power_heat s hτ)

private theorem heat_difference_le (p : κ) (τ : ℝ) (hτ : 0 < τ) (ξ : 𝓗) (h : ℝ) (hh : 0 < h)
    {y : 𝓗} (hy : ((M.X 0 ^ τ) ξ, y) ∈ (generatorPower (M.X 0) 1).graph) :
    ‖(M.X 0 ^ τ) ξ - (M.X p ^ h) ((M.X 0 ^ τ) ξ)‖ ≤ h * (M.c 0 p * ‖y‖) := by
  obtain ⟨hsmooth, v, v₀, hgraph, hgraph₀, hv⟩ := M.tendsto_heat_lift τ hτ ξ 1
  have he : v₀ = y := (generatorPower (M.X 0) 1).mem_graph_snd_inj hgraph₀ hy rfl
  subst v₀
  let z i : smoothDomain (M.T i 0) := ⟨_, hsmooth i⟩
  have hzi : Tendsto (fun i ↦ M.S.J i (z i : H i)) l (𝓝 ((M.X 0 ^ τ) ξ)) :=
    M.tendsto_power_apply 0 τ hτ _ _ (M.S.tendsto_J_Λ ξ)
  have hzp := M.tendsto_power_apply p h hh _ _ hzi
  have hright : Tendsto (fun i ↦ h * (M.c 0 p * ‖v i‖)) l (𝓝 (h * (M.c 0 p * ‖y‖))) := by
    simpa only [LinearIsometry.norm_map] using (hv.norm.const_mul (M.c 0 p)).const_mul h
  refine le_of_tendsto_of_tendsto' ((hzi.sub hzp).norm) hright fun i ↦ ?_
  obtain ⟨hp, hep⟩ := M.gen_spec i p (z i)
  obtain ⟨hzero, hezero⟩ := M.gen_spec i 0 (z i)
  have hLi := (stripGenerator_isSelfAdjoint _ (M.T_nonneg i 0) (M.T_le_one i 0)
    (M.T_injective i 0)).1
  obtain ⟨_, hv'⟩ := (mem_graph_generatorPower_one hLi).mp (hgraph i)
  have hbound := M.norm_comm_le i p 0 (Nat.zero_le R) (z i)
  change ‖(M.gen i p (z i) : H i)‖ ≤
    M.c 0 p * ‖(z i : H i) + (M.gen i 0 (z i) : H i)‖ at hbound
  rw [hep, hezero, ← hv'] at hbound
  have hdiff := (stripGenerator_difference _ (M.T_nonneg i p) (M.T_le_one i p)
    (M.T_injective i p) h hh).1 ⟨z i, hp⟩
  rw [← map_sub, LinearIsometry.norm_map]
  exact hdiff.trans (mul_le_mul_of_nonneg_left hbound hh.le)

private theorem limit_injective (p : κ) : Function.Injective (M.X p) := by
  obtain ⟨hp0, hp1⟩ := M.limit_bounds p
  obtain ⟨h00, h01⟩ := M.limit_bounds 0
  have hcore := powerDomain_core _ h00 h01 M.reference_injective 0 1 zero_lt_one
  have hD : DenseRange (⇑(M.X 0 ^ (1 : ℝ))) := by
    refine Metric.denseRange_iff.mpr fun w ε hε ↦ ?_
    obtain ⟨v, v', hv, hv'⟩ := hcore.2.2.1 w ε hε
    refine ⟨v, ?_⟩
    simpa [hv, dist_eq_norm, norm_sub_rev] using hv'
  refine injective_of_dense_rpow_tendsto hp0 hp1 hD ?_
  rintro _ ⟨ξ, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, ((M.X 0 ^ (1 : ℝ)) ξ, y) ∈ (generatorPower (M.X 0) 1).graph :=
    ⟨_, (powerDomain_core _ h00 h01 M.reference_injective 1 1 zero_lt_one).2.1 ξ⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (g := fun h : ℝ ↦ h * (M.c 0 p * ‖y‖)) ?_
  · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
    rw [norm_sub_rev]
    exact M.heat_difference_le p 1 zero_lt_one ξ h hh hy
  · have hc : Continuous (fun h : ℝ ↦ h * (M.c 0 p * ‖y‖)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem difference_le_of_graph (p : κ) {x y : 𝓗}
    (hxy : (x, y) ∈ (generatorPower (M.X 0) 1).graph) (h : ℝ) (hh : 0 < h) :
    ‖x - (M.X p ^ h) x‖ ≤ h * (M.c 0 p * ‖y‖) := by
  obtain ⟨h0, h1⟩ := M.limit_bounds 0
  have hinj := M.reference_injective
  have hL := (stripGenerator_isSelfAdjoint _ h0 h1 hinj).1
  rw [generatorPower_graph hL, pow_one] at hxy
  obtain ⟨w, hw⟩ := hxy
  have hx : logResolvent (M.X 0) y = x := by
    obtain ⟨hx, rfl⟩ := Prod.mk.inj hw
    exact hx
  let D := {v : 𝓗 | ∃ ξ, (M.X 0 ^ (1 : ℝ)) ξ = logResolvent (M.X 0) v}
  have hd : Dense D := by
    refine Metric.dense_iff.mpr fun v ε hε ↦ ?_
    obtain ⟨ξ, v', he, hv'⟩ := (powerDomain_core _ h0 h1 hinj 1 1 zero_lt_one).2.2.1 v ε hε
    exact ⟨v', by simpa [dist_eq_norm, norm_sub_rev] using hv',
      ⟨ξ, by simpa only [pow_one] using he⟩⟩
  let L := logResolvent (M.X 0)
  rw [← hx]
  have hc : IsClosed {v : 𝓗 | ‖L v - (M.X p ^ h) (L v)‖ ≤ h * (M.c 0 p * ‖v‖)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine hc.closure_subset_iff.mpr ?_ (hd y)
  rintro v ⟨ξ, (he : _ = L v)⟩
  have hg : ((M.X 0 ^ (1 : ℝ)) ξ, v) ∈ (generatorPower (M.X 0) 1).graph := by
    rw [generatorPower_graph hL, pow_one]
    exact ⟨v, Prod.ext he.symm rfl⟩
  simpa only [mem_ofPred_eq, ← he] using M.heat_difference_le p 1 zero_lt_one ξ h hh hg

/-- Limit strips are injective positive contractions. The first power domain of the reference
strip controls the domain and norm of every limit generator. `module: strip-limits.kernels` -/
theorem injective_limit (p : κ) : Function.Injective (M.X p) ∧ 0 ≤ M.X p ∧ M.X p ≤ 1 ∧
    powerDomain (M.X 0) 1 ≤ (stripGenerator (M.X p)).domain ∧
    ∀ x y (hx : x ∈ (stripGenerator (M.X p)).domain),
      (x, y) ∈ (generatorPower (M.X 0) 1).graph →
        ‖stripGenerator (M.X p) ⟨x, hx⟩‖ ≤ M.c 0 p * ‖y‖ := by
  obtain ⟨hp0, hp1⟩ := M.limit_bounds p
  have hi := M.limit_injective p
  have hdomain (x y : 𝓗) (hxy : (x, y) ∈ (generatorPower (M.X 0) 1).graph) :=
    mem_domain_stripGenerator_of_bound _ hp0 hp1 hi x (M.c 0 p * ‖y‖)
      (eventually_mem_nhdsWithin.mono fun h hh ↦ M.difference_le_of_graph p hxy h hh).frequently
  refine ⟨hi, hp0, hp1, ?_, ?_⟩
  · intro x hx
    let z : (generatorPower (M.X 0) 1).domain := ⟨x, by simpa using hx⟩
    exact (hdomain x _ ((generatorPower (M.X 0) 1).mem_graph z)).choose
  · intro x y hx hxy
    exact (hdomain x y hxy).choose_spec

/-- Positive powers and strip unitaries converge strongly. The convergence of the unitaries is
uniform over compact time intervals. `module: strip-limits.strips` -/
theorem tendsto_strips :
    (∀ p, ∀ h : ℝ, 0 < h → ∀ ξ,
      Tendsto (fun i ↦ M.S.J i ((M.T i p ^ h) (M.S.Λ i ξ))) l (𝓝 ((M.X p ^ h) ξ))) ∧
    ∀ p (a b : ℝ) ξ, ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Set.Icc a b,
      ‖M.S.J i (stripUnitary (M.T i p) t (M.S.Λ i ξ)) - stripUnitary (M.X p) t ξ‖ < ε :=
  ⟨fun p h hh ξ ↦ M.tendsto_power_apply p h hh _ _ (M.S.tendsto_J_Λ ξ),
    fun p a b ξ ↦ M.S.tendsto_stripUnitary_apply _ (M.T_nonneg · p) (M.T_le_one · p)
      (M.T_injective · p) _ (M.limit_injective p) (M.tendsto_T p) _ _ (M.S.tendsto_J_Λ ξ) a b⟩

end CftAnyons.StripSystem
