/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.StripWords
public import CftAnyons.ForMathlib.InnerProductRange

/-! # Power-domain and iterated commutator bounds for limit strip generators -/

@[expose] public section

open Filter Finset Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace CftAnyons.StripSystem

variable {ι : Type*} {l : Filter ι} [l.NeBot] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {κ : Type*} [Zero κ] {R : ℕ} (M : StripSystem l H 𝓗 κ R)

private theorem power_graph_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} (hi : Function.Injective (logResolvent X))
    {s : ℕ} {x w : E} :
    (x, w) ∈ (generatorPower X s).graph ↔ (logResolvent X ^ s) w = x := by
  rw [generatorPower_graph hi]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨he, rfl⟩ := Prod.mk.inj hv
    exact he
  · intro h
    exact ⟨w, Prod.ext h rfl⟩

omit [l.NeBot] in
private theorem stage_resolvent (i : ι) :
    Function.Injective (logResolvent (M.T i 0)) ∧ 0 ≤ logResolvent (M.T i 0) :=
  let h := StripGeneratorCalculus.resolvent_properties
    (M.T_nonneg i 0) (M.T_le_one i 0) (M.T_injective i 0)
  ⟨h.1, h.2.1⟩

private theorem limit_resolvent :
    Function.Injective (logResolvent (M.X 0)) ∧ 0 ≤ logResolvent (M.X 0) :=
  let ⟨hi, h0, h1, _⟩ := M.injective_limit 0
  let h := StripGeneratorCalculus.resolvent_properties h0 h1 hi
  ⟨h.1, h.2.1⟩

private theorem heat_approx (s : ℕ) (w : 𝓗) (ε : ℝ) (hε : 0 < ε) :
    ∃ ξ v, (M.X 0 ^ (1 : ℝ)) ξ = (logResolvent (M.X 0) ^ s) v ∧ ‖v - w‖ < ε :=
  let ⟨hi, h0, h1, _⟩ := M.injective_limit 0
  (powerDomain_core (M.X 0) h0 h1 hi s 1 zero_lt_one).2.2.1 w ε hε

omit [CompleteSpace 𝓗] in
private theorem injective_pow {Q : 𝓗 →L[ℂ] 𝓗} (hi : Function.Injective Q) (s : ℕ) :
    Function.Injective (⇑(Q ^ s)) := by
  induction s with
  | zero =>
    rw [pow_zero]
    exact fun _ _ h ↦ h
  | succ s ih => rw [pow_succ]; exact ih.comp hi

private theorem dense_heat_power (s : ℕ) :
    Dense {v | ∃ ξ, (M.X 0 ^ (1 : ℝ)) ξ = (logResolvent (M.X 0) ^ s) v} := by
  refine Metric.dense_iff.mpr fun w ε hε ↦ ?_
  obtain ⟨ξ, z, hz, hn⟩ := M.heat_approx s w ε hε
  exact ⟨z, by simpa only [Metric.mem_ball, dist_eq_norm] using hn, ⟨ξ, hz⟩⟩

private theorem tendsto_generator (hR : 1 ≤ R) (p : κ) (x v a : ∀ i, H i) (x₀ a₀ : 𝓗)
    (hv : ∀ i, (x i, v i) ∈ (generatorPower (M.T i 0) 2).graph)
    (hx : Tendsto (fun i ↦ M.S.J i (x i)) l (𝓝 x₀))
    (hbound : ∃ C : ℝ, ∀ᶠ i in l, ‖v i‖ ≤ C)
    (hg : ∀ i, (x i, a i) ∈ (stripGenerator (M.T i p)).graph)
    (hg₀ : (x₀, a₀) ∈ (stripGenerator (M.X p)).graph) :
    Tendsto (fun i ↦ M.S.J i (a i)) l (𝓝 a₀) := by
  obtain ⟨z, y, hz, hy, hzg, hyg, hlim⟩ :=
    M.tendsto_word 1 hR (fun _ ↦ p) x v x₀ hv hx hbound
  have hstage (i : ι) : z i 0 = a i := by
    have h := hzg i 0
    change (z i (Fin.last 1), z i 0) ∈ (stripGenerator (M.T i p)).graph at h
    rw [hz] at h
    exact (stripGenerator (M.T i p)).mem_graph_snd_inj h (hg i) rfl
  have hlimit : y 0 = a₀ := by
    have h := hyg 0
    change (y (Fin.last 1), y 0) ∈ (stripGenerator (M.X p)).graph at h
    rw [hy] at h
    exact (stripGenerator (M.X p)).mem_graph_snd_inj h hg₀ rfl
  simpa only [hstage, hlimit] using hlim

private theorem cfc_resolvent_pow {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (h0 : 0 ≤ T) (h1 : T ≤ 1) (s : ℕ) :
    cfc (fun t : ℝ ↦ (if t = 0 then 0 else (1 - Real.log t)⁻¹) ^ s) T =
      logResolvent T ^ s :=
  cfc_pow _ _ _ (StripGeneratorCalculus.continuousOn_resolvent.mono
    (StripGeneratorCalculus.spectrum_subset h0 h1))

private theorem tendsto_resolvent_pow (s : ℕ) (u : 𝓗) :
    Tendsto (fun i ↦ M.S.J i ((logResolvent (M.T i 0) ^ s) (M.S.Λ i u))) l
      (𝓝 ((logResolvent (M.X 0) ^ s) u)) := by
  let f : ℝ → ℝ := fun t ↦ if t = 0 then 0 else (1 - Real.log t)⁻¹
  have hf := StripGeneratorCalculus.continuousOn_resolvent
  obtain ⟨_, h0, h1, _⟩ := M.injective_limit 0
  simpa only [f, cfc_resolvent_pow _ (M.T_nonneg _ 0) (M.T_le_one _ 0),
    cfc_resolvent_pow _ h0 h1]
    using M.S.tendsto_cfc_real_apply _ (M.T_nonneg · 0) (M.T_le_one · 0) _
      (M.tendsto_T 0) _ _ (M.S.tendsto_J_Λ u) (fun t ↦ f t ^ s) (hf.pow s)

private noncomputable def limitGenQ (p : κ) : 𝓗 →L[ℂ] 𝓗 := by
  let Q := logResolvent (M.X 0)
  let A := stripGenerator (M.X p)
  let f := A.toFun.comp (Q.toLinearMap.codRestrict A.domain
    (fun u ↦ (M.injective_limit p).2.2.2.1 (mem_powerDomain.mpr ⟨u, by simp [Q]⟩)))
  refine f.mkContinuous (M.c 0 p) fun u ↦ ?_
  exact (M.injective_limit p).2.2.2.2 _ _ _
    ((power_graph_iff M.limit_resolvent.1).2 (by simp [Q]))

private theorem limitGenQ_graph (p : κ) (u : 𝓗) :
    (logResolvent (M.X 0) u, M.limitGenQ p u) ∈ (stripGenerator (M.X p)).graph :=
  (stripGenerator (M.X p)).mem_graph ⟨logResolvent (M.X 0) u,
    (M.injective_limit p).2.2.2.1 (mem_powerDomain.mpr ⟨u, by simp⟩)⟩

private noncomputable def powerBound (p : κ) (s : ℕ) : ℝ :=
  ∑ r ∈ range (s + 1), (s.choose r : ℝ) * M.c r p

-- Move the bounded inverse power to the test argument before taking the limit.
private theorem heat_inner_bound (hR : 1 ≤ R) (p : κ) (s : ℕ) (hs : s ≤ R)
    (ξ u v a : 𝓗) (hv : ((M.X 0 ^ (1 : ℝ)) ξ, v) ∈ (generatorPower (M.X 0) (s + 1)).graph)
    (ha : ((M.X 0 ^ (1 : ℝ)) ξ, a) ∈ (stripGenerator (M.X p)).graph) :
    ‖⟪a, u⟫_ℂ‖ ≤ (M.powerBound p s * ‖v‖) * ‖(logResolvent (M.X 0) ^ s) u‖ := by
  let x (i : ι) := (M.T i 0 ^ (1 : ℝ)) (M.S.Λ i ξ)
  obtain ⟨_, vᵢ, v₀, hvi, hv₀, hvl⟩ := M.tendsto_heat_lift 1 zero_lt_one ξ (s + 1)
  have he := (generatorPower (M.X 0) (s + 1)).mem_graph_snd_inj hv₀ hv rfl
  subst v₀
  choose aᵢ wᵢ hai hwi hbn using fun i ↦ M.norm_pow_generator_le i p s hs (hvi i)
  obtain ⟨_, v₂, v₂₀, hv₂, _, hlim₂⟩ := M.tendsto_heat_lift 1 zero_lt_one ξ 2
  obtain ⟨_, v₀ᵢ, v₀₀, hv₀ᵢ, hv₀₀, hlim₀⟩ := M.tendsto_heat_lift 1 zero_lt_one ξ 0
  have hx : Tendsto (fun i ↦ M.S.J i (x i)) l (𝓝 ((M.X 0 ^ (1 : ℝ)) ξ)) := by
    have stage (i : ι) : v₀ᵢ i = x i := by
      simpa only [pow_zero, one_apply_eq_self] using
        (power_graph_iff (M.stage_resolvent i).1).1 (hv₀ᵢ i)
    have lim : v₀₀ = (M.X 0 ^ (1 : ℝ)) ξ := by
      simpa only [pow_zero, one_apply_eq_self] using
        (power_graph_iff M.limit_resolvent.1).1 hv₀₀
    simpa only [stage, lim] using hlim₀
  have hb : ∃ C : ℝ, ∀ᶠ i in l, ‖v₂ i‖ ≤ C :=
    ⟨‖v₂₀‖ + 1, (hlim₂.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono
      fun i hi ↦ by simpa only [LinearIsometry.norm_map] using hi.le⟩
  have hal := M.tendsto_generator hR p x v₂ aᵢ _ a hv₂ hx hb hai ha
  have hinner := (hal.inner (𝕜 := ℂ) (M.S.tendsto_J_Λ u)).norm
  have hQ := (M.tendsto_resolvent_pow s u).norm
  refine le_of_tendsto_of_tendsto' hinner
    ((tendsto_const_nhds.mul hvl.norm).mul hQ) fun i ↦ ?_
  rw [LinearIsometry.inner_map_map, LinearIsometry.norm_map, LinearIsometry.norm_map]
  have hw := (power_graph_iff (M.stage_resolvent i).1).1 (hwi i)
  rw [← hw]
  have hsym : ⟪(logResolvent (M.T i 0) ^ s) (wᵢ i), M.S.Λ i u⟫_ℂ =
      ⟪wᵢ i, (logResolvent (M.T i 0) ^ s) (M.S.Λ i u)⟫_ℂ :=
    ((IsSelfAdjoint.of_nonneg (M.stage_resolvent i).2).pow s).isSymmetric _ _
  rw [hsym]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbn i) (norm_nonneg _))

/-- The limit generator maps the next power domain into the given power domain with the
binomial commutator bound. `module: strip-commutators.powers` -/
theorem norm_pow_limitGenerator_le (hR : 1 ≤ R) (p : κ) (s : ℕ) (hs : s ≤ R)
    {x v : 𝓗} (hx : (x, v) ∈ (generatorPower (M.X 0) (s + 1)).graph) :
    ∃ a w, (x, a) ∈ (stripGenerator (M.X p)).graph ∧
      (a, w) ∈ (generatorPower (M.X 0) s).graph ∧
      ‖w‖ ≤ (∑ r ∈ range (s + 1), (s.choose r : ℝ) * M.c r p) * ‖v‖ := by
  let Q := logResolvent (M.X 0)
  let A := M.limitGenQ p ∘L Q ^ s
  have hg (u : 𝓗) : ((Q ^ (s + 1)) u, A u) ∈ (stripGenerator (M.X p)).graph := by
    simpa only [A, comp_apply, pow_succ', mul_apply_eq_comp] using M.limitGenQ_graph p ((Q ^ s) u)
  have hv := (power_graph_iff M.limit_resolvent.1).1 hx
  have hbound (u : 𝓗) : ‖⟪A v, u⟫_ℂ‖ ≤
      (M.powerBound p s * ‖v‖) * ‖(Q ^ s) u‖ := by
    have hc : IsClosed {z | ‖⟪A z, u⟫_ℂ‖ ≤
        (M.powerBound p s * ‖z‖) * ‖(Q ^ s) u‖} := isClosed_le (by fun_prop) (by fun_prop)
    refine hc.closure_subset_iff.mpr ?_ (M.dense_heat_power (s + 1) v)
    rintro z ⟨ξ, hξ⟩
    exact M.heat_inner_bound hR p s hs ξ u z (A z)
      ((power_graph_iff M.limit_resolvent.1).2 hξ.symm) (hξ ▸ hg z)
  have hQ := (IsSelfAdjoint.of_nonneg M.limit_resolvent.2).pow s
  have hC : 0 ≤ M.powerBound p s * ‖v‖ :=
    mul_nonneg (sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (M.c_nonneg r p))
      (norm_nonneg _)
  obtain ⟨w, hw, hn⟩ := hQ.exists_apply_eq_of_inner_le
    (hQ.denseRange_of_injective (injective_pow M.limit_resolvent.1 s)) _ hC hbound
  exact ⟨A v, w, hv ▸ hg v, (power_graph_iff M.limit_resolvent.1).2 hw, hn⟩

private noncomputable def limitPowered (hR : 1 ≤ R) (p : κ) (s : ℕ) (hs : s ≤ R) :
    𝓗 →L[ℂ] 𝓗 := by
  let Q := logResolvent (M.X 0)
  let A := M.limitGenQ p ∘L Q ^ s
  let inv := (LinearEquiv.ofInjective (Q ^ s).toLinearMap
    (injective_pow M.limit_resolvent.1 s)).symm
  have hex (v : 𝓗) : ∃ w, (Q ^ s) w = A v ∧ ‖w‖ ≤ M.powerBound p s * ‖v‖ := by
    obtain ⟨a, w, ha, hw, hnorm⟩ := M.norm_pow_limitGenerator_le hR p s hs
      ((power_graph_iff M.limit_resolvent.1 (s := s + 1) (w := v)).2 rfl)
    have h := (stripGenerator (M.X p)).mem_graph_snd_inj ha
      (M.limitGenQ_graph p ((Q ^ s) v))
      (by change (Q ^ (s + 1)) v = Q ((Q ^ s) v); rw [pow_succ', mul_apply_eq_comp])
    exact ⟨w, h ▸ (power_graph_iff M.limit_resolvent.1).1 hw, hnorm⟩
  let f := inv.toLinearMap.comp (A.toLinearMap.codRestrict _ (fun v ↦
    LinearMap.mem_range.mpr ⟨(hex v).choose, (hex v).choose_spec.1⟩))
  refine f.mkContinuous (M.powerBound p s) fun v ↦ ?_
  obtain ⟨w, hw, hn⟩ := hex v
  have he : f v = w := by
    apply inv.symm.injective
    change inv.symm (inv _) = inv.symm w
    rw [inv.symm_apply_apply]
    exact Subtype.ext hw.symm
  exact he.symm ▸ hn

private theorem limitPowered_eq (hR : 1 ≤ R) (p : κ) (s : ℕ) (hs : s ≤ R) (v : 𝓗) :
    (logResolvent (M.X 0) ^ s) (M.limitPowered hR p s hs v) =
      M.limitGenQ p ((logResolvent (M.X 0) ^ s) v) := by
  exact LinearEquiv.ofInjective_symm_apply (logResolvent (M.X 0) ^ s).toLinearMap
    (h := injective_pow M.limit_resolvent.1 s) _

omit [l.NeBot] in
private theorem stage_power_graph (i : ι) (s : ℕ) (z : smoothDomain (M.T i 0)) :
    ((z : H i), (↑(((1 + M.gen i 0) ^ s) z) : H i)) ∈
      (generatorPower (M.T i 0) s).graph := by
  have hi := (M.stage_resolvent i).1
  apply (power_graph_iff hi).2
  induction s generalizing z with
  | zero => simp
  | succ s ih =>
    have step (x : smoothDomain (M.T i 0)) :
        logResolvent (M.T i 0) (↑((1 + M.gen i 0) x) : H i) = (x : H i) := by
      obtain ⟨hx, hgen⟩ := M.gen_spec i 0 x
      have hg := (mem_graph_generatorPower_one hi).2 ⟨hx, rfl⟩
      simpa only [pow_one, LinearMap.add_apply, one_apply_eq_self, Submodule.coe_add, hgen]
        using (power_graph_iff hi).1 hg
    rw [pow_succ (logResolvent (M.T i 0)), pow_succ' (1 + M.gen i 0),
      mul_apply_eq_comp, mul_apply_eq_comp, step, ih]

private theorem tendsto_stage_power (ξ : 𝓗) (s : ℕ)
    (x : ∀ i, smoothDomain (M.T i 0))
    (hx : ∀ i, (x i : H i) = (M.T i 0 ^ (1 : ℝ)) (M.S.Λ i ξ))
    (v : 𝓗) (hv : ((M.X 0 ^ (1 : ℝ)) ξ, v) ∈ (generatorPower (M.X 0) s).graph) :
    Tendsto (fun i ↦ M.S.J i (↑(((1 + M.gen i 0) ^ s) (x i)) : H i)) l (𝓝 v) := by
  obtain ⟨_, vᵢ, v₀, hvi, hv₀, hl⟩ := M.tendsto_heat_lift 1 zero_lt_one ξ s
  have he (i : ι) : vᵢ i = ↑(((1 + M.gen i 0) ^ s) (x i)) :=
    (generatorPower (M.T i 0) s).mem_graph_snd_inj (hvi i) (M.stage_power_graph i s (x i))
      (hx i).symm
  have he₀ := (generatorPower (M.X 0) s).mem_graph_snd_inj hv₀ hv rfl
  simpa only [he, he₀] using hl

private theorem inner_of_power_graph {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {X : E →L[ℂ] E}
    (hi : Function.Injective (logResolvent X)) (hQ : 0 ≤ logResolvent X)
    {s : ℕ} {u u' a w : E} (hu : (u, u') ∈ (generatorPower X s).graph)
    (ha : (a, w) ∈ (generatorPower X s).graph) :
    ⟪u, w⟫_ℂ = ⟪u', a⟫_ℂ := by
  rw [← (power_graph_iff hi).1 hu, ← (power_graph_iff hi).1 ha]
  exact ((IsSelfAdjoint.of_nonneg hQ).pow s).isSymmetric u' w

private theorem heat_term_tendsto (hR : 1 ≤ R) (p : κ) (j s : ℕ) (ξ η : 𝓗)
    (x u : ∀ i, smoothDomain (M.T i 0))
    (hx : ∀ i, (x i : H i) = (M.T i 0 ^ (1 : ℝ)) (M.S.Λ i ξ))
    (hu : ∀ i, (u i : H i) = (M.T i 0 ^ (1 : ℝ)) (M.S.Λ i η))
    (z a w : 𝓗) (hz : ((M.X 0 ^ (1 : ℝ)) ξ, z) ∈ (generatorPower (M.X 0) j).graph)
    (ha : (z, a) ∈ (stripGenerator (M.X p)).graph)
    (hw : (a, w) ∈ (generatorPower (M.X 0) s).graph) :
    Tendsto (fun i ↦ ⟪(u i : H i),
      (↑(((1 + M.gen i 0) ^ s) (M.gen i p (((1 + M.gen i 0) ^ j) (x i)))) : H i)⟫_ℂ)
      l (𝓝 ⟪(M.X 0 ^ (1 : ℝ)) η, w⟫_ℂ) := by
  let P (i : ι) : Module.End ℂ (smoothDomain (M.T i 0)) := 1 + M.gen i 0
  let zᵢ (i : ι) := (P i ^ j) (x i)
  let aᵢ (i : ι) := M.gen i p (zᵢ i)
  obtain ⟨_, _, v₂, _, hv₂, _⟩ := M.tendsto_heat_lift 1 zero_lt_one ξ (2 + j)
  have hl₂ := M.tendsto_stage_power ξ (2 + j) x hx v₂ hv₂
  have hb : ∃ C : ℝ, ∀ᶠ i in l, ‖(↑(((P i ^ (2 + j)) (x i))) : H i)‖ ≤ C :=
    ⟨‖v₂‖ + 1, (hl₂.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono
      fun i hi ↦ by simpa only [LinearIsometry.norm_map] using hi.le⟩
  have hgen : Tendsto (fun i ↦ M.S.J i (aᵢ i : H i)) l (𝓝 a) := by
    apply M.tendsto_generator hR p (fun i ↦ (zᵢ i : H i))
      (fun i ↦ (↑(((P i ^ (2 + j)) (x i))) : H i)) _ z a _ _ hb _ ha
    · intro i
      simpa only [pow_add, mul_apply_eq_comp, zᵢ] using M.stage_power_graph i 2 (zᵢ i)
    · exact M.tendsto_stage_power ξ j x hx z hz
    · intro i
      obtain ⟨hi, he⟩ := M.gen_spec i p (zᵢ i)
      exact (LinearPMap.mem_graph_iff _).2 ⟨⟨_, hi⟩, rfl, he.symm⟩
  obtain ⟨_, _, u', _, hu', _⟩ := M.tendsto_heat_lift 1 zero_lt_one η s
  have hul := M.tendsto_stage_power η s u hu u' hu'
  have hl := hul.inner (𝕜 := ℂ) hgen
  rw [← inner_of_power_graph M.limit_resolvent.1 M.limit_resolvent.2 hu' hw] at hl
  refine hl.congr fun i ↦ ?_
  rw [LinearIsometry.inner_map_map]
  exact (inner_of_power_graph (M.stage_resolvent i).1 (M.stage_resolvent i).2
    (M.stage_power_graph i s (u i)) (M.stage_power_graph i s (aᵢ i))).symm

attribute [local instance] LieRing.ofAssociativeRing

private theorem iterate_commutator {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P B : Module.End ℂ E) (r : ℕ) (x : E) :
    ((fun K ↦ ⁅P, K⁆)^[r]) B x =
      ∑ j ∈ range (r + 1), ((-1 : ℂ) ^ j * (r.choose j : ℂ)) •
        (P ^ (r - j)) (B ((P ^ j) x)) := by
  let L := LinearMap.mulLeft ℂ P
  let D := LinearMap.mulRight ℂ P
  have hc : Commute (-D) L := (LinearMap.commute_mulLeft_right P P).symm.neg_left
  have hL (s : ℕ) (K : Module.End ℂ E) : (L ^ s) K = P ^ s * K := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ' L, pow_succ' P, mul_apply_eq_comp, ih, mul_assoc]
      rfl
  have hD (s : ℕ) (K : Module.End ℂ E) : (D ^ s) K = K * P ^ s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ' D, pow_succ P, mul_apply_eq_comp, ih, ← mul_assoc]
      rfl
  have he : (fun K ↦ ⁅P, K⁆) = ⇑(-D + L) := by
    funext K
    simp [Ring.lie_def, L, D, sub_eq_neg_add]
  rw [he, ← pow_apply_eq_iterate, hc.add_pow]
  simp only [LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [← nsmul_eq_mul', ← neg_one_smul ℂ D, smul_pow]
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, hL, hD,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]

private theorem heat_comm_bound (hR : 1 ≤ R) (p : κ) (r : ℕ) (hr : r ≤ R)
    (ξ v : 𝓗) (hv : (M.X 0 ^ (1 : ℝ)) ξ = (logResolvent (M.X 0) ^ (r + 1)) v) :
    ‖∑ j ∈ range (r + 1), ((-1 : ℂ) ^ j * (r.choose j : ℂ)) •
      M.limitPowered hR p (r - j) ((Nat.sub_le _ _).trans hr) v‖ ≤
        M.c r p * ‖(logResolvent (M.X 0) ^ r) v‖ := by
  let Q := logResolvent (M.X 0)
  let d (j : ℕ) : ℂ := (-1 : ℂ) ^ j * (r.choose j : ℂ)
  let w (j : ℕ) := M.limitPowered hR p (r - j) ((Nat.sub_le _ _).trans hr) v
  let W := ∑ j ∈ range (r + 1), d j • w j
  let V := (Q ^ r) v
  have hV : ((M.X 0 ^ (1 : ℝ)) ξ, V) ∈ (generatorPower (M.X 0) 1).graph := by
    apply (power_graph_iff M.limit_resolvent.1).2
    rw [pow_one]
    change Q ((Q ^ r) v) = _
    rw [← mul_apply_eq_comp, ← pow_succ']
    exact hv.symm
  have hs (η : 𝓗) : ∀ i, (M.T i 0 ^ (1 : ℝ)) (M.S.Λ i η) ∈ smoothDomain (M.T i 0) :=
    (M.tendsto_heat_lift 1 zero_lt_one η 0).1
  let heat (η : 𝓗) (i : ι) : smoothDomain (M.T i 0) := ⟨_, hs η i⟩
  let P (i : ι) : Module.End ℂ (smoothDomain (M.T i 0)) := 1 + M.gen i 0
  let Wᵢ (i : ι) : H i :=
    ↑(((fun K ↦ ⁅P i, K⁆)^[r]) (M.gen i p) (heat ξ i))
  have hlimP := M.tendsto_stage_power ξ 1 (heat ξ) (fun _ ↦ rfl) V hV
  have hheat (η : 𝓗) : ‖⟪(M.X 0 ^ (1 : ℝ)) η, W⟫_ℂ‖ ≤
      M.c r p * ‖(M.X 0 ^ (1 : ℝ)) η‖ * ‖V‖ := by
    have hu := M.tendsto_stage_power η 0 (heat η) (fun _ ↦ rfl) ((M.X 0 ^ (1 : ℝ)) η)
      ((power_graph_iff M.limit_resolvent.1).2 (by simp))
    have ht (j : ℕ) (hj : j ∈ range (r + 1)) :
        Tendsto (fun i ↦ d j * ⟪(heat η i : H i),
          (↑((P i ^ (r - j)) (M.gen i p ((P i ^ j) (heat ξ i)))) : H i)⟫_ℂ)
          l (𝓝 (d j * ⟪(M.X 0 ^ (1 : ℝ)) η, w j⟫_ℂ)) := by
      have hjr : j ≤ r := by simpa using hj
      let z := (Q ^ (r - j + 1)) v
      let a := M.limitGenQ p ((Q ^ (r - j)) v)
      have hz : ((M.X 0 ^ (1 : ℝ)) ξ, z) ∈ (generatorPower (M.X 0) j).graph := by
        apply (power_graph_iff M.limit_resolvent.1).2
        change (Q ^ j) ((Q ^ (r - j + 1)) v) = _
        rw [← mul_apply_eq_comp, ← pow_add, show j + (r - j + 1) = r + 1 by omega]
        exact hv.symm
      have ha : (z, a) ∈ (stripGenerator (M.X p)).graph := by
        simpa only [z, a, pow_succ', mul_apply_eq_comp] using
          M.limitGenQ_graph p ((Q ^ (r - j)) v)
      have hw : (a, w j) ∈ (generatorPower (M.X 0) (r - j)).graph :=
        (power_graph_iff M.limit_resolvent.1).2 (M.limitPowered_eq hR p _ _ v)
      exact tendsto_const_nhds.mul (M.heat_term_tendsto hR p j (r - j) ξ η
        (heat ξ) (heat η) (fun _ ↦ rfl) (fun _ ↦ rfl) z a _ hz ha hw)
    have hsum : Tendsto (fun i ↦ ⟪(heat η i : H i), Wᵢ i⟫_ℂ) l
        (𝓝 ⟪(M.X 0 ^ (1 : ℝ)) η, W⟫_ℂ) := by
      simpa only [W, Wᵢ, iterate_commutator, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        inner_sum, inner_smul_right, d] using tendsto_finsetSum _ ht
    have hc₀ : Tendsto (fun _ : ι ↦ M.c r p) l (𝓝 (M.c r p)) := tendsto_const_nhds
    have hnorm := (hc₀.mul hu.norm).mul hlimP.norm
    refine le_of_tendsto_of_tendsto' hsum.norm hnorm fun i ↦ ?_
    simp only [pow_zero, pow_one, one_apply_eq_self, LinearIsometry.norm_map]
    exact (norm_inner_le_norm _ _).trans (by
      rw [mul_comm (M.c r p) ‖(heat η i : H i)‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (M.norm_comm_le i p r hr (heat ξ i)) (norm_nonneg _))
  have hc : IsClosed {u | ‖⟪u, W⟫_ℂ‖ ≤ M.c r p * ‖u‖ * ‖V‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hd : Dense {u | ∃ η, (M.X 0 ^ (1 : ℝ)) η = u} := by
    simpa only [pow_zero, one_apply_eq_self] using M.dense_heat_power 0
  have hh : ‖⟪W, W⟫_ℂ‖ ≤ M.c r p * ‖W‖ * ‖V‖ :=
    hc.closure_subset_iff.mpr (by rintro _ ⟨η, rfl⟩; exact hheat η) (hd W)
  have hh' : ‖W‖ * ‖W‖ ≤ ‖W‖ * (M.c r p * ‖V‖) := by
    simpa [inner_self_eq_norm_sq_to_K, norm_pow, pow_two, mul_assoc, mul_left_comm] using hh
  change ‖W‖ ≤ M.c r p * ‖V‖
  by_cases h : ‖W‖ = 0
  · rw [h]
    exact mul_nonneg (M.c_nonneg _ _) (norm_nonneg _)
  · exact le_of_mul_le_mul_left hh' (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

/-- The iterated commutator on a smooth vector is defined term by term and obeys the
stage commutator bound. The graph witnesses give the intermediate values of
the right power, the label generator and the left power.
`module: strip-commutators.commutators` -/
theorem norm_ad_limitGenerator_le (hR : 1 ≤ R) (p : κ) (r : ℕ) (hr : r ≤ R)
    {x : 𝓗} (hx : x ∈ smoothDomain (M.X 0)) :
    ∃ (v : 𝓗) (z a w : ℕ → 𝓗),
      (x, v) ∈ (generatorPower (M.X 0) 1).graph ∧
      (∀ j ≤ r, (x, z j) ∈ (generatorPower (M.X 0) j).graph ∧
        (z j, a j) ∈ (stripGenerator (M.X p)).graph ∧
        (a j, w j) ∈ (generatorPower (M.X 0) (r - j)).graph) ∧
      ‖∑ j ∈ range (r + 1), ((-1 : ℂ) ^ j * (r.choose j : ℂ)) • w j‖ ≤ M.c r p * ‖v‖ := by
  let Q := logResolvent (M.X 0)
  obtain ⟨v, hv⟩ := mem_powerDomain.mp (smoothDomain_le_powerDomain _ (r + 1) hx)
  let z (j : ℕ) := (Q ^ (r - j + 1)) v
  let a (j : ℕ) := M.limitGenQ p ((Q ^ (r - j)) v)
  let w (j : ℕ) := M.limitPowered hR p (r - j) ((Nat.sub_le _ _).trans hr) v
  refine ⟨(Q ^ r) v, z, a, w, (power_graph_iff M.limit_resolvent.1).2 ?_, ?_, ?_⟩
  · rw [pow_one]
    change Q ((Q ^ r) v) = _
    rwa [← mul_apply_eq_comp, ← pow_succ']
  · intro j hj
    refine ⟨(power_graph_iff M.limit_resolvent.1).2 ?_, ?_,
      (power_graph_iff M.limit_resolvent.1).2 (M.limitPowered_eq hR p _ _ v)⟩
    · change (Q ^ j) ((Q ^ (r - j + 1)) v) = _
      rwa [← mul_apply_eq_comp, ← pow_add, show j + (r - j + 1) = r + 1 by omega]
    · simpa only [z, a, pow_succ', mul_apply_eq_comp] using M.limitGenQ_graph p ((Q ^ (r - j)) v)
  · let K (j : ℕ) := M.limitPowered hR p (r - j) ((Nat.sub_le _ _).trans hr)
    have hc : IsClosed {u | ‖∑ j ∈ range (r + 1),
          ((-1 : ℂ) ^ j * (r.choose j : ℂ)) • K j u‖ ≤ M.c r p * ‖(Q ^ r) u‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact hc.closure_subset_iff.mpr
      (by rintro u ⟨ξ, hξ⟩; exact M.heat_comm_bound hR p r hr ξ u hξ) (M.dense_heat_power _ v)

end CftAnyons.StripSystem
