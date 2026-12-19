/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripSystem
public import CftAnyons.Results.Limits.StripGeneratorCalculus
public import CftAnyons.Results.Limits.StripLimits
public import CftAnyons.Results.Limits.StripTransfer
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Lattice bounds and convergence for words in strip generators -/

@[expose] public section

open Filter Finset Set ContinuousLinearMap
open scoped Topology

attribute [local instance] LieRing.ofAssociativeRing

namespace CftAnyons

private theorem pow_mul_eq_sum_iterate_lie {A : Type*} [Ring A] (P B : A) (s : ℕ) :
    P ^ s * B = ∑ r ∈ range (s + 1), s.choose r • ((fun K ↦ ⁅P, K⁆)^[r] B * P ^ (s - r)) := by
  let L := LinearMap.mulLeft ℤ P
  let D := LinearMap.mulRight ℤ P
  have hc : Commute L D := LinearMap.commute_mulLeft_right P P
  have hL (s : ℕ) (K : A) : (L ^ s) K = P ^ s * K := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ' L, pow_succ' P, mul_apply_eq_comp, ih, mul_assoc]
      rfl
  have hD (s : ℕ) (K : A) : (D ^ s) K = K * P ^ s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ' D, pow_succ P, mul_apply_eq_comp, ih, ← mul_assoc]
      rfl
  have h := DFunLike.congr_fun ((hc.sub_left (Commute.refl D)).add_pow s) B
  rw [sub_add_cancel, hL] at h
  convert h using 1
  simp only [LinearMap.sum_apply, ← nsmul_eq_mul', LinearMap.smul_apply]
  apply sum_congr rfl
  intro r _
  rw [(hc.sub_left (Commute.refl D)).pow_pow r (s - r) |>.eq,
    mul_apply_eq_comp, hD, pow_apply_eq_iterate]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem power_graph_iff {X : H →L[ℂ] H} (hi : Function.Injective (logResolvent X))
    {s : ℕ} {x w : H} :
    (x, w) ∈ (generatorPower X s).graph ↔ (logResolvent X ^ s) w = x := by
  rw [generatorPower_graph hi]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨he, rfl⟩ := Prod.mk.inj hv
    exact he
  · intro h
    exact ⟨w, Prod.ext h rfl⟩

private theorem lower_power_graph {X : H →L[ℂ] H} (hi : Function.Injective (logResolvent X))
    (hL : ‖logResolvent X‖ ≤ 1) {a b : ℕ} (hab : a ≤ b) {x v : H}
    (hv : (x, v) ∈ (generatorPower X b).graph) :
    ∃ w, (x, w) ∈ (generatorPower X a).graph ∧ ‖w‖ ≤ ‖v‖ := by
  refine ⟨(logResolvent X ^ (b - a)) v, (power_graph_iff hi).2 ?_, ?_⟩
  · rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_of_le hab]
    exact (power_graph_iff hi).1 hv
  · generalize b - a = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact ((logResolvent X).le_of_opNorm_le hL _).trans (by simpa only [one_mul] using ih)

namespace StripSystem

variable {ι : Type*} {l : Filter ι} {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {κ : Type*} [Zero κ] {R : ℕ} (M : StripSystem l H 𝓗 κ R)

private noncomputable def wordBound (p : κ) (s : ℕ) : ℝ :=
  ∑ r ∈ range (s + 1), (s.choose r : ℝ) * M.c r p

private theorem wordBound_nonneg (p : κ) (s : ℕ) : 0 ≤ M.wordBound p s :=
  sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (M.c_nonneg r p)

private theorem resolvent_spec (i : ι) (p : κ) :
    Function.Injective (logResolvent (M.T i p)) ∧ ‖logResolvent (M.T i p)‖ ≤ 1 := by
  obtain ⟨hi, h0, h1⟩ := StripGeneratorCalculus.resolvent_properties
    (M.T_nonneg i p) (M.T_le_one i p) (M.T_injective i p)
  exact ⟨hi, (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mpr h1⟩

private theorem smooth_power_graph (i : ι) (s : ℕ) (z : smoothDomain (M.T i 0)) :
    ((z : H i), (↑(((1 + M.gen i 0) ^ s) z) : H i)) ∈
      (generatorPower (M.T i 0) s).graph := by
  have hi := (M.resolvent_spec i 0).1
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

private theorem smooth_bound (i : ι) (p : κ) (s : ℕ) (hs : s ≤ R)
    (z : smoothDomain (M.T i 0)) :
    ‖(((((1 + M.gen i 0) ^ s) * M.gen i p) z) : H i)‖ ≤
      M.wordBound p s * ‖((((1 + M.gen i 0) ^ (s + 1)) z : smoothDomain (M.T i 0)) : H i)‖ := by
  let P : Module.End ℂ (smoothDomain (M.T i 0)) := 1 + M.gen i 0
  let B := M.gen i p
  change ‖(((P ^ s * B) z) : H i)‖ ≤ M.wordBound p s * ‖(((P ^ (s + 1)) z) : H i)‖
  rw [pow_mul_eq_sum_iterate_lie]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    AddSubmonoidClass.coe_nsmul,
    mul_apply_eq_comp]
  refine (norm_sum_le _ _).trans ?_
  rw [wordBound, sum_mul]
  apply sum_le_sum
  intro r hr
  have h : ‖((P ((P ^ (s - r)) z)) : H i)‖ ≤ ‖(((P ^ (s + 1)) z) : H i)‖ := by
    rw [← mul_apply_eq_comp, ← pow_succ']
    obtain ⟨w, hw, hle⟩ := lower_power_graph (M.resolvent_spec i 0).1 (M.resolvent_spec i 0).2
      (Nat.succ_le_succ (Nat.sub_le s r)) (M.smooth_power_graph i (s + 1) z)
    rwa [(generatorPower (M.T i 0) (s - r + 1)).mem_graph_snd_inj
      (M.smooth_power_graph i (s - r + 1) z) hw rfl]
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((M.norm_comm_le i p r ((Nat.le_of_lt_succ (mem_range.mp hr)).trans hs) _).trans
      (mul_le_mul_of_nonneg_left h (M.c_nonneg r p))) (Nat.cast_nonneg _)

/-- The graph of a lattice generator maps the next power domain into the given power domain
with the binomial commutator bound. `module: strip-words.lattice` -/
theorem norm_pow_generator_le (i : ι) (p : κ) (s : ℕ) (hs : s ≤ R)
    {z v : H i} (hz : (z, v) ∈ (generatorPower (M.T i 0) (s + 1)).graph) :
    ∃ a w, (z, a) ∈ (stripGenerator (M.T i p)).graph ∧
      (a, w) ∈ (generatorPower (M.T i 0) s).graph ∧
      ‖w‖ ≤ (∑ r ∈ range (s + 1), (s.choose r : ℝ) * M.c r p) * ‖v‖ := by
  let L := logResolvent (M.T i 0)
  let A := stripGenerator (M.T i p)
  let P : Module.End ℂ (smoothDomain (M.T i 0)) := 1 + M.gen i 0
  let e := (smoothDomain (M.T i 0)).subtype.comp (P ^ (s + 1))
  let f := (smoothDomain (M.T i 0)).subtype.comp (P ^ s * M.gen i p)
  have he : DenseRange e := by
    refine Metric.denseRange_iff.mpr fun v ε hε ↦ ?_
    obtain ⟨u, w, huw, hw⟩ := (powerDomain_core _ (M.T_nonneg i 0) (M.T_le_one i 0)
      (M.T_injective i 0) (s + 1) 1 zero_lt_one).2.2.1 v ε hε
    let x : smoothDomain (M.T i 0) := ⟨_, (powerDomain_core _ (M.T_nonneg i 0)
      (M.T_le_one i 0) (M.T_injective i 0) (s + 1) 1 zero_lt_one).1 ⟨u, rfl⟩⟩
    have hgraph : ((x : H i), w) ∈ (generatorPower (M.T i 0) (s + 1)).graph :=
      (power_graph_iff (M.resolvent_spec i 0).1).2 huw.symm
    have hEq : e x = w := (generatorPower (M.T i 0) (s + 1)).mem_graph_snd_inj
      (M.smooth_power_graph i (s + 1) x) hgraph rfl
    exact ⟨x, by simpa [hEq, dist_eq_norm, norm_sub_rev] using hw⟩
  have hf : ∀ x, ‖f x‖ ≤ M.wordBound p s * ‖e x‖ := fun x ↦ M.smooth_bound i p s hs x
  let F := f.extendOfNorm e
  have hF (x) : F (e x) = f x := LinearMap.extendOfNorm_eq he ⟨_, hf⟩ x
  let q : H i → H i := fun u ↦ (L ^ (s + 1)) u
  let a : H i → H i := fun u ↦ (L ^ s) (F u)
  have hclosed : IsClosed {u | logResolvent (M.T i p) (q u + a u) = q u} :=
    isClosed_eq (by unfold q a; fun_prop) (by unfold q; fun_prop)
  have hq : q v = z := (power_graph_iff (M.resolvent_spec i 0).1).1 hz
  have hg (u : H i) : (q u, a u) ∈ A.graph := by
    apply (StripGeneratorCalculus.mem_stripGraph_iff (M.resolvent_spec i p).1).2
    refine hclosed.closure_subset_iff.mpr ?_ (he u)
    rintro _ ⟨x, rfl⟩
    have hx : q (e x) = (x : H i) :=
      (power_graph_iff (M.resolvent_spec i 0).1).1 (M.smooth_power_graph i (s + 1) x)
    have ha : a (e x) = (M.gen i p x : H i) := by
      change (L ^ s) (F (e x)) = _
      rw [hF]
      exact (power_graph_iff (M.resolvent_spec i 0).1).1 (M.smooth_power_graph i s (M.gen i p x))
    obtain ⟨hdom, hgen⟩ := M.gen_spec i p x
    change _ = q (e x)
    rw [hx, ha, hgen]
    exact (StripGeneratorCalculus.mem_stripGraph_iff (M.resolvent_spec i p).1).1
      (A.mem_graph ⟨x, hdom⟩)
  refine ⟨a v, F v, hq ▸ hg v, (power_graph_iff (M.resolvent_spec i 0).1).2 rfl, ?_⟩
  exact LinearMap.norm_extendOfNorm_apply_le he _ hf v

variable [l.NeBot]

private theorem tendsto_generator_of_bounded (p : κ) (u a b : ∀ i, H i) (x : 𝓗)
    (hu : Tendsto (fun i ↦ M.S.J i (u i)) l (𝓝 x))
    (ha : ∀ i, (u i, a i) ∈ (stripGenerator (M.T i p)).graph)
    (hb : ∀ i, (a i, b i) ∈ (stripGenerator (M.T i p)).graph)
    (C D : ℝ) (hC : ∀ᶠ i in l, ‖a i‖ ≤ C) (hD : ∀ᶠ i in l, ‖b i‖ ≤ D) :
    ∃ y, (x, y) ∈ (stripGenerator (M.X p)).graph ∧
      Tendsto (fun i ↦ M.S.J i (a i)) l (𝓝 y) := by
  obtain ⟨hi, h0, h1, _⟩ := M.injective_limit p
  let d := fun (h : ℝ) i ↦ u i - (M.T i p ^ h) (u i)
  let d₀ := fun h : ℝ ↦ x - (M.X p ^ h) x
  have hd (h : ℝ) (hh : 0 < h) :
      Tendsto (fun i ↦ M.S.J i (d h i)) l (𝓝 (d₀ h)) := by
    have hp : Tendsto (fun i ↦ M.S.J i ((M.T i p ^ h) (u i))) l (𝓝 ((M.X p ^ h) x)) := by
      simpa only [← CFC.rpow_eq_cfc_real (M.T_nonneg _ p), ← CFC.rpow_eq_cfc_real h0]
        using M.S.tendsto_cfc_real_apply _ (M.T_nonneg · p) (M.T_le_one · p) _
          (M.tendsto_T p) u x hu (fun t ↦ t ^ h) (Real.continuous_rpow_const hh.le).continuousOn
    simpa only [d, d₀, map_sub] using hu.sub hp
  have hfirst (h : ℝ) (hh : 0 < h) : ‖d₀ h‖ ≤ h * C := by
    apply le_of_tendsto (hd h hh).norm
    filter_upwards [hC] with i hCi
    obtain ⟨⟨_, hx⟩, rfl, hax⟩ := (LinearPMap.mem_graph_iff _).1 (ha i)
    rw [LinearIsometry.norm_map]
    exact ((stripGenerator_difference _ (M.T_nonneg i p) (M.T_le_one i p)
      (M.T_injective i p) h hh).1 ⟨_, hx⟩).trans
        (mul_le_mul_of_nonneg_left (hax ▸ hCi) hh.le)
  obtain ⟨hx, _⟩ := mem_domain_stripGenerator_of_bound _ h0 h1 hi x C
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).mono hfirst).frequently
  let y := stripGenerator (M.X p) ⟨x, hx⟩
  refine ⟨y, (stripGenerator (M.X p)).mem_graph ⟨x, hx⟩, ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hlim := (stripGenerator_difference _ h0 h1 hi 1 zero_lt_one).2.2 ⟨x, hx⟩
  have herr : Tendsto (fun h : ℝ ↦ h / 2 * D) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ ↦ h / 2 * D) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨h, hh, hhy, hhD⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    (((Metric.tendsto_nhds.mp hlim) (ε / 3) (by linarith)).and
      (herr.eventually (eventually_lt_nhds (by linarith : 0 < ε / 3))))).exists
  have hdh : Tendsto (fun i ↦ M.S.J i (h⁻¹ • d h i)) l (𝓝 (h⁻¹ • d₀ h)) := by
    have he (i) : M.S.J i (h⁻¹ • d h i) = h⁻¹ • M.S.J i (d h i) :=
      (M.S.J i).toLinearMap.map_smul ((h⁻¹ : ℝ) : ℂ) (d h i)
    simpa only [he] using (hd h hh).const_smul h⁻¹
  filter_upwards [(Metric.tendsto_nhds.mp hdh) (ε / 3) (by linarith), hD] with i hdi hDi
  have hdiff : ‖a i - h⁻¹ • d h i‖ ≤ h / 2 * D := by
    obtain ⟨⟨_, hu'⟩, rfl, hea⟩ := (LinearPMap.mem_graph_iff _).1 (ha i)
    obtain ⟨⟨_, ha'⟩, rfl, heb⟩ := (LinearPMap.mem_graph_iff _).1 (hb i)
    change stripGenerator (M.T i p) ⟨u i, hu'⟩ = a i at hea
    change stripGenerator (M.T i p) ⟨a i, ha'⟩ = b i at heb
    have hmem : stripGenerator (M.T i p) ⟨u i, hu'⟩ ∈ (stripGenerator (M.T i p)).domain :=
      hea ▸ ha'
    have hEq : (⟨_, hmem⟩ : (stripGenerator (M.T i p)).domain) = ⟨a i, ha'⟩ := Subtype.ext hea
    have hest := (stripGenerator_difference _ (M.T_nonneg i p) (M.T_le_one i p)
      (M.T_injective i p) h hh).2.1 _ hu' hmem
    rw [hEq, hea, heb] at hest
    exact hest.trans (mul_le_mul_of_nonneg_left hDi (div_nonneg (le_of_lt hh) (by norm_num)))
  rw [dist_eq_norm] at hhy hdi ⊢
  have htr := norm_sub_le_norm_sub_add_norm_sub (M.S.J i (a i))
    (M.S.J i (h⁻¹ • d h i)) y
  have htr' := norm_sub_le_norm_sub_add_norm_sub (M.S.J i (h⁻¹ • d h i)) (h⁻¹ • d₀ h) y
  rw [← map_sub, LinearIsometry.norm_map] at htr
  change ‖h⁻¹ • d₀ h - y‖ < ε / 3 at hhy
  linarith

private theorem tendsto_word_with_bound (k m : ℕ) (hm : 1 ≤ m) (hk : k + m ≤ R + 1)
    (p : Fin k → κ) (x v : ∀ i, H i) (x₀ : 𝓗)
    (hx : Tendsto (fun i ↦ M.S.J i (x i)) l (𝓝 x₀))
    (hv : ∀ i, (x i, v i) ∈ (generatorPower (M.T i 0) (k + m)).graph)
    (hbound : ∃ C : ℝ, ∀ᶠ i in l, ‖v i‖ ≤ C) :
    ∃ (z : ∀ i, Fin (k + 1) → H i) (y : Fin (k + 1) → 𝓗) (w : ∀ i, H i),
      (∀ i, z i (Fin.last k) = x i) ∧ y (Fin.last k) = x₀ ∧
      (∀ i (j : Fin k), (z i j.succ, z i j.castSucc) ∈ (stripGenerator (M.T i (p j))).graph) ∧
      (∀ j : Fin k, (y j.succ, y j.castSucc) ∈ (stripGenerator (M.X (p j))).graph) ∧
      Tendsto (fun i ↦ M.S.J i (z i 0)) l (𝓝 (y 0)) ∧
      (∀ i, (z i 0, w i) ∈ (generatorPower (M.T i 0) m).graph) ∧
      ∃ C : ℝ, ∀ᶠ i in l, ‖w i‖ ≤ C := by
  classical
  induction k generalizing m with
  | zero =>
    exact ⟨fun i _ ↦ x i, fun _ ↦ x₀, v, fun _ ↦ rfl, rfl, fun _ j ↦ j.elim0,
      fun j ↦ j.elim0, hx, by simpa only [zero_add] using hv, hbound⟩
  | succ k ih =>
    have he : k + (m + 1) = k + 1 + m := by omega
    obtain ⟨z, y, w, hz, hy, hzg, hyg, hlim, hw, C, hC⟩ :=
      ih (m + 1) (by omega) (by omega) (fun j ↦ p j.succ) (by simpa only [he] using hv)
    have hmR : m ≤ R := by omega
    choose a b hab hbg hbn using fun i ↦ M.norm_pow_generator_le i (p 0) m hmR (hw i)
    have hB : ∀ᶠ i in l, ‖b i‖ ≤ M.wordBound (p 0) m * C := by
      filter_upwards [hC] with i hi
      exact (hbn i).trans (mul_le_mul_of_nonneg_left hi (M.wordBound_nonneg _ _))
    choose v₁ hv₁ hvn using fun i ↦ lower_power_graph (M.resolvent_spec i 0).1
      (M.resolvent_spec i 0).2 hm (hbg i)
    have ha₀ (i) : ‖a i‖ ≤ ‖b i‖ := by
      obtain ⟨u, hu, hn⟩ := lower_power_graph (M.resolvent_spec i 0).1
        (M.resolvent_spec i 0).2 (Nat.zero_le m) (hbg i)
      have h := (power_graph_iff (M.resolvent_spec i 0).1).1 hu
      simp only [pow_zero, one_apply_eq_self] at h
      simpa only [h] using hn
    choose a₂ w₂ ha₂ hw₂ h₂ using fun i ↦
      M.norm_pow_generator_le i (p 0) 0 (Nat.zero_le R) (hv₁ i)
    have hA₂ : ∀ᶠ i in l, ‖a₂ i‖ ≤ M.wordBound (p 0) 0 * (M.wordBound (p 0) m * C) := by
      filter_upwards [hB] with i hi
      have h := (power_graph_iff (M.resolvent_spec i 0).1).1 (hw₂ i)
      simp only [pow_zero, one_apply_eq_self] at h
      exact (h ▸ h₂ i).trans
        (mul_le_mul_of_nonneg_left ((hvn i).trans hi) (M.wordBound_nonneg _ _))
    obtain ⟨a₀, ha, halim⟩ := M.tendsto_generator_of_bounded (p 0) (fun i ↦ z i 0) a a₂
      (y 0) hlim hab ha₂ _ _ (hB.mono fun i hi ↦ (ha₀ i).trans hi) hA₂
    refine ⟨fun i ↦ Fin.cons (a i) (z i), Fin.cons a₀ y, b, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, hB⟩⟩
    · intro i
      simpa only [Fin.cons_last] using hz i
    · simpa only [Fin.cons_last] using hy
    · intro i j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero] using hab i
      · simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hzg i j
    · intro j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero] using ha
      · simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hyg j
    · simpa only [Fin.cons_zero] using halim
    · simpa only [Fin.cons_zero] using hbg

/-- Under the uniform power bound, the stage and limit words have defined evaluations, and the
embedded stage word converges to the limit word. `module: strip-words.words` -/
theorem tendsto_word (k : ℕ) (hk : k ≤ R) (p : Fin k → κ) (x v : ∀ i, H i) (x₀ : 𝓗)
    (hv : ∀ i, (x i, v i) ∈ (generatorPower (M.T i 0) (k + 1)).graph)
    (hx : Tendsto (fun i ↦ M.S.J i (x i)) l (𝓝 x₀))
    (hbound : ∃ C : ℝ, ∀ᶠ i in l, ‖v i‖ ≤ C) :
    ∃ (z : ∀ i, Fin (k + 1) → H i) (y : Fin (k + 1) → 𝓗),
      (∀ i, z i (Fin.last k) = x i) ∧ y (Fin.last k) = x₀ ∧
      (∀ i (j : Fin k), (z i j.succ, z i j.castSucc) ∈ (stripGenerator (M.T i (p j))).graph) ∧
      (∀ j : Fin k, (y j.succ, y j.castSucc) ∈ (stripGenerator (M.X (p j))).graph) ∧
      Tendsto (fun i ↦ M.S.J i (z i 0)) l (𝓝 (y 0)) := by
  obtain ⟨z, y, _, hz, hy, hzg, hyg, hlim, _⟩ :=
    M.tendsto_word_with_bound k 1 le_rfl (Nat.succ_le_succ hk) p x v x₀ hx hv hbound
  exact ⟨z, y, hz, hy, hzg, hyg, hlim⟩

end StripSystem
end CftAnyons
