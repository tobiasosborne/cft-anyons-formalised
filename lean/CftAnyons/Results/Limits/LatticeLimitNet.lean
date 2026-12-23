/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LimitNet
public import CftAnyons.Defs.LocalInteraction
public import CftAnyons.Defs.TimeTranslate
public import CftAnyons.ForMathlib.Ell2Basis
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Topology.MetricSpace.Thickening
import CftAnyons.ForMathlib.CentralizerImage
import CftAnyons.ForMathlib.CompactOpenBetween
import CftAnyons.ForMathlib.HilbertBasisDiagonalConj
import CftAnyons.Results.Limits.CollarRepresentatives
import CftAnyons.Results.Limits.HeatSelection
import CftAnyons.Results.Limits.LatticeLimitNet.Comparison
import CftAnyons.Results.Limits.LatticeLimitNet.Dynamics
import CftAnyons.Results.Limits.LiebRobinson
import CftAnyons.Results.Limits.OutputWords
import CftAnyons.Results.Limits.SmearedProbe
import CftAnyons.Results.Limits.WeakLimitSelection

/-!
# The net of a limit of local lattice models

Local lattice models with a bounded heat trace have a subsequence whose heats converge, and the full
output limits of the lattice algebras generate a net of von Neumann algebras on the limit space. The
net is isotone, local and inner continuous, and the limit dynamics has finite propagation.

The first section treats one heat limit. The limit algebras are bicommutants of sets of limits, so
each property is proved for the limits first. Finite propagation comes from the Lieb-Robinson bound:
the evolution with the terms in a neighbourhood of a region approximates the full one. The same
bound turns weak limits into full output limits from a larger region, through averages over short
times.

The main theorem chooses two subsequences. Along the first the heats converge. Along the second
every weak limit point of contractions from finite unions of basic open sets is a limit.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- An operator of norm at most `M`, divided by the maximum of `M` and one, is a contraction. -/
private theorem norm_inv_max_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {M : ℝ} (hx : ‖x‖ ≤ M) : ‖((max M 1 : ℝ) : ℂ)⁻¹ • x‖ ≤ 1 := by
  have h : (0 : ℝ) < max M 1 := by positivity
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le]
  exact inv_mul_le_one_of_le₀ (hx.trans (le_max_left _ _)) h.le

/-- A subsequence of a uniformly local family is uniformly local with the same constants. -/
private theorem LocalInteraction.IsUniformlyLocal.comp {X ι κ : Type*} [PseudoMetricSpace X]
    {K T : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, CompleteSpace (K i)] [∀ i, Fintype (T i)] {Φ : ∀ i, LocalInteraction X (K i) (T i)}
    {l : Filter ι} {l' : Filter κ} {a : ι → ℝ} {r J : ℝ} {g : ℕ} (hΦ : IsUniformlyLocal Φ l a r J g)
    {φ : κ → ι} (hφ : Tendsto φ l' l) :
    IsUniformlyLocal (fun k ↦ Φ (φ k)) l' (fun k ↦ a (φ k)) r J g where
  mesh_pos k := hΦ.mesh_pos (φ k)
  tendsto_mesh := hΦ.tendsto_mesh.comp hφ
  range_pos := hΦ.range_pos
  strength_pos := hΦ.strength_pos
  isBoundedBy k := hΦ.isBoundedBy (φ k)
  tendsto_log := hΦ.tendsto_log.comp hφ

namespace HeatLimit

section Net

variable {X ι : Type*} {l : Filter ι} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- A full output limit from a region compactly inside `U` lies in the limit algebra of `U`. -/
private theorem localLimits_subset_limitNet [TopologicalSpace X] (P : HeatLimit l K G 𝓗)
    (𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i)) (U : Set X) :
    P.localLimits 𝓐 U ⊆ P.limitNet 𝓐 U := by
  rw [coe_limitNet]
  exact Set.subset_centralizer_centralizer

/-- The sets of full output limits are isotone. -/
private theorem localLimits_mono [TopologicalSpace X] (P : HeatLimit l K G 𝓗)
    (𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i)) : Monotone (P.localLimits 𝓐) :=
  fun _ _ hUV _ ⟨O, hO, hc, hOU, hB⟩ ↦ ⟨O, hO, hc, hOU.trans hUV, hB⟩

/-- The limit algebras are isotone. `module: lattice-limit-net.isotone` -/
theorem limitNet_mono [TopologicalSpace X] (P : HeatLimit l K G 𝓗)
    (𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i)) : Monotone (P.limitNet 𝓐) := by
  intro U V hUV
  rw [← SetLike.coe_subset_coe, coe_limitNet, coe_limitNet]
  exact Set.centralizer_subset (Set.centralizer_subset (localLimits_mono P 𝓐 hUV))

/-- The limit algebras of disjoint sets commute if those of the stages do.
`module: lattice-limit-net.local` -/
theorem commute_of_mem_limitNet [TopologicalSpace X] [l.NeBot] (P : HeatLimit l K G 𝓗)
    (𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i))
    (h𝓐 : ∀ i, ∀ S S' : Set X, Disjoint S S' → ∀ a ∈ 𝓐 i S, ∀ b ∈ 𝓐 i S', Commute a b)
    {U V : Set X} (hUV : Disjoint U V) {a b : 𝓗 →L[ℂ] 𝓗} (ha : a ∈ P.limitNet 𝓐 U)
    (hb : b ∈ P.limitNet 𝓐 V) : Commute a b := by
  rw [← SetLike.mem_coe, coe_limitNet] at ha hb
  have h : P.localLimits 𝓐 U ⊆ Set.centralizer (P.localLimits 𝓐 V) := by
    rintro b ⟨O, -, -, hO, B, hB, hb⟩ c ⟨O', -, -, hO', C, hC, hc⟩
    refine FullOutput.unique (P := P) (B := fun i ↦ C i ∘L B i)
      ((hc.comp hb).reindex fun _ ↦ ((), ())) ?_
    have hBC (i) : C i ∘L B i = B i ∘L C i := (h𝓐 i O' O
      (hUV.symm.mono (subset_closure.trans hO') (subset_closure.trans hO)) _ (hC i) _ (hB i)).eq
    simpa only [hBC, ContinuousLinearMap.mul_def] using (hb.comp hc).reindex fun _ : Unit ↦ ((), ())
  have h' := Set.centralizer_subset (Set.centralizer_subset h)
  rw [Set.centralizer_centralizer_centralizer] at h'
  exact hb a (h' ha)

/-- Inner continuity: the limit algebra of an open set is generated by those of the open sets
compactly inside it. `module: lattice-limit-net.inner` -/
theorem coe_limitNet_eq_iUnion [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (P : HeatLimit l K G 𝓗) (𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i))
    {U : Set X} (hU : IsOpen U) :
    (P.limitNet 𝓐 U : Set (𝓗 →L[ℂ] 𝓗)) = Set.centralizer (Set.centralizer
      (⋃ (O : Set X) (_ : IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ U),
        (P.limitNet 𝓐 O : Set (𝓗 →L[ℂ] 𝓗)))) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [coe_limitNet]
    refine Set.centralizer_subset (Set.centralizer_subset ?_)
    rintro b ⟨O, hO, hc, hOU, B, hB, hb⟩
    obtain ⟨V, hV, hOV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hc hU hOU
    exact Set.mem_iUnion₂.2 ⟨V, ⟨hV, hVc, hVU⟩, P.localLimits_subset_limitNet 𝓐 V
      ⟨O, hO, hc, hOV, B, hB, hb⟩⟩
  · rw [← VonNeumannAlgebra.centralizer_centralizer (P.limitNet 𝓐 U)]
    exact Set.centralizer_subset (Set.centralizer_subset (Set.iUnion₂_subset fun O hO ↦
      P.limitNet_mono 𝓐 (subset_closure.trans hO.2.2)))

/-- If the heat limit captures the weak limits, the limit algebra of an open set is generated by the
weak limit points of contractions from the regions compactly inside it.
`module: lattice-limit-net.weak` -/
theorem CapturesWeakLimits.coe_limitNet [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {P : HeatLimit l K G 𝓗} {𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i)} [l.NeBot]
    (hP : P.CapturesWeakLimits 𝓐) {U : Set X} (hU : IsOpen U) :
    (P.limitNet 𝓐 U : Set (𝓗 →L[ℂ] 𝓗)) = Set.centralizer (Set.centralizer
      {b | ∃ O : Set X, IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ U ∧
        ∃ (l' : Filter ι) (_ : l'.NeBot) (hl' : l' ≤ l) (B : ∀ i, K i →L[ℂ] K i),
          (∀ i, B i ∈ 𝓐 i O ∧ ‖B i‖ ≤ 1) ∧ (P.comap id hl').HasWeakLimit B b}) := by
  rw [HeatLimit.coe_limitNet]
  refine Set.Subset.antisymm (Set.centralizer_centralizer_subset ?_)
    (Set.centralizer_subset (Set.centralizer_subset ?_))
  · rintro b ⟨O, hO, hc, hOU, B, hB, hb⟩
    obtain ⟨M, hM, -⟩ := hb.bound
    have hN : (0 : ℝ) < max M 1 := by positivity
    have hN' : ((max M 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
    rw [← smul_inv_smul₀ hN' b]
    refine fun c hc' ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
    refine congrArg _ (Set.subset_centralizer_centralizer ?_ c hc')
    refine ⟨O, hO, hc, hOU, l, inferInstance, le_rfl, fun i ↦ ((max M 1 : ℝ) : ℂ)⁻¹ • B i,
      fun i ↦ ⟨(𝓐 i O).smul_mem (hB i) _, norm_inv_max_smul_le (hM () i)⟩,
      (hb.smul _).hasWeakLimit⟩
  · rintro b ⟨O, hO, hc, hOU, l', _, hl', B, hB, hb⟩
    obtain ⟨V, hV, hOV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hc hU hOU
    obtain ⟨C, hC, h⟩ := hP O V hO hV hc hOV l' hl' B b hB hb
    exact ⟨V, hV, hVc, hVU, C, fun i ↦ (hC i).1, h⟩

variable [PseudoMetricSpace X] [CompactSpace X] {T : ι → Type*} [∀ i, Fintype (T i)]
  {Φ : ∀ i, LocalInteraction X (K i) (T i)} {a : ι → ℝ} {r J : ℝ} {g : ℕ}

/-- Finite propagation for the full output limits: the time translate of a limit from a region
inside `O` is a limit from a region inside `U`. The evolution with the terms in a neighbourhood of
the region stands in for the full one. -/
private theorem timeTranslate_mem_localLimits
    (hΦ : LocalInteraction.IsUniformlyLocal Φ l a r J g)
    (P : HeatLimit l K G 𝓗) {θ : ℝ} (hθ : 0 < θ) (e : ι → ℝ)
    (hP : ∀ i, P.heat i = NormedSpace.exp
      (-θ • ((Φ i).hamiltonian Set.univ - (e i : ℂ) • (1 : K i →L[ℂ] K i))))
    {O U : Set X} (hU : IsOpen U) (t : ℝ)
    (hOU : Metric.cthickening (2 * Real.exp 1 * r * g * J * |t|) O ⊆ U) {b : 𝓗 →L[ℂ] 𝓗}
    (hb : b ∈ P.localLimits (fun i ↦ (Φ i).alg) O) :
    timeTranslate P.limitHeat (t / θ) b ∈ P.localLimits (fun i ↦ (Φ i).alg) U := by
  obtain ⟨O₁, -, -, hO₁, B, hB, hb⟩ := hb
  obtain ⟨M, hM, -⟩ := hb.bound
  obtain ⟨ℓ, hℓ, hℓU⟩ := Metric.exists_gt_cthickening_subset hU
    ((Metric.cthickening_subset_of_subset _ (subset_closure.trans hO₁)).trans hOU)
  have hℓ0 : 0 < ℓ := by
    have := hΦ.range_pos
    have := hΦ.strength_pos
    exact lt_of_le_of_lt (by positivity) hℓ
  let V := Metric.thickening ℓ O₁
  refine ⟨V, Metric.isOpen_thickening, isClosed_closure.isCompact,
    (Metric.closure_thickening_subset_cthickening ℓ O₁).trans hℓU,
    fun i ↦ (Φ i).evolution V t (B i), fun i ↦ (Φ i).evolution_mem V t
      ((Φ i).alg.monotone (Metric.self_subset_thickening hℓ0 O₁) (hB i)), ?_⟩
  have hτ : P.FullOutput (fun (_ : Unit) i ↦ (Φ i).evolution Set.univ t (B i))
      (fun _ ↦ timeTranslate P.limitHeat (t / θ) b) := by
    have h := (hb.timeTranslate |t / θ|).reindex
      fun _ : Unit ↦ ((), ⟨t / θ, neg_abs_le _, le_abs_self _⟩)
    convert h using 3 with _ i
    have h0 := P.heat_nonneg i
    rw [hP i] at h0 ⊢
    rw [timeTranslate_exp_neg_smul ((Φ i).isSelfAdjoint_hamiltonian _) h0,
      mul_div_cancel₀ t hθ.ne']
    rfl
  refine hτ.of_tendsto_norm_sub (M := M)
    (fun i ↦ ((Φ i).norm_evolution _ _ _).trans_le (hM () i)) ?_
  have hN : (0 : ℝ) < max M 1 := by positivity
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hΦ.eventually_norm_evolution_sub_lt O₁ V (ℓ := ℓ) (fun x hx y hy ↦ by
    by_contra! h
    exact hy (Metric.mem_thickening_iff.2 ⟨x, hx, dist_comm x y ▸ h⟩)) hℓ (div_pos hε hN)] with i hi
  have h := hi t le_rfl (((max M 1 : ℝ) : ℂ)⁻¹ • B i) (((Φ i).alg O₁).smul_mem (hB i) _)
    (norm_inv_max_smul_le (hM () i))
  rw [LocalInteraction.evolution_smul, LocalInteraction.evolution_smul, ← smul_sub, norm_smul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le, inv_mul_eq_div,
    div_lt_div_iff_of_pos_right hN] at h
  rwa [dist_zero_right, norm_norm]

/-- Finite propagation: if the closed `v|t|`-neighbourhood of `O` lies in the open set `U`, with
`v = 2 e r g J`, the limit dynamics at time `t` carries the limit algebra of `O` into that of `U`.
The heats belong to inverse temperature `θ` and the time unit of the heat limit is `θ`.
`module: lattice-limit-net.propagation` -/
theorem timeTranslate_mem_limitNet (hΦ : LocalInteraction.IsUniformlyLocal Φ l a r J g)
    (P : HeatLimit l K G 𝓗) {θ : ℝ} (hθ : 0 < θ) (e : ι → ℝ)
    (hP : ∀ i, P.heat i = NormedSpace.exp
      (-θ • ((Φ i).hamiltonian Set.univ - (e i : ℂ) • (1 : K i →L[ℂ] K i))))
    {O U : Set X} (hU : IsOpen U) (t : ℝ)
    (hOU : Metric.cthickening (2 * Real.exp 1 * r * g * J * |t|) O ⊆ U) {b : 𝓗 →L[ℂ] 𝓗}
    (hb : b ∈ P.limitNet (fun i ↦ (Φ i).alg) O) :
    timeTranslate P.limitHeat (t / θ) b ∈ P.limitNet (fun i ↦ (Φ i).alg) U := by
  obtain ⟨c, hc⟩ := exists_mulEquiv_eq_timeTranslate P.limitHeat_nonneg P.limitHeat_le_one
    P.limitHeat_injective (t / θ)
  rw [← SetLike.mem_coe, coe_limitNet] at hb ⊢
  rw [← hc]
  have h := Set.mem_image_of_mem c hb
  rw [Set.image_centralizer, Set.image_centralizer] at h
  refine Set.centralizer_subset (Set.centralizer_subset ?_) h
  rintro _ ⟨b, hb, rfl⟩
  exact (hc b).symm ▸ timeTranslate_mem_localLimits hΦ P hθ e hP hU t hOU hb

/-- A weak limit of contractions from `O` is the full output limit of contractions from every open
set that contains the closure of `O`. `module: lattice-limit-net.collar` -/
theorem exists_fullOutput_of_hasWeakLimit
    (hΦ : LocalInteraction.IsUniformlyLocal Φ l a r J g)
    (P : HeatLimit l K G 𝓗) {θ : ℝ} (hθ : 0 < θ) (e : ι → ℝ)
    (hP : ∀ i, P.heat i = NormedSpace.exp
      (-θ • ((Φ i).hamiltonian Set.univ - (e i : ℂ) • (1 : K i →L[ℂ] K i))))
    {O U : Set X} (hU : IsOpen U) (hOU : closure O ⊆ U) (B : ∀ i, K i →L[ℂ] K i)
    (hB : ∀ i, B i ∈ (Φ i).alg O ∧ ‖B i‖ ≤ 1) (b : 𝓗 →L[ℂ] 𝓗) (hw : P.HasWeakLimit B b) :
    ∃ C : ∀ i, K i →L[ℂ] K i, (∀ i, C i ∈ (Φ i).alg U ∧ ‖C i‖ ≤ 1) ∧
      P.FullOutput (fun _ : Unit ↦ C) (fun _ ↦ b) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.exists_gt_cthickening_subset (δ := 0) hU
    (by rwa [Metric.cthickening_zero])
  have hℓ : ∀ x ∈ O, ∀ y ∉ U, δ ≤ dist x y := fun x hx y hy ↦ by
    by_contra! h
    exact hy (hδU (Metric.mem_cthickening_of_dist_le y x δ O hx (dist_comm x y ▸ h.le)))
  set v := 2 * Real.exp 1 * r * g * J
  have hv0 : 0 ≤ v := by
    have := hΦ.range_pos
    have := hΦ.strength_pos
    positivity
  refine P.exists_fullOutput_of_average (fun i ↦ (Φ i).alg U) (fun i ↦
    (Subalgebra.toSubmodule ((Φ i).alg U).toSubalgebra).isClosed_of_finiteDimensional) B
    (fun i ↦ (hB i).2) b hw (s₀ := δ / (θ * (v + 1))) (by positivity) fun s hs hs' ↦ ?_
  refine ⟨fun i ↦ ⨍ u in Set.Icc (-s) s, (Φ i).evolution U (θ * u) (B i), fun i ↦
    (Φ i).average_evolution_mem ((Φ i).alg.monotone (subset_closure.trans hOU) (hB i).1) (hB i).2
      θ hs, ?_⟩
  have hvs : v * (θ * s) < δ := by
    rw [lt_div_iff₀ (by positivity)] at hs'
    nlinarith [mul_pos hθ hs]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hΦ.eventually_norm_evolution_sub_lt O U hℓ hvs (half_pos hε)] with i hi
  rw [dist_zero_right, norm_norm]
  exact ((Φ i).norm_smearedProbe_sub_average_le (P.heat_nonneg i) (P.heat_le_one i)
    (P.heat_injective i) hθ (hP i) hs fun u hu ↦ (hi u hu _ (hB i).1 (hB i).2).le).trans_lt
      (half_lt_self hε)

end Net

end HeatLimit

/-- The time unit of a heat: for a diagonal Hamiltonian the translate by `t / θ` under the heat at
inverse temperature `θ` is the translate by `t` under the heat at inverse temperature one. -/
private theorem timeTranslate_div_of_diagonal {S : Type*} {E : S → ℝ} (hE : ∀ k, 0 ≤ E k) {θ : ℝ}
    (hθ : 0 < θ) {Q R : lp (fun _ : S ↦ ℂ) 2 →L[ℂ] lp (fun _ : S ↦ ℂ) 2}
    (hQ : ∀ k, Q (ell2Basis S k) = (Real.exp (-E k) : ℂ) • ell2Basis S k)
    (hR : ∀ k, R (ell2Basis S k) = (Real.exp (-θ * E k) : ℂ) • ell2Basis S k) (t : ℝ)
    (b : lp (fun _ : S ↦ ℂ) 2 →L[ℂ] lp (fun _ : S ↦ ℂ) 2) :
    timeTranslate R (t / θ) b = timeTranslate Q t b := by
  have key {θ : ℝ} (hθ : 0 < θ) {R : lp (fun _ : S ↦ ℂ) 2 →L[ℂ] lp (fun _ : S ↦ ℂ) 2}
      (hR : ∀ k, R (ell2Basis S k) = (Real.exp (-θ * E k) : ℂ) • ell2Basis S k) (s : ℝ) (k : S) :
      stripUnitary R (s / θ) (ell2Basis S k) =
        Complex.exp ((s * E k : ℝ) * Complex.I) • ell2Basis S k := by
    rw [stripUnitary_apply_of_apply_eq_smul R
      ((ell2Basis S).nonneg_of_apply_eq_smul (fun k ↦ (Real.exp_pos _).le) hR)
      ((ell2Basis S).le_one_of_apply_eq_smul (fun k ↦ Real.exp_le_one_iff.2 <|
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hθ.le) (hE k)) hR)
      ((ell2Basis S).injective_of_apply_eq_smul
        (fun k ↦ Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hR) _ (Real.exp_pos _) _ (hR k),
      Real.log_exp]
    have hθ' : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hθ.ne'
    congr 2
    push_cast
    field_simp
  have h (s : ℝ) : stripUnitary R (s / θ) = stripUnitary Q s := (ell2Basis S).ext_clm fun k ↦ by
    rw [key hθ hR, ← div_one s, key one_pos (fun k ↦ by rw [hQ, neg_one_mul]), div_one]
  rw [timeTranslate, timeTranslate, h, ← neg_div, h]

/-- **From a lattice model to a net.** Let local interactions on a compact metric space have range
`r * a n`, strength `J / a n`, at most `g` overlaps, a mesh `a n → 0` and a total strength that
grows less than exponentially in `1 / a n`. Let `e n` be the lowest energy and let the heat traces
of the shifted Hamiltonians be bounded at one inverse temperature `β`.

Then there are a subsequence `φ`, a limit space with an orthonormal basis of energies `E k ≥ 0`,
one of them zero, and an assignment `𝓜` of von Neumann algebras on it such that
* at every `t > β` the heats of the subsequence converge in trace norm to `exp (-t D)`, where `D`
  is the diagonal operator of the energies, in one comparison of the spaces, and `𝓜 U` is generated
  by the full output limits of the lattice algebras of regions compactly inside `U`; every weak
  limit point of contractions of a region is such a full output limit from every larger region;
* `𝓜` is isotone, local and inner continuous;
* the dynamics has finite propagation: `exp (i t D) 𝓜 O exp (-i t D) ⊆ 𝓜 U` if `U` is open and
  contains the closed `v|t|`-neighbourhood of `O`, where `v = 2 e r g J`.

What it does not say. The limit may consist of scalars and the space may be one-dimensional. The
limit may be concentrated at one point; no symmetry and no uniqueness of the vacuum is claimed. The
limit is not identified and depends on the subsequence. The bound on the heat traces is a
hypothesis. The estimates for the lattice models of the uniform inverse theorem do not give these
bounds, so the theorem is not claimed for them.
`module: lattice-limit-net.main` -/
theorem exists_lattice_limit_net {X : Type*} [MetricSpace X] [CompactSpace X] {K T : ℕ → Type*}
    [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
    [∀ n, FiniteDimensional ℂ (K n)] [∀ n, Fintype (T n)]
    (Φ : ∀ n, LocalInteraction X (K n) (T n)) {a : ℕ → ℝ} {r J : ℝ} {g : ℕ}
    (hΦ : LocalInteraction.IsUniformlyLocal Φ atTop a r J g) (e : ℕ → ℝ)
    (he : ∀ n, (e n : ℂ) • (1 : K n →L[ℂ] K n) ≤ (Φ n).hamiltonian Set.univ)
    (hground : ∀ n, ∃ ξ, ξ ≠ 0 ∧ (Φ n).hamiltonian Set.univ ξ = (e n : ℂ) • ξ)
    {β Z : ℝ} (hβ : 0 < β)
    (hZ : ∀ n, (LinearMap.trace ℂ (K n) (NormedSpace.exp
      (-β • ((Φ n).hamiltonian Set.univ - (e n : ℂ) • (1 : K n →L[ℂ] K n))) :
        K n →L[ℂ] K n)).re ≤ Z) :
    ∃ (φ : ℕ → ℕ) (S : Set ℕ) (E : S → ℝ) (Q : lp (fun _ : S ↦ ℂ) 2 →L[ℂ] lp (fun _ : S ↦ ℂ) 2)
      (j : ∀ n, K (φ n) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (J' : lp (fun _ : S ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (𝓜 : Set X → VonNeumannAlgebra (lp (fun _ : S ↦ ℂ) 2)),
      StrictMono φ ∧ (∀ k, 0 ≤ E k) ∧ (∃ k, E k = 0) ∧
      (∀ k, J' (ell2Basis S k) = ell2Basis ℕ k) ∧
      (∀ k, Q (ell2Basis S k) = (Real.exp (-E k) : ℂ) • ell2Basis S k) ∧
      (∀ t : ℝ, β < t → ∃ P : HeatLimit atTop (fun n ↦ K (φ n)) (lp (fun _ : ℕ ↦ ℂ) 2)
          (lp (fun _ : S ↦ ℂ) 2),
        (∀ n, P.heat n = NormedSpace.exp
          (-t • ((Φ (φ n)).hamiltonian Set.univ - (e (φ n) : ℂ) • (1 : K (φ n) →L[ℂ] K (φ n))))) ∧
        (∀ k, P.limitHeat (ell2Basis S k) = (Real.exp (-t * E k) : ℂ) • ell2Basis S k) ∧
        P.emb = j ∧ P.limitEmb = J' ∧
        P.limitNet (fun n ↦ (Φ (φ n)).alg) = 𝓜 ∧
        P.CapturesWeakLimits (fun n ↦ (Φ (φ n)).alg)) ∧
      Monotone 𝓜 ∧
      (∀ U V, Disjoint U V → ∀ b ∈ 𝓜 U, ∀ c ∈ 𝓜 V, Commute b c) ∧
      (∀ U, IsOpen U →
        (𝓜 U : Set (lp (fun _ : S ↦ ℂ) 2 →L[ℂ] lp (fun _ : S ↦ ℂ) 2)) =
          Set.centralizer (Set.centralizer (⋃ (O : Set X) (_ : IsOpen O ∧ closure O ⊆ U),
            (𝓜 O : Set (lp (fun _ : S ↦ ℂ) 2 →L[ℂ] lp (fun _ : S ↦ ℂ) 2))))) ∧
      ∀ (O U : Set X) (t : ℝ), IsOpen U →
        Metric.cthickening (2 * Real.exp 1 * r * g * J * |t|) O ⊆ U →
          ∀ b ∈ 𝓜 O, timeTranslate Q t b ∈ 𝓜 U := by
  have hβ' : β < β + 1 := by linarith
  -- The first subsequence: the heats converge at every `t > β`.
  obtain ⟨φ₁, S, E, j, J', hφ₁, hE, hE0, hJ', hP⟩ := exists_subseq_heatLimit
    (fun n ↦ (Φ n).hamiltonian Set.univ - (e n : ℂ) • (1 : K n →L[ℂ] K n))
    (fun n ↦ sub_nonneg.2 (he n))
    (fun n ↦ (hground n).imp fun ξ hξ ↦ ⟨hξ.1, by simp [hξ.2]⟩) hβ hZ
  obtain ⟨P₁, hheat₁, hlim₁, rfl, rfl⟩ := hP (β + 1) hβ'
  -- The second subsequence: weak limit points of a countable basis of regions are limits.
  let κ := {f : Set (Set X) // f.Finite ∧ f ⊆ TopologicalSpace.countableBasis X}
  have : Countable κ :=
    (Set.countable_ofPred_finite_subset (TopologicalSpace.countable_countableBasis X)).to_subtype
  obtain ⟨φ₂, hφ₂, hsel⟩ := P₁.exists_subseq_hasWeakLimit (κ := κ)
    (fun f n ↦ {A | A ∈ (Φ (φ₁ n)).alg (⋃₀ f.1) ∧ ‖A‖ ≤ 1})
    (fun f n ↦ ⟨0, zero_mem _, by simp⟩) (fun f n A hA ↦ hA.2)
  let P := P₁.comap φ₂ hφ₂.tendsto_atTop
  have hΦ' : LocalInteraction.IsUniformlyLocal (fun n ↦ Φ (φ₁ (φ₂ n))) atTop
      (fun n ↦ a (φ₁ (φ₂ n))) r J g :=
    hΦ.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hheat (n) : P.heat n = NormedSpace.exp (-(β + 1) •
      ((Φ (φ₁ (φ₂ n))).hamiltonian Set.univ - (e (φ₁ (φ₂ n)) : ℂ) • 1)) := hheat₁ (φ₂ n)
  have hcap : P.CapturesWeakLimits (fun n ↦ (Φ (φ₁ (φ₂ n))).alg) := by
    intro O U hO hU hc hOU l' _ hl' B b hB hb
    obtain ⟨V, hV, hOV, hVU, -⟩ := exists_open_between_and_isCompact_closure hc hU hOU
    obtain ⟨f, hf, hfB, hOf, hfV⟩ := (TopologicalSpace.isBasis_countableBasis X)
      |>.exists_finite_sUnion_between hc hV hOV
    obtain ⟨C, hC, hCb⟩ := hsel ⟨f, hf, hfB⟩ l' hl' B b
      (fun n ↦ ⟨(Φ _).alg.monotone (subset_closure.trans hOf) (hB n).1, (hB n).2⟩) hb
    exact HeatLimit.exists_fullOutput_of_hasWeakLimit hΦ' P (by linarith) _ hheat hU
      ((closure_mono hfV).trans hVU) C hC b hCb
  obtain ⟨Q, hQ⟩ := (ell2Basis S).exists_apply_eq_smul
    (a := fun k ↦ (Real.exp (-E k) : ℂ)) zero_le_one fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hE k))
  refine ⟨φ₁ ∘ φ₂, S, E, Q, P.emb, P.limitEmb, P.limitNet fun n ↦ (Φ (φ₁ (φ₂ n))).alg,
    hφ₁.comp hφ₂, hE, hE0, hJ', hQ, fun t ht ↦ ?_, P.limitNet_mono _, ?_, fun U hU ↦ ?_, ?_⟩
  · obtain ⟨P₂, hheat₂, hlim₂, hj, hJ⟩ := hP t ht
    have hj' : (P₂.comap φ₂ hφ₂.tendsto_atTop).emb = P.emb := funext fun n ↦ congrFun hj (φ₂ n)
    exact ⟨P₂.comap φ₂ hφ₂.tendsto_atTop, fun n ↦ hheat₂ (φ₂ n), hlim₂, hj', hJ,
      HeatLimit.limitNet_congr hj' hJ, hcap.congr hj'.symm hJ.symm⟩
  · exact fun U V hUV b hb c hc ↦
      P.commute_of_mem_limitNet _ (fun n ↦ (Φ (φ₁ (φ₂ n))).commute) hUV hb hc
  · rw [P.coe_limitNet_eq_iUnion _ hU]
    simp only [isClosed_closure.isCompact, true_and]
  · intro O U t hU hOU b hb
    rw [← timeTranslate_div_of_diagonal hE (R := P.limitHeat) (θ := β + 1) (by linarith) hQ hlim₁]
    exact HeatLimit.timeTranslate_mem_limitNet hΦ' P (by linarith) _ hheat hU t hOU hb

end CftAnyons
