/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LimitNet
public import Mathlib.Topology.Instances.Real.Lemmas
import CftAnyons.ForMathlib.FiniteBicommutant
import CftAnyons.ForMathlib.MonotoneClosedSets
import CftAnyons.ForMathlib.WotSecondCountableBall
import CftAnyons.Results.Limits.LatticeLimitNet
import CftAnyons.Results.Limits.RecoverableCommutant
import CftAnyons.Results.Nets.HeatSeparability

/-! # Duality of the limit net at almost every level -/

@[expose] public section

open Filter
open scoped Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- A weak limit point of contractions from the commutants of the stage algebras of `{h > s}` is a
local limit of `{h < u}`, if these commutants are eventually the algebras of `{h < s}` and `s < u`
(step ⟨1⟩4). -/
private theorem HeatLimit.mem_localLimits_of_hasWeakLimit {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {P : HeatLimit l K G 𝓗} {𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i)}
    (hP : P.CapturesWeakLimits 𝓐) {h : X → ℝ} (hh : Continuous h) {s u : ℝ} (hsu : s < u)
    (hdual : ∀ᶠ i in l, Set.centralizer (𝓐 i {x | h x < s} : Set (K i →L[ℂ] K i)) =
      𝓐 i {x | s < h x}) {l' : Filter ι} [l'.NeBot] (hl' : l' ≤ l) {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗}
    (hC : ∀ i, C i ∈ Set.centralizer (𝓐 i {x | s < h x} : Set (K i →L[ℂ] K i)) ∧ ‖C i‖ ≤ 1)
    (hc : (P.comap id hl').HasWeakLimit C c) : c ∈ P.localLimits 𝓐 {x | h x < u} := by
  classical
  have hcl {a b : ℝ} (hab : a < b) : closure {x | h x < a} ⊆ {x | h x < b} :=
    (closure_lt_subset_le hh continuous_const).trans fun _ hx ↦ lt_of_le_of_lt hx hab
  have hop (a : ℝ) : IsOpen {x | h x < a} := isOpen_lt hh continuous_const
  obtain ⟨s', hs, hu⟩ := exists_between hsu
  -- Where the duality of the stage fails, the operator is replaced by zero.
  let C' (i : ι) : K i →L[ℂ] K i := if C i ∈ 𝓐 i {x | h x < s} then C i else 0
  have hC' (i : ι) : C' i ∈ 𝓐 i {x | h x < s} ∧ ‖C' i‖ ≤ 1 := by
    by_cases hi : C i ∈ 𝓐 i {x | h x < s}
    · simpa only [C', ite_eq_left hi] using ⟨hi, (hC i).2⟩
    · simpa only [C', ite_eq_right hi, norm_zero] using ⟨zero_mem _, zero_le_one⟩
  have he : ∀ᶠ i in l', C i = C' i := by
    filter_upwards [hl' hdual] with i hi
    have hm := (hC i).1
    rw [← hi, StarSubalgebra.centralizer_centralizer_eq] at hm
    exact (ite_eq_left hm).symm
  have hc' : (P.comap id hl').HasWeakLimit C' c := fun ξ η ↦
    (hc ξ η).congr' (he.mono fun i hi ↦ by simp only [id, hi])
  obtain ⟨B, hB, hBc⟩ := hP _ _ (hop s) (hop s') isClosed_closure.isCompact (hcl hs) l' hl' C' c
    hC' hc'
  exact ⟨_, hop s', isClosed_closure.isCompact, hcl hu, B, fun i ↦ (hB i).1, hBc⟩

/-- Let a heat limit capture the weak limits and let `h` be a continuous function on a compact
space. If for a dense set of levels `s` the stage algebra of `{h > s}` is the commutant of that of
`{h < s}`, eventually along the filter, then at every level `t` the commutant of the limit algebra
of `{h > t}` lies between the limit algebras of `{h < t}` and of `{h < u}`, for every `u > t`.
`module: lattice-limit-duality.inclusions` -/
theorem HeatLimit.limitNet_le_commutant_and_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [l.NeBot] (P : HeatLimit l K G 𝓗)
    (𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i))
    (hcomm : ∀ i, ∀ S S' : Set X, Disjoint S S' → ∀ a ∈ 𝓐 i S, ∀ b ∈ 𝓐 i S', Commute a b)
    (hP : P.CapturesWeakLimits 𝓐) {h : X → ℝ} (hh : Continuous h) {D : Set ℝ} (hD : Dense D)
    (hdual : ∀ s ∈ D, ∀ᶠ i in l, Set.centralizer (𝓐 i {x | h x < s} : Set (K i →L[ℂ] K i)) =
      𝓐 i {x | s < h x}) (t : ℝ) :
    P.limitNet 𝓐 {x | h x < t} ≤ (P.limitNet 𝓐 {x | t < h x}).commutant ∧
      ∀ u : ℝ, t < u → (P.limitNet 𝓐 {x | t < h x}).commutant ≤ P.limitNet 𝓐 {x | h x < u} := by
  refine ⟨fun a ha ↦ VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb ↦ ?_, fun u htu ↦ ?_⟩
  · exact (P.commute_of_mem_limitNet 𝓐 hcomm
      (Set.disjoint_left.mpr fun x (hx : h x < t) (hx' : t < h x) ↦ lt_asymm hx hx') ha hb).symm
  obtain ⟨s, hsD, hts, hsu⟩ := hD.exists_between htu
  rw [← SetLike.coe_subset_coe, VonNeumannAlgebra.coe_commutant, P.coe_limitNet 𝓐 {x | h x < u}]
  refine Set.centralizer_subset fun a ha ↦ ?_
  -- An operator that commutes with the weak limit points is recoverable, so it is a local limit.
  obtain ⟨A, hA, hAa⟩ := (P.exists_fullOutput_iff_forall_commute (𝓐 · {x | s < h x}) a).mpr
    fun l' _ hl' C c hC hc ↦
      ha c (HeatLimit.mem_localLimits_of_hasWeakLimit hP hh hsu (hdual s hsD) hl' hC hc)
  rw [P.coe_limitNet]
  exact Set.subset_centralizer_centralizer ⟨_, isOpen_lt continuous_const hh,
    isClosed_closure.isCompact, (closure_lt_subset_le continuous_const hh).trans
      fun _ hx ↦ lt_of_lt_of_le hts hx, A, hA, hAa⟩

/-- Let a heat limit capture the weak limits and let `h` be a continuous function on a compact
space. If for a dense set of levels `s` the stage algebra of `{h > s}` is the commutant of that of
`{h < s}`, eventually along the filter, then the limit algebras of `{h < t}` and `{h > t}` are
commutants of each other for all but countably many `t`. `module: lattice-limit-duality.levels` -/
theorem HeatLimit.countable_setOf_limitNet_ne_commutant {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [l.NeBot] (P : HeatLimit l K G 𝓗)
    (𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i))
    (hcomm : ∀ i, ∀ S S' : Set X, Disjoint S S' → ∀ a ∈ 𝓐 i S, ∀ b ∈ 𝓐 i S', Commute a b)
    (hP : P.CapturesWeakLimits 𝓐) {h : X → ℝ} (hh : Continuous h) {D : Set ℝ} (hD : Dense D)
    (hdual : ∀ s ∈ D, ∀ᶠ i in l, Set.centralizer (𝓐 i {x | h x < s} : Set (K i →L[ℂ] K i)) =
      𝓐 i {x | s < h x}) :
    {t : ℝ | P.limitNet 𝓐 {x | h x < t} ≠ (P.limitNet 𝓐 {x | t < h x}).commutant}.Countable := by
  have := separableSpace_of_extendedTraceNorm_ne_top P.limitHeat_nonneg P.limitHeat_injective
    P.extendedTraceNorm_limitHeat_ne_top
  have := ContinuousLinearMapWOT.secondCountableTopology_equiv_symm_closedBall (H := 𝓗) 1
  -- The unit balls of the limit algebras of `{h < t}`, with the weak operator topology.
  let F (t : ℝ) : Set (_root_.ContinuousLinearMapWOT.equiv.symm ''
      Metric.closedBall (0 : 𝓗 →L[ℂ] 𝓗) 1 : Set (𝓗 →WOT[ℂ] 𝓗)) :=
    {T | T.1.toCLM ∈ P.limitNet 𝓐 {x | h x < t}}
  have hF : Monotone F := fun t u htu T hT ↦
    P.limitNet_mono 𝓐 (fun x hx ↦ lt_of_lt_of_le hx htu) hT
  have hc (t : ℝ) : IsClosed (F t) := by
    have := ContinuousLinearMapWOT.isClosed_preimage_toCLM_centralizer
      (Set.centralizer (P.localLimits 𝓐 {x | h x < t}))
    rw [← P.coe_limitNet] at this
    exact this.preimage continuous_subtype_val
  refine Set.Countable.mono ?_ (hF.countable_setOf_ne_iInter_Ioi hc)
  refine fun t ht he ↦ ht ?_
  obtain ⟨h₁, h₂⟩ := P.limitNet_le_commutant_and_le 𝓐 hcomm hP hh hD hdual t
  refine le_antisymm h₁ fun b hb ↦ ?_
  -- Rescale `b` into the unit ball.
  obtain rfl | hb0 := eq_or_ne b 0
  · exact zero_mem _
  have hn : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hb0
  have hball : (‖b‖ : ℂ)⁻¹ • b ∈ Metric.closedBall (0 : 𝓗 →L[ℂ] 𝓗) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0)]
  have hmem : (⟨_, _, hball, rfl⟩ : (_root_.ContinuousLinearMapWOT.equiv.symm ''
      Metric.closedBall (0 : 𝓗 →L[ℂ] 𝓗) 1 : Set (𝓗 →WOT[ℂ] 𝓗))) ∈ F t := by
    rw [he]
    exact Set.mem_iInter₂.mpr fun u hu ↦
      (P.limitNet 𝓐 {x | h x < u}).toStarSubalgebra.smul_mem (h₂ u hu hb) _
  have := (P.limitNet 𝓐 {x | h x < t}).toStarSubalgebra.smul_mem hmem (‖b‖ : ℂ)
  exact smul_inv_smul₀ hn b ▸ this

end CftAnyons
