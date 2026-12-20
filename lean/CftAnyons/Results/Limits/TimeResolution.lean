/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.ForMathlib.CfcEigenvector
public import CftAnyons.ForMathlib.DensePointwiseLimit
public import CftAnyons.ForMathlib.FourierDilation
public import CftAnyons.Results.Limits.HeatFunctions
public import CftAnyons.Results.Limits.SmearedProbe
public import CftAnyons.Results.Limits.TraceInBases

/-! # One vanishing time resolution projects onto the physical space

Along a heat limit over `ℕ`, let `f` be an integrable function of integral one. The time averages of
the stage evolutions against `t ↦ ε⁻¹ f (t / ε)` converge strongly to the projection `J J†` onto the
limit space, for every sequence of widths `ε k → 0` that is not smaller than one fixed sequence.

At width `ε` the average is the continuous function `y ↦ F (ε log y)` of the heat, where `F` is the
Fourier integral of `f`. These functions form a compact family for `ε` in a compact subset of
`(0, ∞)`, so that they converge in norm uniformly in the width. A diagonal choice gives the widths.
On the limit space the averages tend strongly to the identity as `ε → 0`, because `F 0 = 1`.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped InnerProduct

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- The Fourier integral of `f` with the kernel `exp (-i t w)`. -/
private noncomputable def transform (f : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ t, f t * Complex.exp (-(t * w) * Complex.I)

/-- `g` is the family of symbols of the kernels `t ↦ ε⁻¹ f (t / ε)`. -/
private structure IsSymbolFamily (f : ℝ → ℂ) (g : ℝ → C(Set.Icc (0 : ℝ) 1, ℂ)) : Prop where
  zero (ε : ℝ) : g ε 0 = 0
  apply {ε : ℝ} (hε : 0 < ε) (y : Set.Icc (0 : ℝ) 1) (hy : 0 < (y : ℝ)) :
    g ε y = transform f (ε * Real.log y)

private theorem integrable_dilation {f : ℝ → ℂ} (hf : Integrable f) (ε : ℝ) :
    Integrable fun t : ℝ ↦ (ε : ℂ)⁻¹ * f (t / ε) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  · exact (hf.comp_div hε).const_mul _

/-- Step <1>3: the symbols exist. -/
private theorem exists_isSymbolFamily {f : ℝ → ℂ} (hf : Integrable f) :
    ∃ g, IsSymbolFamily f g := by
  choose g hg0 hg using fun ε : ℝ ↦ exists_smearing_symbol _ (integrable_dilation hf ε) 0
  refine ⟨g, hg0, fun {ε} hε y hy ↦ ?_⟩
  rw [hg ε y hy, transform, ← integral_inv_mul_comp_div_mul_exp f hε]
  simp only [Complex.ofReal_zero, zero_add]

namespace IsSymbolFamily

variable {f : ℝ → ℂ} {g : ℝ → C(Set.Icc (0 : ℝ) 1, ℂ)}

/-- Step <1>3: the symbols are bounded by the `L¹` norm. -/
private theorem norm_apply_le (hg : IsSymbolFamily f g) {ε : ℝ} (hε : 0 < ε)
    (y : Set.Icc (0 : ℝ) 1) : ‖g ε y‖ ≤ ∫ t, ‖f t‖ := by
  rcases y.2.1.eq_or_lt with hy | hy
  · rw [show y = 0 from Subtype.ext hy.symm, hg.zero, norm_zero]
    positivity
  · rw [hg.apply hε y hy]
    exact norm_integral_mul_exp_le f _

/-- Step <1>4: the symbol depends continuously on the width. -/
private theorem continuousOn (hg : IsSymbolFamily f g) (hf : Integrable f) :
    ContinuousOn g (Set.Ioi 0) := by
  refine fun a (ha : 0 < a) ↦ ContinuousAt.continuousWithinAt
    (Metric.tendsto_nhds.mpr fun η hη ↦ ?_)
  filter_upwards [hf.continuous_integral_mul_exp.eventually_forall_dist_comp_mul_lt
    (tendsto_integral_mul_exp_cocompact f) ha hη, eventually_gt_nhds ha] with ε hε hε0
  refine (ContinuousMap.dist_lt_iff hη).mpr fun y ↦ ?_
  rcases y.2.1.eq_or_lt with hy | hy
  · rwa [show y = 0 from Subtype.ext hy.symm, hg.zero, hg.zero, dist_self]
  · rw [hg.apply hε0 y hy, hg.apply ha y hy]
    exact hε _

/-- Step <1>6: the average of the evolution is the symbol of the heat. -/
private theorem integral_eq (hg : IsSymbolFamily f g) (hf : Integrable f)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) (hinj : Function.Injective Q)
    (hT : extendedTraceNorm Q ≠ ⊤) {ε : ℝ} (hε : 0 < ε) (ψ : H) :
    ∫ t, ((ε : ℂ)⁻¹ * f (t / ε)) • stripUnitary Q t ψ =
      cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (g ε) z.re) Q ψ := by
  have h := (smearedProbe_apply_eigenvector Q h0 h1 hinj hT _ (integrable_dilation hf ε) 0 (g ε)
    fun y hy ↦ ?_).1 ψ
  · simpa using h.2
  · rw [hg.apply hε y hy, transform, ← integral_inv_mul_comp_div_mul_exp f hε]
    simp only [Complex.ofReal_zero, zero_add]

/-- Step <1>9: the symbols of a heat of finite trace norm tend strongly to the identity. -/
private theorem tendsto_cfc_apply (hg : IsSymbolFamily f g) (hf : Integrable f)
    (hf1 : ∫ u, f u = 1) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X : H →L[ℂ] H} (h0 : 0 ≤ X) (h1 : X ≤ 1) (hinj : Function.Injective X)
    (hT : extendedTraceNorm X ≠ ⊤) (ξ : H) :
    Tendsto (fun ε ↦ cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (g ε) z.re) X ξ)
      (𝓝[>] 0) (𝓝 ξ) := by
  have : IsStarNormal X := (IsSelfAdjoint.of_nonneg h0).isStarNormal
  set A : ℝ → H →L[ℂ] H := fun ε ↦ cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (g ε) z.re) X
  have hC : 0 ≤ ∫ t, ‖f t‖ := by positivity
  have hA {ε : ℝ} (hε : 0 < ε) : ‖A ε‖ ≤ ∫ t, ‖f t‖ :=
    norm_cfc_le hC fun z _ ↦ hg.norm_apply_le hε _
  suffices h : Tendsto (fun ε ↦ A ε ξ - ξ) (𝓝[>] 0) (𝓝 0) by simpa using h.add_const ξ
  refine (dense_span_eigenvectors_of_extendedTraceNorm X h0 h1 hinj hT
    ).tendsto_nhds_const_of_eventually_dist_le (f := fun ε ξ ↦ A ε ξ - ξ) (K := (∫ t, ‖f t‖) + 1)
    (by positivity) ?_ ?_ ξ
  · filter_upwards [self_mem_nhdsWithin] with ε hε x x'
    rw [dist_eq_norm, dist_eq_norm, show A ε x - x - (A ε x' - x') = A ε (x - x') - (x - x') by
      rw [map_sub]; abel, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left ((A ε).le_of_opNorm_le (hA hε) _) _)
  · intro ζ hζ
    induction hζ using Submodule.span_induction with
    | mem ζ hζ =>
      obtain ⟨y, hy, hy1, hζ⟩ := hζ
      have hF : Tendsto (fun ε : ℝ ↦ transform f (ε * Real.log y)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous fun ε : ℝ ↦ transform f (ε * Real.log y) :=
          hf.continuous_integral_mul_exp.comp (continuous_mul_const _)
        have := hc.tendsto 0
        simp only [transform, zero_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
          mul_one, hf1] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hlim := (hF.smul_const ζ).sub_const ζ
      rw [one_smul, sub_self] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hgc : Continuous fun z : ℂ ↦ Set.IccExtend zero_le_one (g ε) z.re :=
        (g ε).continuous.Icc_extend'.comp Complex.continuous_re
      rw [ContinuousLinearMap.cfc_apply_of_apply_eq_smul_of_continuous hgc X hζ,
        Complex.ofReal_re, Set.IccExtend_of_mem _ _ ⟨hy.le, hy1⟩, hg.apply hε ⟨y, hy.le, hy1⟩ hy]
    | zero => simp
    | add x x' _ _ hx hx' =>
      have := hx.add hx'
      rw [add_zero] at this
      refine this.congr fun ε ↦ ?_
      rw [map_add]
      abel
    | smul c x _ hx =>
      have := hx.const_smul c
      rw [smul_zero] at this
      exact this.congr fun ε ↦ by rw [map_smul, smul_sub]

end IsSymbolFamily

/-- Step <1>8: an index that tends to infinity and respects given thresholds. -/
private theorem exists_tendsto_threshold (n : ℕ → ℕ) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ k, m k ≠ 0 → n (m k) ≤ k := by
  refine ⟨fun k ↦ Nat.findGreatest (fun m ↦ n m ≤ k) k, tendsto_atTop.mpr fun M ↦ ?_,
    fun k hk ↦ Nat.findGreatest_of_ne_zero (P := fun m ↦ n m ≤ k) (n := k) rfl hk⟩
  filter_upwards [eventually_ge_atTop (max M (n M))] with k hk
  exact Nat.le_findGreatest ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
  [∀ k, InnerProductSpace ℂ (K k)] [∀ k, FiniteDimensional ℂ (K k)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- The difference of a function of the heat at stage `k` and on the limit space, in `G`. -/
private noncomputable def stageError (P : HeatLimit atTop K G 𝓗) (k : ℕ)
    (g : C(Set.Icc (0 : ℝ) 1, ℂ)) : G →L[ℂ] G :=
  (P.emb k).toContinuousLinearMap ∘L
      cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one g z.re) (P.heat k) ∘L
      ((P.emb k).toContinuousLinearMap†) -
    P.limitEmb.toContinuousLinearMap ∘L
      cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one g z.re) P.limitHeat ∘L
      (P.limitEmb.toContinuousLinearMap†)

/-- Steps <1>5 and <1>7: a threshold for each lower bound of the width. -/
private theorem exists_stage_threshold (P : HeatLimit atTop K G 𝓗) {f : ℝ → ℂ}
    (hf : Integrable f) {g : ℝ → C(Set.Icc (0 : ℝ) 1, ℂ)} (hg : IsSymbolFamily f g) (m : ℕ) :
    ∃ n : ℕ, m ≠ 0 → ∀ k, n ≤ k → ∀ ε ∈ Set.Icc (m : ℝ)⁻¹ 1,
      ‖stageError P k (g ε)‖ < (m : ℝ)⁻¹ := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, fun h ↦ absurd rfl h⟩
  have hm' : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
  have hcomp : IsCompact (g '' Set.Icc (m : ℝ)⁻¹ 1) := isCompact_Icc.image_of_continuousOn
    ((hg.continuousOn hf).mono fun ε hε ↦ hm'.trans_le hε.1)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (P.tendsto_cfc _ hcomp
    (by rintro _ ⟨ε, -, rfl⟩; exact hg.zero ε) _ hm')
  exact ⟨n, fun _ k hk ε hε ↦ hn k hk _ ⟨ε, hε, rfl⟩⟩

/-- Along a heat limit over `ℕ`, for every integrable `f` of integral one there are widths
`ε₀ k → 0` such that for all larger widths `ε k → 0` the time averages of the stage evolutions
against `t ↦ (ε k)⁻¹ f (t / ε k)` converge strongly on `G` to the projection `J J†` onto the limit
space. `module: time-resolution.resolution` -/
theorem HeatLimit.exists_time_resolution (P : HeatLimit atTop K G 𝓗) (f : ℝ → ℂ)
    (hf : Integrable f) (hf1 : ∫ u, f u = 1) :
    ∃ ε₀ : ℕ → ℝ, (∀ k, 0 < ε₀ k) ∧ Tendsto ε₀ atTop (𝓝 0) ∧
      ∀ ε : ℕ → ℝ, (∀ k, ε₀ k ≤ ε k) → Tendsto ε atTop (𝓝 0) → ∀ ζ : G,
        Tendsto (fun k ↦ P.emb k (∫ t, ((ε k : ℂ)⁻¹ * f (t / ε k)) •
            stripUnitary (P.heat k) t (((P.emb k).toContinuousLinearMap†) ζ)))
          atTop (𝓝 (P.limitEmb ((P.limitEmb.toContinuousLinearMap†) ζ))) := by
  obtain ⟨g, hg⟩ := exists_isSymbolFamily hf
  choose n hn using exists_stage_threshold P hf hg
  obtain ⟨m, hm, hnm⟩ := exists_tendsto_threshold n
  have hm1 : Tendsto (fun k ↦ (m k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hm0 : ∀ᶠ k in atTop, m k ≠ 0 := (hm.eventually_ge_atTop 1).mono fun k hk ↦ by omega
  obtain ⟨ε₀, hε₀, hε₀m⟩ : ∃ ε₀ : ℕ → ℝ, (∀ k, 0 < ε₀ k) ∧ ∀ k, m k ≠ 0 → ε₀ k = (m k : ℝ)⁻¹ :=
    ⟨fun k ↦ if m k = 0 then 1 else (m k : ℝ)⁻¹, fun k ↦ by dsimp only; split_ifs <;> positivity,
      fun k hk ↦ ite_eq_right hk⟩
  refine ⟨ε₀, hε₀, hm1.congr' (hm0.mono fun k hk ↦ (hε₀m k hk).symm), fun ε hε hε0 ζ ↦ ?_⟩
  have hpos (k : ℕ) : 0 < ε k := (hε₀ k).trans_le (hε k)
  have herr : Tendsto (fun k ↦ stageError P k (g (ε k)) ζ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hm1.mul_const ‖ζ‖)
    filter_upwards [hm0, hε0.eventually_le_const zero_lt_one] with k hk hk1
    have hk2 := (hε₀m k hk).symm.trans_le (hε k)
    exact ContinuousLinearMap.le_of_opNorm_le _ (hn _ hk k (hnm k hk) _ ⟨hk2, hk1⟩).le ζ
  have hlim := (P.limitEmb.continuous.tendsto _).comp
    ((hg.tendsto_cfc_apply hf hf1 P.limitHeat_nonneg P.limitHeat_le_one P.limitHeat_injective
      P.extendedTraceNorm_limitHeat_ne_top ((P.limitEmb.toContinuousLinearMap†) ζ)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hε0, .of_forall hpos⟩))
  have hsum := herr.add hlim
  rw [zero_add] at hsum
  refine hsum.congr fun k ↦ ?_
  have hT : extendedTraceNorm (P.heat k) ≠ ⊤ := by
    rw [(extendedTraceNorm_eq_trace _ (P.heat_nonneg k)).1]
    exact ENNReal.ofReal_ne_top
  rw [hg.integral_eq hf (P.heat_nonneg k) (P.heat_le_one k) (P.heat_injective k) hT (hpos k)]
  simp [stageError]

end CftAnyons
