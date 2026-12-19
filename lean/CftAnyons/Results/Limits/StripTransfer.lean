/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StageComparison
public import CftAnyons.ForMathlib.StrongFunctionalCalculus
public import CftAnyons.Results.Limits.StripGeneratorCalculus

/-! # Continuous functions and unitaries of converging strips -/

@[expose] public section

open Filter Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace CftAnyons.StageEmbedding

variable {ι : Type*} {l : Filter ι} {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- A strong limit of embedded positive contractions is a positive contraction.
Auxiliary to `module: strip-transfer.functions`. -/
theorem limit_nonneg_le_one [l.NeBot]
    (S : StageEmbedding l H 𝓗) (T : ∀ i, H i →L[ℂ] H i)
    (h0 : ∀ i, 0 ≤ T i) (h1 : ∀ i, T i ≤ 1) (X : 𝓗 →L[ℂ] 𝓗)
    (hT : ∀ ξ, Tendsto (fun i ↦ S.J i (T i (S.Λ i ξ))) l (𝓝 (X ξ))) :
    0 ≤ X ∧ X ≤ 1 := by
  let B i := (S.J i).toContinuousLinearMap ∘L T i ∘L S.Λ i
  have hB (i : ι) : (B i).IsPositive := by
    simpa only [B, S.Λ_eq_adjoint i, adjoint_adjoint] using
      (nonneg_iff_isPositive.mp (h0 i)).adjoint_conj (S.Λ i)
  have hBn (i : ι) (x : 𝓗) : ‖B i x‖ ≤ ‖x‖ := by
    simp only [B, comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
    have hb := (T i).le_of_opNorm_le ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (h0 i)).mpr (h1 i))
      (S.Λ i x)
    exact (by simpa only [one_mul] using hb : ‖T i (S.Λ i x)‖ ≤ ‖S.Λ i x‖).trans
      (S.norm_Λ_apply_le i x)
  have hsym : X.IsSymmetric := by
    intro x y
    exact tendsto_nhds_unique
      (((hT x).inner tendsto_const_nhds).congr (fun i ↦ (hB i).isSymmetric x y))
      (tendsto_const_nhds.inner (hT y))
  have hx0 : 0 ≤ X := nonneg_iff_isPositive.mpr (isPositive_def'.mpr
    ⟨isSelfAdjoint_iff_isSymmetric.mpr hsym, fun x ↦ by
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds
        (RCLike.continuous_re.continuousAt.tendsto.comp ((hT x).inner tendsto_const_nhds))
        (fun i ↦ (hB i).re_inner_nonneg_left x)⟩)
  refine ⟨hx0, (CStarAlgebra.norm_le_one_iff_of_nonneg X hx0).mp ?_⟩
  apply X.opNorm_le_bound zero_le_one
  intro x
  simpa only [one_mul] using le_of_tendsto' (hT x).norm (fun i ↦ hBn i x)

private theorem spectrum_subset_complex_interval {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Q : E →L[ℂ] E} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) :
    spectrum ℂ Q ⊆ Complex.ofReal '' Icc (0 : ℝ) 1 := by
  intro z hz
  have hsa := IsSelfAdjoint.of_nonneg h0
  exact ⟨z.re, StripGeneratorCalculus.spectrum_subset h0 h1 (hsa.spectrumRestricts.apply_mem hz),
    (hsa.mem_spectrum_eq_re hz).symm⟩

private noncomputable def intervalMap (g : C(Icc (0 : ℝ) 1, ℂ)) : C(ℂ, ℂ) :=
  ⟨fun z ↦ IccExtend zero_le_one g z.re,
    ((continuous_IccExtend_iff (h := zero_le_one)).mpr g.continuous).comp Complex.continuous_re⟩

/-- The extension of a real continuous function from the unit interval computes its real
functional calculus at a positive contraction. Auxiliary to `module: strip-transfer.functions`. -/
private theorem cfc_IccExtend_ofReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Q : E →L[ℂ] E} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    (f : ℝ → ℝ) :
    cfc (fun z : ℂ ↦ IccExtend zero_le_one
      (fun x : Icc (0 : ℝ) 1 ↦ (f x : ℂ)) z.re) Q = cfc f Q := by
  rw [cfc_real_eq_complex f (ha := IsSelfAdjoint.of_nonneg h0)]
  apply cfc_congr
  intro z hz
  exact IccExtend_of_mem _ _ (StripGeneratorCalculus.spectrum_subset h0 h1
    ((IsSelfAdjoint.of_nonneg h0).spectrumRestricts.apply_mem hz))

private def intervalProjection : C(Complex.ofReal '' Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) := by
  let re := Complex.re ∘ (Subtype.val : (Complex.ofReal '' Icc (0 : ℝ) 1) → ℂ)
  have hr (z : Complex.ofReal '' Icc (0 : ℝ) 1) : re z ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨x, hx, he⟩ := z.2
    simpa [re, ← he] using hx
  exact ⟨fun z ↦ ⟨re z, hr z⟩,
    (Complex.continuous_re.comp continuous_subtype_val).subtype_mk hr⟩

private theorem cfcHomSuperset_interval {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Q : E →L[ℂ] E} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    (g : C(Icc (0 : ℝ) 1, ℂ)) :
    cfcHomSuperset (IsSelfAdjoint.of_nonneg h0).isStarNormal
      (spectrum_subset_complex_interval h0 h1) (g.comp intervalProjection) =
        cfc (intervalMap g) Q := by
  rw [cfcHomSuperset_apply, cfc_apply _ _ (IsSelfAdjoint.of_nonneg h0).isStarNormal
    (intervalMap g).continuous.continuousOn]
  apply congrArg (cfcHom (IsSelfAdjoint.of_nonneg h0).isStarNormal)
  ext z
  let w := intervalProjection ⟨z, spectrum_subset_complex_interval h0 h1 z.2⟩
  change g w = IccExtend zero_le_one g z.1.re
  exact (IccExtend_of_mem zero_le_one g w.2).symm

/-- Continuous functions of positive contractions converge on moving stage vectors uniformly
over each norm-compact family. `module: strip-transfer.functions` -/
theorem tendsto_cfc_apply (S : StageEmbedding l H 𝓗) (T : ∀ i, H i →L[ℂ] H i)
    (h0 : ∀ i, 0 ≤ T i) (h1 : ∀ i, T i ≤ 1) (X : 𝓗 →L[ℂ] 𝓗)
    (hT : ∀ ξ, Tendsto (fun i ↦ S.J i (T i (S.Λ i ξ))) l (𝓝 (X ξ)))
    (y : ∀ i, H i) (y₀ : 𝓗) (hy : Tendsto (fun i ↦ S.J i (y i)) l (𝓝 y₀))
    (𝒦 : Set C(Set.Icc (0 : ℝ) 1, ℂ)) (h𝒦 : IsCompact 𝒦) :
    (l.NeBot → 0 ≤ X ∧ X ≤ 1) ∧ ∀ ε > 0, ∀ᶠ i in l, ∀ g ∈ 𝒦,
      ‖S.J i (cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) (T i) (y i)) -
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) X y₀‖ < ε := by
  refine ⟨fun h ↦ S.limit_nonneg_le_one T h0 h1 X hT, ?_⟩
  rcases l.eq_or_neBot with rfl | hl
  · simp
  obtain ⟨hx0, hx1⟩ := S.limit_nonneg_le_one T h0 h1 X hT
  let : CompactSpace (Complex.ofReal '' Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.image Complex.continuous_ofReal)
  have hc : IsCompact ((fun g : C(Icc (0 : ℝ) 1, ℂ) ↦ g.comp intervalProjection) '' 𝒦) :=
    h𝒦.image intervalProjection.continuous_precomp
  intro ε hε
  filter_upwards [eventually_norm_cfcHomSuperset_sub_lt S.J S.Λ S.tendsto_J_Λ
    (fun i ↦ IsSelfAdjoint.of_nonneg (h0 i)) (IsSelfAdjoint.of_nonneg hx0)
    (fun i ↦ spectrum_subset_complex_interval (h0 i) (h1 i))
    (spectrum_subset_complex_interval hx0 hx1) hT y y₀ hy hc ε hε] with i hi g hg
  simpa only [cfcHomSuperset_interval (h0 i) (h1 i), cfcHomSuperset_interval hx0 hx1,
    intervalMap, ContinuousMap.coe_mk] using hi (g.comp intervalProjection) (mem_image_of_mem _ hg)

/-- The pointwise version for real symbols, including on moving stage vectors.
Auxiliary to `module: strip-transfer.functions`. -/
theorem tendsto_cfc_real_apply [l.NeBot]
    (S : StageEmbedding l H 𝓗) (T : ∀ i, H i →L[ℂ] H i)
    (h0 : ∀ i, 0 ≤ T i) (h1 : ∀ i, T i ≤ 1) (X : 𝓗 →L[ℂ] 𝓗)
    (hT : ∀ ξ, Tendsto (fun i ↦ S.J i (T i (S.Λ i ξ))) l (𝓝 (X ξ)))
    (y : ∀ i, H i) (y₀ : 𝓗) (hy : Tendsto (fun i ↦ S.J i (y i)) l (𝓝 y₀))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun i ↦ S.J i (cfc f (T i) (y i))) l (𝓝 (cfc f X y₀)) := by
  let g : C(Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun u ↦ f u, Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp hf)⟩
  obtain ⟨hx, h⟩ := S.tendsto_cfc_apply T h0 h1 X hT y y₀ hy {g} isCompact_singleton
  obtain ⟨hx0, hx1⟩ := hx inferInstance
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [h ε hε] with i hi
  simpa only [dist_eq_norm, g, ContinuousMap.coe_mk, cfc_IccExtend_ofReal (h0 i) (h1 i),
    cfc_IccExtend_ofReal hx0 hx1] using hi g (mem_singleton g)

private noncomputable def unitarySymbol (t : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)

private theorem continuous_unitarySymbol : Continuous (Function.uncurry unitarySymbol) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, z⟩
  by_cases hz : z = 0
  · subst z
    have hn (p : ℝ × ℂ) : ‖Function.uncurry unitarySymbol p‖ = ‖p.2‖ := by
      have := Complex.norm_exp_ofReal_mul_I (-(p.1 * Real.log ‖p.2‖))
      push_cast at this
      simp only [Function.uncurry, unitarySymbol, norm_mul, this, mul_one]
    rw [ContinuousAt, show Function.uncurry unitarySymbol (t, 0) = 0 by simp [unitarySymbol],
      tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hn]
    simpa only [Function.comp_def, norm_zero] using
      (continuous_norm.comp continuous_snd).tendsto (t, (0 : ℂ))
  · have : ContinuousAt (fun p : ℝ × ℂ ↦ ((Real.log ‖p.2‖ : ℝ) : ℂ)) (t, z) :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuous_norm.comp continuous_snd).continuousAt.log (norm_ne_zero_iff.mpr hz))
    unfold Function.uncurry unitarySymbol
    fun_prop

private noncomputable def unitaryFamily : C(ℝ, C(Icc (0 : ℝ) 1, ℂ)) :=
  ContinuousMap.curry ⟨fun p ↦ unitarySymbol p.1 p.2,
    continuous_unitarySymbol.comp (continuous_fst.prodMk
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)))⟩

private theorem cfc_unitaryFamily {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Q : E →L[ℂ] E} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    (t : ℝ) :
    cfc (intervalMap (unitaryFamily t)) Q = stripUnitary Q t ∘L Q := by
  rw [stripUnitary_comp _ _ (exists_stripUnitary _ _)]
  apply cfc_congr
  intro z hz
  have hsa := IsSelfAdjoint.of_nonneg h0
  have hr := StripGeneratorCalculus.spectrum_subset h0 h1 (hsa.spectrumRestricts.apply_mem hz)
  change IccExtend zero_le_one (unitaryFamily t) z.re = unitarySymbol t z
  change z.re ∈ Icc (0 : ℝ) 1 at hr
  rw [IccExtend_of_mem _ _ hr]
  exact congrArg (unitarySymbol t) (hsa.mem_spectrum_eq_re hz).symm

private theorem norm_stripUnitary_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Q : E →L[ℂ] E} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    (hi : Function.Injective Q) (t : ℝ) (x : E) : ‖stripUnitary Q t x‖ = ‖x‖ := by
  obtain ⟨-, -, -, -, -, -, -, hu, -⟩ := stripGenerator_isSelfAdjoint Q h0 h1 hi
  exact (Unitary.linearIsometryEquiv ⟨_, (hu t).2.2⟩).norm_map x

/-- Strip unitaries converge on moving vectors uniformly over compact time intervals.
`module: strip-transfer.unitary` -/
theorem tendsto_stripUnitary_apply (S : StageEmbedding l H 𝓗) (T : ∀ i, H i →L[ℂ] H i)
    (h0 : ∀ i, 0 ≤ T i) (h1 : ∀ i, T i ≤ 1) (hTi : ∀ i, Function.Injective (T i))
    (X : 𝓗 →L[ℂ] 𝓗) (hXi : Function.Injective X)
    (hT : ∀ ξ, Tendsto (fun i ↦ S.J i (T i (S.Λ i ξ))) l (𝓝 (X ξ)))
    (y : ∀ i, H i) (y₀ : 𝓗) (hy : Tendsto (fun i ↦ S.J i (y i)) l (𝓝 y₀)) (a b : ℝ) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Set.Icc a b,
      ‖S.J i (stripUnitary (T i) t (y i)) - stripUnitary X t y₀‖ < ε := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  obtain ⟨hx0, hx1⟩ := S.limit_nonneg_le_one T h0 h1 X hT
  intro ε hε
  obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp
    ((IsSelfAdjoint.of_nonneg hx0).denseRange_of_injective hXi) y₀ (ε / 5) (by positivity)
  have hw' : ‖X w - y₀‖ < ε / 5 := by simpa [dist_eq_norm, norm_sub_rev] using hw
  have hcompact : IsCompact (unitaryFamily '' Icc a b) :=
    isCompact_Icc.image unitaryFamily.continuous
  have hmid := (S.tendsto_cfc_apply T h0 h1 X hT (fun i ↦ S.Λ i w) w
    (S.tendsto_J_Λ w) _ hcompact).2 (ε / 5) (by positivity)
  have hdiff := hy.sub (hT w)
  filter_upwards [Metric.tendsto_nhds.mp hdiff (ε * 2 / 5) (by positivity), hmid] with i hi hm t ht
  have hmid' := hm (unitaryFamily t) (mem_image_of_mem _ ht)
  change ‖S.J i (cfc (intervalMap (unitaryFamily t)) (T i) (S.Λ i w)) -
    cfc (intervalMap (unitaryFamily t)) X w‖ < ε / 5 at hmid'
  rw [cfc_unitaryFamily (h0 i) (h1 i), cfc_unitaryFamily hx0 hx1, comp_apply, comp_apply] at hmid'
  let u := fun x ↦ S.J i (stripUnitary (T i) t x)
  let v := stripUnitary X t
  let z := T i (S.Λ i w)
  have he : u (y i) - v y₀ = (u (y i) - u z) + (u z - v (X w)) + (v (X w) - v y₀) := by
    abel
  change ‖u (y i) - v y₀‖ < ε
  rw [he]
  refine (norm_add_le _ _).trans_lt ((add_le_add_left (norm_add_le _ _) _).trans_lt ?_)
  have ha : ‖u (y i) - u z‖ < ε * 3 / 5 := by
    dsimp only [u, z]
    rw [← map_sub, LinearIsometry.norm_map, ← map_sub,
      norm_stripUnitary_apply (h0 i) (h1 i) (hTi i)]
    have hb' : ‖y₀ - X w‖ < ε / 5 := by rwa [norm_sub_rev]
    have hc := norm_le_norm_sub_add (S.J i (y i) - S.J i (T i (S.Λ i w))) (y₀ - X w)
    rw [← map_sub, LinearIsometry.norm_map] at hc
    rw [dist_eq_norm, ← map_sub] at hi
    linarith
  have hb : ‖v (X w) - v y₀‖ < ε / 5 := by
    simpa only [v, ← map_sub, norm_stripUnitary_apply hx0 hx1 hXi] using hw'
  change ‖u z - v (X w)‖ < ε / 5 at hmid'
  linarith

end CftAnyons.StageEmbedding
