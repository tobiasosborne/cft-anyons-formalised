/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.IsometryConjugation
public import CftAnyons.Results.Limits.HeatBands.Spectrum
public import CftAnyons.Results.Limits.HeatFunctions
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Convergence of the energy bands in a heat limit

At a threshold `r ∈ (0, 1]` outside the spectrum of the limit heat, the
embedded stage bands converge to the embedded limit band in operator norm,
and eventually the two bands have the same finite rank. The discontinuous
indicator is replaced by a ramp inside a spectral gap of the limit; a bump
on the gap shows that the stage spectra eventually avoid the ramp interval.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

private theorem mem_spectrum_Icc_of_nonneg_le_one'' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    {x : ℝ} (hx : x ∈ spectrum ℝ Q) : x ∈ Set.Icc 0 1 :=
  ⟨spectrum_nonneg_of_nonneg h0 hx,
    (CFC.le_one_iff (R := ℝ) Q (IsSelfAdjoint.of_nonneg h0)).mp h1 x hx⟩

/-- For a positive contraction `a`, the complex functional calculus of the
clamped real function `w`, as it appears in `HeatLimit.tendsto_cfc`, is the
real functional calculus of `w`. -/
private theorem cfc_IccExtend_ofReal_eq {w : ℝ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (a : H →L[ℂ] H) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one
      (fun x : Set.Icc (0 : ℝ) 1 ↦ ((w x.1 : ℝ) : ℂ)) z.re) a = cfc w a := by
  set ŵ : ℝ → ℝ := fun t ↦ w (max 0 (min 1 t)) with hŵdef
  have hŵeq : ∀ t, ŵ t = w (max 0 (min 1 t)) := fun t ↦ rfl
  have hF : (fun z : ℂ ↦ Set.IccExtend zero_le_one
        (fun x : Set.Icc (0 : ℝ) 1 ↦ ((w x.1 : ℝ) : ℂ)) z.re) =
      fun z : ℂ ↦ ((ŵ z.re : ℝ) : ℂ) := by
    funext z
    show Set.IccExtend zero_le_one _ z.re = ((ŵ z.re : ℝ) : ℂ)
    rcases le_total z.re 0 with h | h
    · rw [Set.IccExtend_of_le_left zero_le_one _ h]
      have hclamp : max 0 (min 1 z.re) = 0 := by
        rw [min_eq_right (h.trans zero_le_one), max_eq_left h]
      rw [hŵeq, hclamp]
    rcases le_total z.re 1 with h1 | h1
    · rw [Set.IccExtend_of_mem zero_le_one _ (show z.re ∈ Set.Icc 0 1 from ⟨h, h1⟩)]
      have hclamp : max 0 (min 1 z.re) = z.re := by
        rw [min_eq_right h1, max_eq_right h]
      rw [hŵeq, hclamp]
    · rw [Set.IccExtend_of_right_le zero_le_one _ h1]
      have hclamp : max 0 (min 1 z.re) = 1 := by
        rw [min_eq_left h1]
        norm_num
      rw [hŵeq, hclamp]
  calc cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one
          (fun x : Set.Icc (0 : ℝ) 1 ↦ ((w x.1 : ℝ) : ℂ)) z.re) a
      = cfc (fun z : ℂ ↦ ((ŵ z.re : ℝ) : ℂ)) a := by rw [hF]
    _ = cfc ŵ a := (cfc_real_eq_complex ŵ).symm
    _ = cfc w a := by
        refine cfc_congr fun x hx ↦ ?_
        have hxI := mem_spectrum_Icc_of_nonneg_le_one'' h0 h1 hx
        rw [hŵeq, min_eq_right hxI.2, max_eq_right hxI.1]

/-- The real form of the convergence of continuous functions of the heats. -/
private theorem HeatLimit.tendsto_cfc_ofReal (P : HeatLimit l K G 𝓗) {w : ℝ → ℝ}
    (hw : Continuous w) (hw0 : w 0 = 0) :
    Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap ∘L cfc w (P.heat i) ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) l
      (𝓝 (P.limitEmb.toContinuousLinearMap ∘L cfc w P.limitHeat ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap)) := by
  classical
  set g : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun x ↦ ((w x.1 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (hw.comp continuous_subtype_val)⟩ with hgdef
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hkey := P.tendsto_cfc {g} isCompact_singleton (by
    intro g' hg'
    rw [Set.mem_singleton_iff] at hg'
    subst hg'
    change ((w (0 : Set.Icc (0 : ℝ) 1).1 : ℝ) : ℂ) = 0
    simp [hw0]) ε hε
  filter_upwards [hkey] with i hi
  have hi' := hi g (Set.mem_singleton g)
  rw [hgdef, ContinuousMap.coe_mk] at hi'
  rw [cfc_IccExtend_ofReal_eq (P.heat i) (P.heat_nonneg i) (P.heat_le_one i),
    cfc_IccExtend_ofReal_eq P.limitHeat P.limitHeat_nonneg P.limitHeat_le_one] at hi'
  rw [dist_eq_norm]
  exact hi'


private theorem exists_spectral_gap (P : HeatLimit l K G 𝓗) {r : ℝ} (hr : 0 < r)
    (hreg : r ∉ spectrum ℝ P.limitHeat) :
    ∃ η, 0 < η ∧ η ≤ r / 2 ∧
      ∀ t ∈ spectrum ℝ P.limitHeat, t ≤ r - η ∨ r + η ≤ t := by
  classical
  have hfin := (finite_spectrum_of_extendedTraceNorm P.limitHeat P.limitHeat_nonneg
    P.limitHeat_le_one P.extendedTraceNorm_limitHeat_ne_top (r / 2) (half_pos hr)).1
  set s : Finset ℝ := insert (r / 2) (hfin.toFinset.image fun t ↦ |t - r| / 2) with hsdef
  have hsne : s.Nonempty := ⟨r / 2, Finset.mem_insert_self _ _⟩
  set η := s.min' hsne with hηdef
  have hηle : η ≤ r / 2 := Finset.min'_le s _ (Finset.mem_insert_self _ _)
  have hηpos : 0 < η := by
    have hmem := Finset.min'_mem s hsne
    rcases Finset.mem_insert.mp hmem with h | h
    · linarith
    · obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp h
      have htsp : t ∈ spectrum ℝ P.limitHeat := ((Set.Finite.mem_toFinset hfin).mp ht).1
      have hpos : 0 < |t - r| := abs_pos.mpr (sub_ne_zero.mpr fun htr ↦ hreg (htr ▸ htsp))
      have hpos2 : (0 : ℝ) < |t - r| / 2 := by positivity
      linarith
  refine ⟨η, hηpos, hηle, fun t ht ↦ ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have e1 : r - η < t := not_le.mp h1
  have e2 : t < r + η := not_le.mp h2
  have htF : t ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr
    ⟨ht, Set.mem_Ici.mpr (by linarith)⟩
  have hle2 : η ≤ |t - r| / 2 :=
    Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ htF))
  have habs : |t - r| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

/-- In a heat limit, at a regular threshold the embedded stage bands
converge to the embedded limit band in operator norm, and eventually the
two bands have the same finite rank. `module: heat-bands.bands` -/
theorem HeatLimit.tendsto_energyBand (P : HeatLimit l K G 𝓗) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hreg : r ∉ spectrum ℝ P.limitHeat) :
    Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap ∘L energyBand (P.heat i) r ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) l
      (𝓝 (P.limitEmb.toContinuousLinearMap ∘L energyBand P.limitHeat r ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap)) ∧
    ∀ᶠ i in l,
      Module.finrank ℂ (LinearMap.range (energyBand (P.heat i) r : K i →ₗ[ℂ] K i)) =
        Module.finrank ℂ (LinearMap.range (energyBand P.limitHeat r : 𝓗 →ₗ[ℂ] 𝓗)) := by
  classical
  obtain ⟨η, hηpos, hηle, hgap⟩ := exists_spectral_gap P hr hreg
  set α : ℝ := r - η / 2 with hαdef
  set β : ℝ := r + η / 2 with hβdef
  have hαpos : 0 < α := by linarith
  have hαr : α < r := by linarith
  have hrβ : r < β := by linarith
  set f : ℝ → ℝ := fun x ↦ max 0 (min 1 ((x - α) / η)) with hfdef
  have hfeq : ∀ x, f x = max 0 (min 1 ((x - α) / η)) := fun x ↦ rfl
  have hfcont : Continuous f := by
    rw [show f = fun x ↦ max 0 (min 1 ((x - α) / η)) from funext hfeq]
    exact continuous_const.max
      (continuous_const.min ((continuous_id.sub continuous_const).div_const η))
  have hf_le : ∀ x ≤ α, f x = 0 := by
    intro x hx
    rw [hfeq]
    exact max_eq_left (le_trans (min_le_right _ _)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hηpos.le))
  have hf0 : f 0 = 0 := hf_le 0 hαpos.le
  have hf_one : ∀ x, β ≤ x → f x = 1 := by
    intro x hx
    rw [hfeq]
    have h1 : (1 : ℝ) ≤ (x - α) / η := (le_div_iff₀ hηpos).mpr (by linarith)
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hfχ_lim : ∀ t ∈ spectrum ℝ P.limitHeat,
      f t = Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t := by
    intro t ht
    rcases hgap t ht with h | h
    · have htr : t < r := by linarith
      have hni : t ∉ Set.Ici r := not_le.mpr htr
      simp [hf_le t (by linarith : t ≤ α), Set.indicator_of_notMem hni]
    · have hmem : t ∈ Set.Ici r := Set.mem_Ici.mpr (by linarith)
      simp [hf_one t (by linarith : β ≤ t), Set.indicator_of_mem hmem]
  have hfX : cfc f P.limitHeat = energyBand P.limitHeat r := cfc_congr hfχ_lim
  set u : ℝ → ℝ := fun x ↦ max 0 (min 1
    (min ((x - (r - η)) / (η / 2)) (((r + η) - x) / (η / 2)))) with hudef
  have hueq : ∀ x, u x = max 0 (min 1
      (min ((x - (r - η)) / (η / 2)) (((r + η) - x) / (η / 2)))) := fun x ↦ rfl
  have hucont : Continuous u := by
    rw [show u = fun x ↦ max 0 (min 1
        (min ((x - (r - η)) / (η / 2)) (((r + η) - x) / (η / 2)))) from funext hueq]
    exact continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).div_const _).min
        ((continuous_const.sub continuous_id).div_const _)))
  have hu0 : u 0 = 0 := by
    rw [hueq]
    exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hηpos).le)))
  have hu_one : ∀ x ∈ Set.Icc α β, u x = 1 := by
    intro x hx
    rw [hueq]
    have hA : (1 : ℝ) ≤ (x - (r - η)) / (η / 2) :=
      (le_div_iff₀ (half_pos hηpos)).mpr (by linarith [hx.1])
    have hB : (1 : ℝ) ≤ ((r + η) - x) / (η / 2) :=
      (le_div_iff₀ (half_pos hηpos)).mpr (by linarith [hx.2])
    rw [min_eq_left (le_min hA hB), max_eq_right zero_le_one]
  have hu_zero : ∀ x, x ≤ r - η ∨ r + η ≤ x → u x = 0 := by
    intro x hx
    rw [hueq]
    rcases hx with h | h
    · exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hηpos).le)))
    · exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hηpos).le)))
  have huX : cfc u P.limitHeat = 0 := by
    calc cfc u P.limitHeat = cfc 0 P.limitHeat :=
          cfc_congr (fun t ht ↦ hu_zero t (hgap t ht))
      _ = 0 := cfc_zero ℝ _
  have htend_u := P.tendsto_cfc_ofReal hucont hu0
  have htend_f := P.tendsto_cfc_ofReal hfcont hf0
  have hev_u : ∀ᶠ i in l, ‖cfc u (P.heat i)‖ < 1 / 2 := by
    have h := (Metric.tendsto_nhds.mp htend_u) (1 / 2) (by norm_num)
    filter_upwards [h] with i hi
    rw [dist_eq_norm, huX] at hi
    simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sub_zero] at hi
    rwa [LinearIsometry.norm_toContinuousLinearMap_comp_adjoint] at hi
  have hev_spec : ∀ᶠ i in l, ∀ t ∈ spectrum ℝ (P.heat i), t ∉ Set.Icc α β := by
    filter_upwards [hev_u] with i hi t ht htIcc
    have h := norm_apply_le_norm_cfc u (P.heat i) ht hucont.continuousOn
      (IsSelfAdjoint.of_nonneg (P.heat_nonneg i))
    rw [hu_one t htIcc, norm_one] at h
    linarith
  have hev_band : ∀ᶠ i in l, cfc f (P.heat i) = energyBand (P.heat i) r := by
    filter_upwards [hev_spec] with i hi
    refine cfc_congr fun t ht ↦ ?_
    have htI : t ∉ Set.Icc α β := hi t ht
    rcases le_total t α with hα | hα
    · have hni : t ∉ Set.Ici r := not_le.mpr (by linarith : t < r)
      simp [hf_le t hα, Set.indicator_of_notMem hni]
    · have hβ : β ≤ t := by
        by_contra hb
        exact htI ⟨hα, le_of_not_ge hb⟩
      have hmem : t ∈ Set.Ici r := Set.mem_Ici.mpr (by linarith)
      simp [hf_one t hβ, Set.indicator_of_mem hmem]
  have htend_band : Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap ∘L
        energyBand (P.heat i) r ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) l
      (𝓝 (P.limitEmb.toContinuousLinearMap ∘L energyBand P.limitHeat r ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap)) := by
    rw [← hfX]
    refine (tendsto_congr' ?_).mp htend_f
    filter_upwards [hev_band] with i hi
    rw [hi]
  have hev_norm : ∀ᶠ i in l, ‖(P.emb i).toContinuousLinearMap ∘L energyBand (P.heat i) r ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
      P.limitEmb.toContinuousLinearMap ∘L energyBand P.limitHeat r ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖ < 1 / 2 := by
    have h := (Metric.tendsto_nhds.mp htend_band) (1 / 2) (by norm_num)
    filter_upwards [h] with i hi
    rwa [dist_eq_norm] at hi
  have hev_r : ∀ᶠ i in l, r ∉ spectrum ℝ (P.heat i) := by
    filter_upwards [hev_spec] with i hi hr_spec
    exact hi r hr_spec ⟨hαr.le, hrβ.le⟩
  refine ⟨htend_band, ?_⟩
  filter_upwards [hev_norm, hev_r] with i hi_norm hi_r
  have hp_lim : IsStarProjection (P.limitEmb.toContinuousLinearMap ∘L
      energyBand P.limitHeat r ∘L
      ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) :=
    LinearIsometry.isStarProjection_toContinuousLinearMap_comp_adjoint _
      (isStarProjection_energyBand P.limitHeat_nonneg hreg)
  have hp_i : IsStarProjection ((P.emb i).toContinuousLinearMap ∘L
      energyBand (P.heat i) r ∘L
      ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) :=
    LinearIsometry.isStarProjection_toContinuousLinearMap_comp_adjoint _
      (isStarProjection_energyBand (P.heat_nonneg i) hi_r)
  have : FiniteDimensional ℂ (LinearMap.range (energyBand P.limitHeat r).toLinearMap) :=
    (finite_spectrum_of_extendedTraceNorm P.limitHeat P.limitHeat_nonneg
      P.limitHeat_le_one P.extendedTraceNorm_limitHeat_ne_top r hr).2 hreg
  have : FiniteDimensional ℂ (LinearMap.range (P.limitEmb.toContinuousLinearMap ∘L
      energyBand P.limitHeat r ∘L
      ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap) :=
    LinearIsometry.finiteDimensional_range_toContinuousLinearMap_comp_adjoint _ _
  have : FiniteDimensional ℂ (LinearMap.range ((P.emb i).toContinuousLinearMap ∘L
      energyBand (P.heat i) r ∘L
      ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap).toLinearMap) :=
    LinearIsometry.finiteDimensional_range_toContinuousLinearMap_comp_adjoint _ _
  calc Module.finrank ℂ (LinearMap.range (energyBand (P.heat i) r : K i →ₗ[ℂ] K i))
      = Module.finrank ℂ (LinearMap.range ((P.emb i).toContinuousLinearMap ∘L
          energyBand (P.heat i) r ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap).toLinearMap) :=
        (LinearIsometry.finrank_range_toContinuousLinearMap_comp_adjoint _ _).symm
    _ = Module.finrank ℂ (LinearMap.range (P.limitEmb.toContinuousLinearMap ∘L
          energyBand P.limitHeat r ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap) :=
        ContinuousLinearMap.finrank_range_eq_of_isStarProjection_of_norm_sub_lt_one
          hp_i hp_lim (hi_norm.trans (by norm_num))
    _ = Module.finrank ℂ (LinearMap.range (energyBand P.limitHeat r : 𝓗 →ₗ[ℂ] 𝓗)) :=
        LinearIsometry.finrank_range_toContinuousLinearMap_comp_adjoint _ _

end CftAnyons
