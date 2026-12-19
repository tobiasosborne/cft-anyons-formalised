/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.HeatBands.Spectrum
public import CftAnyons.Results.Limits.TraceInBases
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The energy band as a functional-calculus value

When a positive contraction has only finitely many spectral points above
`r / 2`, the indicator of `[r, ∞)` is locally constant, hence continuous, on
its spectrum for every `r > 0`. The energy band is then a star projection,
and `Q ∘L band` and `Q ∘L (1 - band)` are the positive operators given by
`t χ(t)` and `t (1 - χ(t))`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem mem_spectrum_Icc_of_nonneg_le_one''' {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    {x : ℝ} (hx : x ∈ spectrum ℝ Q) : x ∈ Set.Icc 0 1 :=
  ⟨spectrum_nonneg_of_nonneg h0 hx,
    (CFC.le_one_iff (R := ℝ) Q (IsSelfAdjoint.of_nonneg h0)).mp h1 x hx⟩

omit [CompleteSpace H] in
/-- If the spectrum of `Q` has finitely many points in `[r / 2, ∞)`, then the
indicator of `[r, ∞)` is continuous on the spectrum. -/
theorem continuousOn_indicator_Ici_of_finite_spectrum_Ici {Q : H →L[ℂ] H} {r : ℝ} (hr : 0 < r)
    (hfin : (spectrum ℝ Q ∩ Set.Ici (r / 2)).Finite) :
    ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q) := by
  classical
  intro t ht
  by_cases htr : t < r
  · apply ContinuousAt.continuousWithinAt
    have hev : Set.indicator (Set.Ici r) (1 : ℝ → ℝ) =ᶠ[𝓝 t] (fun _ ↦ 0) := by
      filter_upwards [isOpen_Iio.mem_nhds htr] with y hy
      have hny : y ∉ Set.Ici r := not_le.mpr hy
      simp [Set.indicator_of_notMem hny]
    exact Filter.EventuallyEq.continuousAt hev
  · have hrt : r ≤ t := not_lt.mp htr
    set s : Finset ℝ := insert (r / 2) ((hfin.toFinset.erase t).image fun u ↦ |t - u| / 2)
      with hsdef
    have hsne : s.Nonempty := ⟨r / 2, Finset.mem_insert_self _ _⟩
    set δ := s.min' hsne with hδdef
    have hδle : δ ≤ r / 2 := Finset.min'_le s _ (Finset.mem_insert_self _ _)
    have hδpos : 0 < δ := by
      have hmem := Finset.min'_mem s hsne
      rcases Finset.mem_insert.mp hmem with h | h
      · linarith
      · obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp h
        rw [Finset.mem_erase] at hu
        have hpos : 0 < |t - u| := abs_pos.mpr (sub_ne_zero.mpr (fun h ↦ hu.1 h.symm))
        have hpos2 : (0 : ℝ) < |t - u| / 2 := by positivity
        linarith
    have htval : Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t = 1 := by
      simp [Set.indicator_of_mem (Set.mem_Ici.mpr hrt)]
    have hIoo : Set.Ioo (t - δ) (t + δ) ∈ 𝓝 t :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have hev : Set.indicator (Set.Ici r) (1 : ℝ → ℝ) =ᶠ[𝓝[spectrum ℝ Q] t] (fun _ ↦ 1) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hIoo] with u hu huI
      have husp : u ∈ spectrum ℝ Q := hu
      have hur : r ≤ u := by
        by_contra hcon
        have hult : u < r := not_le.mp hcon
        have huF : u ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr
          ⟨husp, Set.mem_Ici.mpr (by
            have h1 : t - δ < u := huI.1
            linarith)⟩
        have hune : u ≠ t := fun h ↦ by linarith [h ▸ hult]
        have hle2 : δ ≤ |t - u| / 2 := Finset.min'_le s _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hune, huF⟩)))
        have habs : |t - u| < δ := by
          rw [abs_sub_lt_iff]
          constructor <;> linarith [huI.1, huI.2]
        linarith
      simp [Set.indicator_of_mem (Set.mem_Ici.mpr hur)]
    exact ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ : ℝ ↦ (1 : ℝ))
      continuousWithinAt_const hev htval

private theorem one_sub_energyBand_eq_cfc {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) {r : ℝ}
    (hχ : ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q)) :
    (1 : H →L[ℂ] H) - energyBand Q r =
      cfc (fun t ↦ 1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) Q := by
  have hsa : IsSelfAdjoint Q := IsSelfAdjoint.of_nonneg h0
  have hsum : cfc (fun t ↦ 1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) Q +
      energyBand Q r = 1 := by
    have h := cfc_add Q (fun t ↦ 1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t)
      (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (continuousOn_const.sub hχ) hχ
    have hfun : (fun x ↦ (1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) x) +
        Set.indicator (Set.Ici r) (1 : ℝ → ℝ) x) = 1 := by
      funext x
      exact sub_add_cancel 1 _
    rw [hfun, cfc_one ℝ Q] at h
    exact h.symm
  calc (1 : H →L[ℂ] H) - energyBand Q r
      = (cfc (fun t ↦ 1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) Q +
          energyBand Q r) - energyBand Q r := by rw [hsum]
    _ = cfc (fun t ↦ 1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) Q :=
        add_sub_cancel_right _ _

/-- `Q ∘L band` is the functional-calculus value of `t χ(t)`. -/
theorem comp_energyBand_eq_cfc {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) {r : ℝ}
    (hχ : ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q)) :
    Q ∘L energyBand Q r =
      cfc (fun t ↦ t * Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) Q := by
  calc Q ∘L energyBand Q r
      = cfc id Q * cfc (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) Q := by
        rw [cfc_id ℝ Q]
        rfl
    _ = cfc (fun t ↦ t * Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) Q :=
        (cfc_mul id _ Q continuousOn_id hχ).symm

/-- `Q ∘L (1 - band)` is the functional-calculus value of `t (1 - χ(t))`. -/
theorem comp_one_sub_energyBand_eq_cfc {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) {r : ℝ}
    (hχ : ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q)) :
    Q ∘L (1 - energyBand Q r) =
      cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t)) Q := by
  calc Q ∘L (1 - energyBand Q r)
      = cfc id Q * cfc (fun t ↦ 1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) Q := by
        rw [one_sub_energyBand_eq_cfc h0 hχ, cfc_id ℝ Q]
        rfl
    _ = cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t)) Q :=
        (cfc_mul id _ Q continuousOn_id (continuousOn_const.sub hχ)).symm

private theorem indicator_Ici_cases {r t : ℝ} :
    Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t = if t ∈ Set.Ici r then 1 else 0 := by
  by_cases ht : t ∈ Set.Ici r
  · rw [Set.indicator_of_mem ht]; simp [ht]
  · rw [Set.indicator_of_notMem ht]; simp [ht]

/-- `Q ∘L band` is positive when the indicator is continuous on the spectrum. -/
theorem nonneg_comp_energyBand {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) {r : ℝ}
    (hχ : ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q)) :
    0 ≤ Q ∘L energyBand Q r := by
  rw [comp_energyBand_eq_cfc h0 hχ]
  refine cfc_nonneg fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (mem_spectrum_Icc_of_nonneg_le_one''' h0 h1 ht).1
  rw [indicator_Ici_cases]
  split_ifs with hts
  · simp [ht0]
  · simp

/-- `Q ∘L (1 - band)` is positive when the indicator is continuous on the spectrum. -/
theorem nonneg_comp_one_sub_energyBand {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) {r : ℝ}
    (hχ : ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q)) :
    0 ≤ Q ∘L (1 - energyBand Q r) := by
  rw [comp_one_sub_energyBand_eq_cfc h0 hχ]
  refine cfc_nonneg fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (mem_spectrum_Icc_of_nonneg_le_one''' h0 h1 ht).1
  rw [indicator_Ici_cases]
  split_ifs with hts
  · simp
  · simp [ht0]

/-- The energy band is a star projection when the indicator is continuous
on the spectrum. -/
theorem isStarProjection_energyBand_of_continuousOn {Q : H →L[ℂ] H} {r : ℝ}
    (hχ : ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q)) :
    IsStarProjection (energyBand Q r) := by
  have hfun : (fun t ↦ Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t *
      Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) =
      Set.indicator (Set.Ici r) (1 : ℝ → ℝ) := by
    funext t
    rw [indicator_Ici_cases]
    split_ifs with ht
    · simp
    · simp
  have hid : energyBand Q r * energyBand Q r = energyBand Q r := by
    calc energyBand Q r * energyBand Q r
        = cfc (fun t ↦ Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t *
            Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) Q :=
          (cfc_mul _ _ Q hχ hχ).symm
      _ = energyBand Q r := by rw [hfun]; rfl
  exact ⟨hid, IsSelfAdjoint.cfc⟩

/-- The range of `Q ∘L band` is contained in the range of the band. -/
theorem range_comp_energyBand_le {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) {r : ℝ}
    (hχ : ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q)) :
    LinearMap.range (Q ∘L energyBand Q r).toLinearMap ≤
      LinearMap.range (energyBand Q r).toLinearMap := by
  have key : energyBand Q r ∘L (Q ∘L energyBand Q r) = Q ∘L energyBand Q r := by
    have hfun : ∀ t : ℝ, Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t *
        (t * Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) =
        t * Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t := by
      intro t
      rw [indicator_Ici_cases]
      split_ifs with ht <;> simp
    calc energyBand Q r ∘L (Q ∘L energyBand Q r)
        = cfc (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) Q *
            cfc (fun t ↦ t * Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) Q := by
          rw [comp_energyBand_eq_cfc h0 hχ]
          rfl
      _ = cfc (fun t ↦ t * Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t) Q := by
          have hcont2 : ContinuousOn (fun t ↦ t * Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t)
              (spectrum ℝ Q) := continuousOn_id.mul hχ
          rw [← cfc_mul _ _ Q hχ hcont2]
          exact cfc_congr fun t _ ↦ hfun t
      _ = Q ∘L energyBand Q r := (comp_energyBand_eq_cfc h0 hχ).symm
  rintro y ⟨x, rfl⟩
  have h : (Q ∘L energyBand Q r) x =
      energyBand Q r ((Q ∘L energyBand Q r) x) := by
    have h2 := DFunLike.congr_fun key x
    rw [ContinuousLinearMap.comp_apply] at h2
    exact h2.symm
  exact ⟨(Q ∘L energyBand Q r) x, h.symm⟩


local instance instCompleteSpaceBand {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H'] : CompleteSpace H' :=
  FiniteDimensional.completeSpace ℂ H'

/-- The trace of the tail `Q ∘L (1 - band)` on a finite-dimensional space
decreases as the threshold decreases, by the order of the functions
`t (1 - χ_r(t))`. -/
theorem trace_comp_one_sub_energyBand_le_of_le {Q : H →L[ℂ] H} [FiniteDimensional ℂ H]
    (h0 : 0 ≤ Q) (_h1 : Q ≤ 1) {r s : ℝ} (_hr : 0 < r) (hrs : r ≤ s)
    (hχr : ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q))
    (hχs : ContinuousOn (Set.indicator (Set.Ici s) (1 : ℝ → ℝ)) (spectrum ℝ Q)) :
    (LinearMap.trace ℂ H
        ((Q ∘L (1 - energyBand Q r) : H →L[ℂ] H) : H →ₗ[ℂ] H)).re ≤
      (LinearMap.trace ℂ H
        ((Q ∘L (1 - energyBand Q s) : H →L[ℂ] H) : H →ₗ[ℂ] H)).re := by
  have hcont_r : ContinuousOn (fun t ↦ t * (1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t))
      (spectrum ℝ Q) := continuousOn_id.mul (continuousOn_const.sub hχr)
  have hcont_s : ContinuousOn (fun t ↦ t * (1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t))
      (spectrum ℝ Q) := continuousOn_id.mul (continuousOn_const.sub hχs)
  have hmono : cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t)) Q ≤
      cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t)) Q := by
    refine cfc_mono (fun t ht ↦ ?_) hcont_r hcont_s
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg h0 ht
    have hχr_t : Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t = if t ∈ Set.Ici r then 1 else 0 := by
      by_cases h : t ∈ Set.Ici r
      · rw [Set.indicator_of_mem h]; simp [h]
      · rw [Set.indicator_of_notMem h]; simp [h]
    have hχs_t : Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t = if t ∈ Set.Ici s then 1 else 0 := by
      by_cases h : t ∈ Set.Ici s
      · rw [Set.indicator_of_mem h]; simp [h]
      · rw [Set.indicator_of_notMem h]; simp [h]
    rw [hχr_t, hχs_t]
    by_cases h1 : t ∈ Set.Ici r
    · by_cases h2 : t ∈ Set.Ici s
      · simp [h1, h2]
      · simp [h1, h2, ht0]
    · by_cases h2 : t ∈ Set.Ici s
      · have h3 : t ∈ Set.Ici r := Set.mem_Ici.mpr (hrs.trans (Set.mem_Ici.mp h2))
        exact absurd h3 h1
      · simp [h1, h2]
  have hZ : 0 ≤ cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t)) Q -
      cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t)) Q :=
    sub_nonneg.mpr hmono
  have htr := (extendedTraceNorm_eq_trace _ hZ).2.1
  have htrace : LinearMap.trace ℂ H
        ((cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t)) Q -
          cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici r) (1 : ℝ → ℝ) t)) Q :
            H →L[ℂ] H) : H →ₗ[ℂ] H) =
      LinearMap.trace ℂ H
          ((Q ∘L (1 - energyBand Q s) : H →L[ℂ] H) : H →ₗ[ℂ] H) -
        LinearMap.trace ℂ H
          ((Q ∘L (1 - energyBand Q r) : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    rw [← comp_one_sub_energyBand_eq_cfc h0 hχs,
      ← comp_one_sub_energyBand_eq_cfc h0 hχr]
    exact map_sub _ _ _
  rw [htrace, Complex.sub_re, sub_nonneg] at htr
  exact htr



/-- The indicator at any positive threshold is continuous on the spectrum
of a finite-stage heat, which has finite extended trace norm. -/
theorem continuousOn_indicator_heat {ι : Type*} {l : Filter ι} {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, FiniteDimensional ℂ (K i)]
    {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (P : HeatLimit l K G 𝓗) (i : ι) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ (P.heat i)) := by
  have hT : extendedTraceNorm (P.heat i) ≠ ⊤ := by
    rw [(extendedTraceNorm_eq_trace (P.heat i) (P.heat_nonneg i)).1]
    exact ENNReal.ofReal_ne_top
  exact continuousOn_indicator_Ici_of_finite_spectrum_Ici hr
    (finite_spectrum_of_extendedTraceNorm (P.heat i) (P.heat_nonneg i)
      (P.heat_le_one i) hT (r / 2) (half_pos hr)).1

/-- The indicator at any positive threshold is continuous on the spectrum
of the limit heat. -/
theorem continuousOn_indicator_limitHeat {ι : Type*} {l : Filter ι} {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, FiniteDimensional ℂ (K i)]
    {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (P : HeatLimit l K G 𝓗) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ P.limitHeat) :=
  continuousOn_indicator_Ici_of_finite_spectrum_Ici hr
    (finite_spectrum_of_extendedTraceNorm P.limitHeat P.limitHeat_nonneg
      P.limitHeat_le_one P.extendedTraceNorm_limitHeat_ne_top (r / 2) (half_pos hr)).1

end CftAnyons
