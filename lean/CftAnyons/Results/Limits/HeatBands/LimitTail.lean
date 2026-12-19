/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.HeatBands.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The tail of the limit heat at a small regular threshold

For a positive contraction `X` of finite extended trace norm and `ε > 0`
there is a regular threshold `s ∈ (0, 1]` with `‖X (1 - band)‖₁ < ε`:
in a Hilbert basis the diagonal of the tail is dominated by that of `X`
off a finite head and by `s` on the head.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem mem_spectrum_Icc_of_nonneg_le_one' {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    {x : ℝ} (hx : x ∈ spectrum ℝ Q) : x ∈ Set.Icc 0 1 :=
  ⟨spectrum_nonneg_of_nonneg h0 hx,
    (CFC.le_one_iff (R := ℝ) Q (IsSelfAdjoint.of_nonneg h0)).mp h1 x hx⟩

omit [CompleteSpace H] in
private theorem continuousOn_indicator_Ici_of_not_mem' {Q : H →L[ℂ] H} {r : ℝ}
    (hr : r ∉ spectrum ℝ Q) :
    ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q) := by
  intro x hx
  have hxr : x ≠ r := fun h ↦ hr (h ▸ hx)
  rcases lt_or_gt_of_ne hxr with h | h
  · apply ContinuousAt.continuousWithinAt
    have hev : Set.indicator (Set.Ici r) (1 : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      filter_upwards [isOpen_Iio.mem_nhds h] with y hy
      have hny : y ∉ Set.Ici r := not_le.mpr hy
      simp [Set.indicator_of_notMem hny]
    exact Filter.EventuallyEq.continuousAt hev
  · apply ContinuousAt.continuousWithinAt
    have hev : Set.indicator (Set.Ici r) (1 : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ ↦ 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with y hy
      have hny : y ∈ Set.Ici r := le_of_lt hy
      simp [Set.indicator_of_mem hny]
    exact Filter.EventuallyEq.continuousAt hev

/-- At a regular threshold, `X ∘L band` and `X ∘L (1 - band)` are the values
of `t ↦ t χ(t)` and `t ↦ t (1 - χ(t))`, both positive, and the tail has
operator norm at most `s`. -/
private theorem band_facts_of_regular {X : H →L[ℂ] H} (h0 : 0 ≤ X) (h1 : X ≤ 1) {s : ℝ}
    (hs : 0 < s) (hreg : s ∉ spectrum ℝ X) :
    X ∘L (1 - energyBand X s) =
        cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t)) X ∧
      0 ≤ X ∘L (1 - energyBand X s) ∧ 0 ≤ X ∘L energyBand X s ∧
      ‖X ∘L (1 - energyBand X s)‖ ≤ s := by
  have hsa : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  have hχ : ContinuousOn (Set.indicator (Set.Ici s) (1 : ℝ → ℝ)) (spectrum ℝ X) :=
    continuousOn_indicator_Ici_of_not_mem' hreg
  have hone_sub : (1 : H →L[ℂ] H) - energyBand X s =
      cfc (fun t ↦ 1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t) X := by
    have hsum : cfc (fun t ↦ 1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t) X +
        energyBand X s = 1 := by
      have h := cfc_add X (fun t ↦ 1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t)
        (Set.indicator (Set.Ici s) (1 : ℝ → ℝ)) (continuousOn_const.sub hχ) hχ
      have hfun : (fun x ↦ (1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) x) +
          Set.indicator (Set.Ici s) (1 : ℝ → ℝ) x) = 1 := by
        funext x
        simp
      rw [hfun, cfc_one ℝ X] at h
      exact h.symm
    calc (1 : H →L[ℂ] H) - energyBand X s
        = (cfc (fun t ↦ 1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t) X +
            energyBand X s) - energyBand X s := by rw [hsum]
      _ = cfc (fun t ↦ 1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t) X :=
          add_sub_cancel_right _ _
  have htail : X ∘L (1 - energyBand X s) =
      cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t)) X := by
    calc X ∘L (1 - energyBand X s)
        = cfc id X * cfc (fun t ↦ 1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t) X := by
          rw [hone_sub, cfc_id ℝ X]
          rfl
      _ = cfc (fun t ↦ t * (1 - Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t)) X :=
          (cfc_mul id _ X continuousOn_id (continuousOn_const.sub hχ)).symm
  have hhead : X ∘L energyBand X s =
      cfc (fun t ↦ t * Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t) X := by
    calc X ∘L energyBand X s
        = cfc id X * cfc (Set.indicator (Set.Ici s) (1 : ℝ → ℝ)) X := by
          rw [cfc_id ℝ X]
          rfl
      _ = cfc (fun t ↦ t * Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t) X :=
          (cfc_mul id _ X continuousOn_id hχ).symm
  have hχval : ∀ t : ℝ, Set.indicator (Set.Ici s) (1 : ℝ → ℝ) t =
      if t ∈ Set.Ici s then 1 else 0 := fun t ↦ by
    by_cases ht : t ∈ Set.Ici s
    · rw [Set.indicator_of_mem ht]; simp [ht]
    · rw [Set.indicator_of_notMem ht]; simp [ht]
  refine ⟨htail, ?_, ?_, ?_⟩
  · rw [htail]
    refine cfc_nonneg fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (mem_spectrum_Icc_of_nonneg_le_one' h0 h1 ht).1
    rw [hχval t]
    split_ifs with hts
    · simp
    · simp [ht0]
  · rw [hhead]
    refine cfc_nonneg fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (mem_spectrum_Icc_of_nonneg_le_one' h0 h1 ht).1
    rw [hχval t]
    split_ifs with hts
    · simp [ht0]
    · simp
  · rw [htail]
    refine norm_cfc_le hs.le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (mem_spectrum_Icc_of_nonneg_le_one' h0 h1 ht).1
    rw [hχval t]
    split_ifs with hts
    · simp [hs.le]
    · have hts' : t < s := not_le.mp (Set.mem_Ici.not.mp hts)
      simp only [sub_zero, mul_one, Real.norm_of_nonneg ht0]
      exact hts'.le

private theorem exists_finset_tsum_compl_lt {κ : Type*} {a : κ → ℝ≥0∞}
    (ha : ∑' n, a n ≠ ⊤) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F : Finset κ, ∑' n : ↥((F : Set κ)ᶜ), a n < δ := by
  classical
  by_contra hcon
  have hge : ∀ F : Finset κ, δ ≤ ∑' n : ↥((F : Set κ)ᶜ), a n :=
    fun F ↦ not_lt.mp (not_exists.mp hcon F)
  have hsumδ : ∀ F : Finset κ, (∑ i ∈ F, a i) + δ ≤ ∑' n, a n := by
    intro F
    rw [← sum_add_tsum_compl F a]
    exact add_le_add_right (hge F) _
  have h2 : (∑' n, a n) + δ ≤ ∑' n, a n := by
    have h := iSup_le hsumδ
    rwa [← ENNReal.iSup_add, ← tsum_eq_iSup_sum] at h
  exact (not_le_of_gt (ENNReal.lt_add_right ha (ne_of_gt hδ))) h2

private theorem extendedTraceNorm_eq_tsum_ofReal {Z : H →L[ℂ] H} (hZ : 0 ≤ Z)
    {κ : Type*} (b : HilbertBasis κ ℂ H) :
    extendedTraceNorm Z = ∑' n, ENNReal.ofReal (⟪b n, Z (b n)⟫_ℂ).re := by
  rw [extendedTraceNorm_eq_tsum Z hZ b]
  exact tsum_congr fun n ↦ by
    rw [eNorm_eq_ofReal_norm, (norm_inner_self_of_nonneg Z hZ (b n)).1]

/-- Below a small regular threshold the tail of `X` carries less than `ε`
of the extended trace norm. `module: heat-bands.limit_tail` -/
theorem exists_extendedTraceNorm_tail_lt (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hT : extendedTraceNorm X ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ Set.Ioc (0 : ℝ) 1, s ∉ spectrum ℝ X ∧
      extendedTraceNorm (X ∘L (1 - energyBand X s)) < ENNReal.ofReal ε := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hXtsum := extendedTraceNorm_eq_tsum_ofReal h0 b
  obtain ⟨F, hF⟩ := exists_finset_tsum_compl_lt
    (a := fun n ↦ ENNReal.ofReal (⟪b n, X (b n)⟫_ℂ).re)
    (by rw [← hXtsum]; exact hT) (ENNReal.ofReal_pos.mpr (half_pos hε))
  set ρ : ℝ := min 1 (ε / (2 * (F.card + 1))) with hρdef
  have hcard1 : (0 : ℝ) < (F.card + 1 : ℝ) := by positivity
  have hρpos : 0 < ρ := lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρle : ρ ≤ ε / (2 * (F.card + 1)) := min_le_right _ _
  have hcardρ : (F.card : ℝ) * ρ < ε / 2 := by
    have h2 : (F.card : ℝ) * ρ ≤ (F.card : ℝ) * (ε / (2 * (F.card + 1))) :=
      mul_le_mul_of_nonneg_left hρle (Nat.cast_nonneg _)
    have h3 : (F.card : ℝ) * (ε / (2 * (F.card + 1))) < ε / 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (F.card + 1))]
      have hc : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact h2.trans_lt h3
  have hfin := (finite_spectrum_of_extendedTraceNorm X h0 h1 hT (ρ / 2)
    (half_pos hρpos)).1
  obtain ⟨s, hsIoc, hsnot⟩ := (Set.Ioc_infinite (half_lt_self hρpos)).exists_notMem_finite hfin
  have hsreg : s ∉ spectrum ℝ X := fun hs ↦ hsnot ⟨hs, hsIoc.1.le⟩
  have hs0 : 0 < s := (half_pos hρpos).trans hsIoc.1
  have hs1 : s ≤ 1 := hsIoc.2.trans hρ1
  have hcards : (F.card : ℝ) * s < ε / 2 :=
    (mul_le_mul_of_nonneg_left hsIoc.2 (Nat.cast_nonneg _)).trans_lt hcardρ
  obtain ⟨htail, hYpos, hXbandpos, hYnorm⟩ := band_facts_of_regular h0 h1 hs0 hsreg
  set Y := X ∘L (1 - energyBand X s) with hYdef
  have hXY : X - Y = X ∘L energyBand X s := by
    ext x
    simp [hYdef, sub_apply, ContinuousLinearMap.comp_apply]
  have hdYle : ∀ n, (⟪b n, Y (b n)⟫_ℂ).re ≤ (⟪b n, X (b n)⟫_ℂ).re := by
    intro n
    have h := (norm_inner_self_of_nonneg (X ∘L energyBand X s) hXbandpos (b n)).2.1
    rw [← hXY, sub_apply, inner_sub_right, Complex.sub_re,
      sub_nonneg] at h
    exact h
  have hdYs : ∀ n, (⟪b n, Y (b n)⟫_ℂ).re ≤ s := by
    intro n
    have hb1 : ‖b n‖ = 1 := b.orthonormal.norm_eq_one n
    calc (⟪b n, Y (b n)⟫_ℂ).re ≤ ‖⟪b n, Y (b n)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖b n‖ * ‖Y (b n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖Y‖ := by
          rw [hb1, one_mul]
          calc ‖Y (b n)‖ ≤ ‖Y‖ * ‖b n‖ := Y.le_opNorm _
            _ = ‖Y‖ := by rw [hb1, mul_one]
      _ ≤ s := hYnorm
  have hYtsum := extendedTraceNorm_eq_tsum_ofReal hYpos b
  have hFbound : (∑ n ∈ F, ENNReal.ofReal (⟪b n, Y (b n)⟫_ℂ).re) ≤
      ENNReal.ofReal ((F.card : ℝ) * s) := by
    calc (∑ n ∈ F, ENNReal.ofReal (⟪b n, Y (b n)⟫_ℂ).re)
        ≤ ∑ _n ∈ F, ENNReal.ofReal s :=
          Finset.sum_le_sum fun n _ ↦ ENNReal.ofReal_le_ofReal (hdYs n)
      _ = ENNReal.ofReal ((F.card : ℝ) * s) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hCompl : (∑' n : ↥((F : Set w)ᶜ), ENNReal.ofReal (⟪b n, Y (b n)⟫_ℂ).re) ≤
      ∑' n : ↥((F : Set w)ᶜ), ENNReal.ofReal (⟪b n, X (b n)⟫_ℂ).re :=
    tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (hdYle n)
  have hfinal : extendedTraceNorm Y < ENNReal.ofReal ε := by
    calc extendedTraceNorm Y
        = (∑ n ∈ F, ENNReal.ofReal (⟪b n, Y (b n)⟫_ℂ).re) +
            ∑' n : ↥((F : Set w)ᶜ), ENNReal.ofReal (⟪b n, Y (b n)⟫_ℂ).re := by
          rw [hYtsum, sum_add_tsum_compl]
      _ ≤ ENNReal.ofReal ((F.card : ℝ) * s) +
            ∑' n : ↥((F : Set w)ᶜ), ENNReal.ofReal (⟪b n, Y (b n)⟫_ℂ).re :=
          add_le_add_left hFbound _
      _ < ENNReal.ofReal ((F.card : ℝ) * s) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (hCompl.trans_lt hF)
      _ = ENNReal.ofReal ((F.card : ℝ) * s + ε / 2) :=
          (ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hs0.le) (half_pos hε).le).symm
      _ < ENNReal.ofReal ε :=
          (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
  exact ⟨s, ⟨hs0, hs1⟩, hsreg, hfinal⟩

end CftAnyons
