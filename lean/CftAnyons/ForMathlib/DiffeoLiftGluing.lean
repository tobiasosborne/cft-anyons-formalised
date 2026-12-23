/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.UnitAddCircleDiffeoLift
import CftAnyons.ForMathlib.PeriodicDilation
import CftAnyons.ForMathlib.PeriodicHomeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Gluing and cutting off lifts of circle diffeomorphisms

Two lifts that agree near two points `p < q < p + 1` can be exchanged at these points. A lift that
moves the points near `c` towards `c` can be cut off: it agrees with another lift near `c`, and that
one is the identity away from `c`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace UnitAddCircle.DiffeoLift

/-- A smooth map of the line with positive derivative that commutes with the translation by one is a
lift. -/
theorem exists_coe_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hadd : ∀ t, f (t + 1) = f t + 1)
    (hpos : ∀ t, 0 < deriv f t) : ∃ φ : DiffeoLift, ⇑φ.val = f := by
  obtain ⟨e, rfl, hm, hs, -⟩ := exists_homeomorph_of_deriv_pos_of_add_one hf hadd hpos
  exact ⟨⟨e, hm, hf, hs, hadd⟩, rfl⟩

/-- **Gluing of lifts.** If two lifts agree near `p` and near `q`, where `p < q < p + 1`, then some
lift is the first one on `[p, q]` and the second one on `[q, p + 1]`. -/
theorem exists_glue (φ ψ : DiffeoLift) {p q : ℝ} (hpq : p < q) (hqp : q < p + 1)
    (hp : ∀ᶠ t in 𝓝 p, φ.val t = ψ.val t) (hq : ∀ᶠ t in 𝓝 q, φ.val t = ψ.val t) :
    ∃ χ : DiffeoLift, (∀ t ∈ Icc p q, χ.val t = φ.val t) ∧
      ∀ t ∈ Icc q (p + 1), χ.val t = ψ.val t := by
  obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.1 hp
  obtain ⟨δ, hδ, hδq⟩ := Metric.eventually_nhds_iff.1 hq
  let β (t : ℝ) : ℝ := if t ∈ Ioo q (p + 1) then ψ.val t - φ.val t else 0
  have hβq (t : ℝ) (ht : t < q + δ) : β t = 0 := by
    refine ite_eq_right_iff.2 fun h ↦ sub_eq_zero.2 (hδq ?_).symm
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h.1]
  have hβp (t : ℝ) (ht : p + 1 - ε < t) : β t = 0 := by
    refine ite_eq_right_iff.2 fun h ↦ sub_eq_zero.2 ?_
    have := hεp (y := t - 1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h.2])
    rw [← sub_add_cancel t 1, φ.add_one, ψ.add_one, this]
  obtain ⟨B, hB, hBβ, hloc⟩ := exists_periodic_extension (β := β) (a := p) (a' := q + δ)
    (b' := p + 1 - ε) (by linarith) (by linarith) fun t ht ↦ by
      rcases lt_or_ge t (q + δ) with h | h
      · exact hβq t h
      · exact hβp t (not_le.1 fun h' ↦ ht ⟨h, h'⟩)
  -- near every point the sum is one of the two lifts
  have hev (t : ℝ) : (fun s ↦ φ.val s + B s) =ᶠ[𝓝 t] φ.val ∨
      (fun s ↦ φ.val s + B s) =ᶠ[𝓝 t] ψ.val := by
    obtain ⟨n, hn⟩ := hloc t
    have hc : Tendsto (fun s : ℝ ↦ s - n) (𝓝 t) (𝓝 (t - n)) :=
      (continuous_id.sub continuous_const).tendsto t
    have hper : Function.Periodic (fun s ↦ ψ.val s - φ.val s) 1 := fun s ↦ by
      simp only [φ.add_one, ψ.add_one, add_sub_add_right_eq_sub]
    have hint (s : ℝ) : ψ.val (s - n) - φ.val (s - n) = ψ.val s - φ.val s := by
      simpa using hper.sub_int_mul_eq n (x := s)
    rcases lt_or_ge (t - n) (q + δ) with h | h
    · refine .inl ?_
      filter_upwards [hn, hc.eventually (Iio_mem_nhds h)] with s hs hs'
      rw [hs, hβq _ hs', add_zero]
    · rcases lt_or_ge (p + 1 - ε) (t - n) with h' | h'
      · refine .inl ?_
        filter_upwards [hn, hc.eventually (Ioi_mem_nhds h')] with s hs hs'
        rw [hs, hβp _ hs', add_zero]
      · refine .inr ?_
        have hm : Ioo q (p + 1) ∈ 𝓝 (t - n) := Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [hn, hc.eventually hm] with s hs hs'
        rw [hs, show β (s - n) = _ from ite_eq_left hs', hint, add_sub_cancel]
  obtain ⟨χ, hχ⟩ := exists_coe_eq (f := fun s ↦ φ.val s + B s)
    (contDiff_iff_contDiffAt.2 fun t ↦ (hev t).elim
      (fun h ↦ φ.contDiff.contDiffAt.congr_of_eventuallyEq h)
      fun h ↦ ψ.contDiff.contDiffAt.congr_of_eventuallyEq h)
    (fun t ↦ by simp only [φ.add_one, hB t]; ring)
    fun t ↦ (hev t).elim (fun h ↦ h.deriv_eq ▸ φ.deriv_pos t) fun h ↦ h.deriv_eq ▸ ψ.deriv_pos t
  refine ⟨χ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hχ]
    beta_reduce
    rw [hBβ t ⟨ht.1, ht.2.trans hqp.le⟩, hβq t (by linarith [ht.2]), add_zero]
  · rw [hχ]
    beta_reduce
    rw [hBβ t ⟨hpq.le.trans ht.1, ht.2⟩]
    by_cases h : t ∈ Ioo q (p + 1)
    · rw [show β t = _ from ite_eq_left h, add_sub_cancel]
    · rw [show β t = _ from ite_eq_right h, add_zero]
      rcases ht.1.eq_or_lt with rfl | h'
      · exact hq.self_of_nhds
      · obtain rfl : t = p + 1 := ht.2.antisymm (not_lt.1 fun h'' ↦ h ⟨h', h''⟩)
        rw [φ.add_one, ψ.add_one, hp.self_of_nhds]

/-- A smooth function `β` with `-1 < β'` that vanishes outside `[a', b'] ⊆ (a, a + 1)` is the
displacement of a lift on `[a, a + 1]`. -/
private theorem exists_eq_add {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ t, -1 < deriv β t)
    {a a' b' : ℝ} (ha : a < a') (hb : b' < a + 1) (h0 : ∀ t ∉ Icc a' b', β t = 0) :
    ∃ χ : DiffeoLift, ∀ t ∈ Icc a (a + 1), χ.val t = t + β t := by
  obtain ⟨B, hB, hBβ, hloc⟩ := exists_periodic_extension ha hb h0
  have hBs : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.2 fun t ↦ by
    obtain ⟨n, hn⟩ := hloc t
    exact ContDiffAt.congr_of_eventuallyEq
      (hβ.comp (contDiff_id.sub contDiff_const)).contDiffAt hn
  obtain ⟨χ, hχ⟩ := exists_coe_eq (f := fun t ↦ t + B t) (contDiff_id.add hBs)
    (fun t ↦ by simp only [hB t]; ring) fun t ↦ by
      obtain ⟨n, hn⟩ := hloc t
      have hd : HasDerivAt (fun t ↦ t + B t) (1 + deriv B t) t :=
        (hasDerivAt_id' t).add (hBs.differentiable (by simp) t).hasDerivAt
      rw [hd.deriv, hn.deriv_eq, deriv_comp_sub_const]
      linarith [hβ' (t - n)]
  exact ⟨χ, fun t ht ↦ by rw [hχ, ← hBβ t ht]⟩

/-- **Cut-off of a contraction.** If the lift `φ` moves the points of `[u', v']` towards `c`, then
some lift is `φ` on `[u, v]` and the identity on `[v', u' + 1]`. Here
`u' < u < c < v < v' < u' + 1`. -/
theorem exists_cutoff (φ : DiffeoLift) {u' u c v v' : ℝ} (hu : u' < u) (huc : u < c) (hcv : c < v)
    (hv : v < v') (hvu : v' < u' + 1) (hl : ∀ t ∈ Icc u' c, t ≤ φ.val t)
    (hr : ∀ t ∈ Icc c v', φ.val t ≤ t) :
    ∃ χ : DiffeoLift, (∀ t ∈ Icc u v, χ.val t = φ.val t) ∧
      ∀ t ∈ Icc v' (u' + 1), χ.val t = t := by
  have hu₀ : 0 < u - u' := sub_pos.2 hu
  have hv₀ : 0 < v' - v := sub_pos.2 hv
  let p : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - u') / (u - u'))
  let q : ℝ → ℝ := fun t ↦ Real.smoothTransition ((v' - t) / (v' - v))
  let β : ℝ → ℝ := fun t ↦ (φ.val t - t) * (p t * q t)
  have hφ := φ.contDiff
  have hp : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hp1 (t : ℝ) (h : u ≤ t) : p t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hu₀).2 (by linarith))
  have hq1 (t : ℝ) (h : t ≤ v) : q t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hv₀).2 (by linarith))
  have hp0 (t : ℝ) (h : t ≤ u') : p t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hu₀.le)
  have hq0 (t : ℝ) (h : v' ≤ t) : q t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hv₀.le)
  have hpm : Monotone p := fun s t h ↦ Real.smoothTransition.monotone (by gcongr)
  have hqm : Antitone q := fun s t h ↦ Real.smoothTransition.monotone (by gcongr)
  have hp' (t : ℝ) : 0 ≤ (φ.val t - t) * deriv p t := by
    by_cases ht : t ∈ Icc u' c
    · exact mul_nonneg (sub_nonneg.2 (hl t ht)) hpm.deriv_nonneg
    · have : deriv p t = 0 := by
        rcases lt_or_ge t u' with h | h
        · have : p =ᶠ[𝓝 t] fun _ ↦ 0 := by
            filter_upwards [Iio_mem_nhds h] with s hs using hp0 s hs.le
          simp [this.deriv_eq]
        · have : p =ᶠ[𝓝 t] fun _ ↦ 1 := by
            filter_upwards [Ioi_mem_nhds (huc.trans (not_le.1 fun h' ↦ ht ⟨h, h'⟩))] with s hs
              using hp1 s hs.le
          simp [this.deriv_eq]
      rw [this, mul_zero]
  have hq' (t : ℝ) : 0 ≤ (φ.val t - t) * deriv q t := by
    by_cases ht : t ∈ Icc c v'
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hr t ht)) hqm.deriv_nonpos
    · have : deriv q t = 0 := by
        rcases lt_or_ge v' t with h | h
        · have : q =ᶠ[𝓝 t] fun _ ↦ 0 := by
            filter_upwards [Ioi_mem_nhds h] with s hs using hq0 s hs.le
          simp [this.deriv_eq]
        · have : q =ᶠ[𝓝 t] fun _ ↦ 1 := by
            filter_upwards [Iio_mem_nhds ((not_le.1 fun h' ↦ ht ⟨h', h⟩).trans hcv)] with s hs
              using hq1 s hs.le
          simp [this.deriv_eq]
      rw [this, mul_zero]
  have hβ' (t : ℝ) : -1 < deriv β t := by
    have hd : HasDerivAt β ((deriv φ.val t - 1) * (p t * q t) +
        (φ.val t - t) * (deriv p t * q t + p t * deriv q t)) t :=
      ((φ.hasDerivAt t).sub (hasDerivAt_id' t)).mul
        ((hp.differentiable (by simp) t).hasDerivAt.mul
          (hq.differentiable (by simp) t).hasDerivAt)
    rw [hd.deriv]
    have h0p : 0 ≤ p t := Real.smoothTransition.nonneg _
    have h0q : 0 ≤ q t := Real.smoothTransition.nonneg _
    have hpq : p t * q t ≤ 1 := (mul_le_of_le_one_left h0q
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
    have h₁ : -1 < (deriv φ.val t - 1) * (p t * q t) := by
      rcases hpq.eq_or_lt with h | h
      · rw [h]; linarith [φ.deriv_pos t]
      · linarith [mul_nonneg (φ.deriv_pos t).le (mul_nonneg h0p h0q)]
    linarith [mul_nonneg (hp' t) h0q, mul_nonneg (hq' t) h0p]
  have hβ0 (t : ℝ) (ht : t ∉ Ioo u' v') : β t = 0 := by
    rcases le_or_gt t u' with h | h
    · simp [β, hp0 t h]
    · simp [β, hq0 t (not_lt.1 fun h' ↦ ht ⟨h, h'⟩)]
  obtain ⟨a, ha, ha'⟩ : ∃ a, v' - 1 < a ∧ a < u' := exists_between (by linarith)
  obtain ⟨χ, hχ⟩ := exists_eq_add (β := β) (by fun_prop) hβ' ha' (by linarith : v' < a + 1)
    fun t ht ↦ hβ0 t fun h ↦ ht (Ioo_subset_Icc_self h)
  refine ⟨χ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hχ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp [β, hp1 t ht.1, hq1 t ht.2]
  · rcases le_or_gt t (a + 1) with h | h
    · rw [hχ t ⟨by linarith [ht.1], h⟩, hβ0 t fun h' ↦ ht.1.not_gt h'.2, add_zero]
    · rw [← sub_add_cancel t 1, χ.add_one, hχ (t - 1) ⟨by linarith, by linarith [ht.2]⟩,
        hβ0 _ fun h' ↦ h'.1.not_ge (by linarith [ht.2]), add_zero]

end UnitAddCircle.DiffeoLift
