/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Periodic extensions and smooth dilations of an interval on the line

A function which vanishes near the ends of a unit interval has a periodic extension that agrees
near every point with an integer translate of the function. Applied to a cut-off of `t ↦ t - c`,
this gives a smooth family of lifts of circle diffeomorphisms which contract an interval towards
its point `c` and fix everything outside a neighbourhood of the interval. -/

@[expose] public section

open Set Filter Topology ContDiff

/-- A function on the line which vanishes outside `[a', b'] ⊆ (a, a + 1)` has a periodic extension
of period one, and near every point the extension is an integer translate of the function. -/
theorem exists_periodic_extension {E : Type*} [Zero E] {β : ℝ → E} {a a' b' : ℝ} (ha : a < a')
    (hb : b' < a + 1) (hβ : ∀ t ∉ Icc a' b', β t = 0) :
    ∃ B : ℝ → E, Function.Periodic B 1 ∧ (∀ t ∈ Icc a (a + 1), B t = β t) ∧
      ∀ t, ∃ n : ℤ, B =ᶠ[𝓝 t] fun s ↦ β (s - n) := by
  have key (n : ℤ) (s : ℝ) (h₁ : a + n ≤ s) (h₂ : s < a + n + 1) :
      β (s - ⌊s - a⌋) = β (s - n) := by
    rw [show ⌊s - a⌋ = n from Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
  have hleft (s : ℝ) (h : s < a') : β s = 0 := hβ s fun hs ↦ absurd hs.1 (not_le.2 h)
  have hright (s : ℝ) (h : b' < s) : β s = 0 := hβ s fun hs ↦ absurd hs.2 (not_le.2 h)
  refine ⟨fun t ↦ β (t - ⌊t - a⌋), fun t ↦ ?_, fun t ht ↦ ?_, fun t ↦ ⟨⌊t - a⌋, ?_⟩⟩
  · have : t + 1 - a = t - a + 1 := by ring
    simp only [this, Int.floor_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]
  · rcases ht.2.eq_or_lt with rfl | h
    · have h := key 1 (a + 1) (by simp) (by simp)
      simp only [Int.cast_one, add_sub_cancel_right] at h
      exact h.trans ((hleft a ha).trans (hright _ hb).symm)
    · simpa using key 0 t (by simpa using ht.1) (by simpa using h)
  · set n := ⌊t - a⌋
    have h₁ : a + n ≤ t := by linarith [Int.floor_le (t - a)]
    have h₂ : t < a + n + 1 := by linarith [Int.lt_floor_add_one (t - a)]
    have h₃ : max (b' + n - 1) (a + n - 1) < t := max_lt (by linarith) (by linarith)
    filter_upwards [Ioo_mem_nhds h₃ h₂] with s hs
    obtain ⟨hs₁, hs₂⟩ := max_lt_iff.1 hs.1
    rcases le_or_gt (a + n) s with h | h
    · exact key n s h hs.2
    · have := key (n - 1) s (by push_cast; linarith) (by push_cast; linarith)
      rw [this, hright _ (by push_cast; linarith), hleft _ (by linarith)]

/-- A smooth cut-off of `t ↦ t - c`: it agrees with `t - c` on `[u, v] ∋ c`, vanishes outside
`[a', b']`, and its derivative is at most one. -/
private theorem exists_cutoff_sub {a' u c v b' : ℝ} (ha : a' < u) (huc : u ≤ c) (hcv : c ≤ v)
    (hb : v < b') :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t ∈ Icc u v, β t = t - c) ∧ (∀ t ∉ Icc a' b', β t = 0) ∧
      ∀ t, deriv β t ≤ 1 := by
  have hu : 0 < u - a' := sub_pos.2 ha
  have hv : 0 < b' - v := sub_pos.2 hb
  let p : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - a') / (u - a'))
  let q : ℝ → ℝ := fun t ↦ Real.smoothTransition ((b' - t) / (b' - v))
  have hp : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hp1 (t : ℝ) (h : u ≤ t) : p t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hu).2 (by linarith))
  have hq1 (t : ℝ) (h : t ≤ v) : q t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hv).2 (by linarith))
  have hpm : Monotone p := fun s t h ↦ Real.smoothTransition.monotone (by gcongr)
  have hqm : Antitone q := fun s t h ↦ Real.smoothTransition.monotone (by gcongr)
  have hp' (t : ℝ) : (t - c) * deriv p t ≤ 0 := by
    rcases le_or_gt t c with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpm.deriv_nonneg
    · have : p =ᶠ[𝓝 t] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds (huc.trans_lt h)] with s hs using hp1 s hs.le
      simp [this.deriv_eq]
  have hq' (t : ℝ) : (t - c) * deriv q t ≤ 0 := by
    rcases le_or_gt c t with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hqm.deriv_nonpos
    · have : q =ᶠ[𝓝 t] fun _ ↦ 1 := by
        filter_upwards [Iio_mem_nhds (h.trans_le hcv)] with s hs using hq1 s hs.le
      simp [this.deriv_eq]
  refine ⟨fun t ↦ (t - c) * (p t * q t), by fun_prop, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · simp [hp1 t ht.1, hq1 t ht.2]
  · rcases lt_or_ge t a' with h | h
    · have : p t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
      simp [this]
    · have h' : b' < t := not_le.1 fun h' ↦ ht ⟨h, h'⟩
      have : q t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hv.le)
      simp [this]
  · have hpd := (hp.differentiable (by simp) t).hasDerivAt
    have hqd := (hq.differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (fun t ↦ (t - c) * (p t * q t))
        (1 * (p t * q t) + (t - c) * (deriv p t * q t + p t * deriv q t)) t :=
      ((hasDerivAt_id' t).sub_const c).mul (hpd.mul hqd)
    rw [hd.deriv]
    have hp0 : 0 ≤ p t := Real.smoothTransition.nonneg _
    have hq0 : 0 ≤ q t := Real.smoothTransition.nonneg _
    have hpq : p t * q t ≤ 1 :=
      (mul_le_of_le_one_left hq0 (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)
    linarith [mul_nonpos_of_nonpos_of_nonneg (hp' t) hq0,
      mul_nonpos_of_nonpos_of_nonneg (hq' t) hp0]

/-- **Smooth periodic dilations.** For `a < u ≤ c ≤ v < b ≤ a + 1` there is a jointly smooth family
`F s`, commuting with the unit translation, such that `F s` is the dilation by `s` about `c` on
`[u, v]`, the identity on `[b', a' + 1]` for some `a < a' ≤ u` and `v ≤ b' < b` independent of `s`,
the identity everywhere at `s = 1`, and has positive derivative for `0 < s ≤ 1`. -/
theorem exists_contDiff_periodic_dilation {a u c v b : ℝ} (hau : a < u) (huc : u ≤ c)
    (hcv : c ≤ v) (hvb : v < b) (hba : b ≤ a + 1) :
    ∃ F : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) ∧
      (∀ s t, F s (t + 1) = F s t + 1) ∧ (∀ t, F 1 t = t) ∧
      (∀ s, ∀ t ∈ Icc u v, F s t = c + s * (t - c)) ∧
      (∃ a' b', a < a' ∧ a' ≤ u ∧ v ≤ b' ∧ b' < b ∧ ∀ s, ∀ t ∈ Icc b' (a' + 1), F s t = t) ∧
      ∀ s, 0 < s → s ≤ 1 → ∀ t, 0 < deriv (F s) t := by
  obtain ⟨a', haa', ha'u⟩ := exists_between hau
  obtain ⟨b', hvb', hb'b⟩ := exists_between hvb
  obtain ⟨β, hβ, hβc, hβ0, hβ'⟩ := exists_cutoff_sub ha'u huc hcv hvb'
  -- vanishing at the end points themselves, by continuity
  have hβ0' (t : ℝ) (ht : t ∉ Ioo a' b') : β t = 0 := by
    have hsub : (Ioo a' b')ᶜ ⊆ closure (Icc a' b')ᶜ := by
      rw [closure_compl, interior_Icc]
    have hcl : IsClosed {s | β s = 0} := isClosed_eq hβ.continuous continuous_const
    exact closure_minimal (fun s hs ↦ hβ0 s hs) hcl (hsub ht)
  obtain ⟨B, hBp, hBβ, hBl⟩ := exists_periodic_extension haa' (hb'b.trans_le hba) hβ0
  have hB : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.2 fun t ↦ by
    obtain ⟨n, hn⟩ := hBl t
    exact ContDiffAt.congr_of_eventuallyEq
      (hβ.comp (contDiff_id.sub contDiff_const)).contDiffAt hn
  have hB' (t : ℝ) : deriv B t ≤ 1 := by
    obtain ⟨n, hn⟩ := hBl t
    rw [hn.deriv_eq, deriv_comp_sub_const]
    exact hβ' _
  refine ⟨fun s t ↦ t - (1 - s) * B t, by fun_prop, fun s t ↦ ?_, fun t ↦ by simp,
    fun s t ht ↦ ?_, ⟨a', b', haa', ha'u.le, hvb'.le, hb'b, fun s t ht ↦ ?_⟩, fun s hs hs1 t ↦ ?_⟩
  · simp only [hBp t]; ring
  · simp only [hBβ t ⟨hau.le.trans ht.1, ht.2.trans (hvb.le.trans hba)⟩, hβc t ht]; ring
  · suffices B t = 0 by simp [this]
    rcases le_or_gt t (a + 1) with h | h
    · rw [hBβ t ⟨by linarith [ht.1], h⟩]
      exact hβ0' t fun h' ↦ absurd h'.2 (not_lt.2 ht.1)
    · rw [← hBp.sub_eq t, hBβ (t - 1) ⟨by linarith, by linarith [ht.2]⟩]
      exact hβ0' _ fun h' ↦ absurd h'.1 (not_lt.2 (by linarith [ht.2]))
  · have hBd := (hB.differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (fun t ↦ t - (1 - s) * B t) (1 - (1 - s) * deriv B t) t :=
      (hasDerivAt_id' t).sub (hBd.const_mul (1 - s))
    rw [hd.deriv]
    nlinarith [mul_le_mul_of_nonneg_left (hB' t) (sub_nonneg.2 hs1)]
