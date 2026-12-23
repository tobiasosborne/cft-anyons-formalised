/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.UnitAddCircleDiffeoLift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import CftAnyons.ForMathlib.DiffeoLiftGluing
import CftAnyons.ForMathlib.PeriodicDilation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Lifts of small translations near one point

The real point `x` has the turn `arctan x / π`. The lifts here translate the real points near `0` by
`t` and are the identity away from `0`. In the real coordinate they are `x ↦ x + t α(x)` with a
smooth bump `α`. -/

@[expose] public section

open Set Filter Topology UnitAddCircle
open scoped ContDiff

namespace CftAnyons

/-- A turn strictly between `-1/2` and `1/2` is that of its tangent. -/
private theorem arctan_tan_div_pi {τ : ℝ} (hτ : τ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    Real.arctan (Real.tan (Real.pi * τ)) / Real.pi = τ := by
  have hπ := Real.pi_pos
  rw [Real.arctan_tan (by nlinarith [hτ.1]) (by nlinarith [hτ.2]), mul_div_cancel_left₀ _ hπ.ne']

private theorem cos_pi_mul_pos {τ : ℝ} (hτ : τ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    0 < Real.cos (Real.pi * τ) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hτ.1, Real.pi_pos], by nlinarith [hτ.2, Real.pi_pos]⟩

/-- **Small translations near a point.** Let `-1/2 < d₀ < 0`. There is a smooth family `F t` of maps
of the line which for `0 ≤ t < r` are lifts of circle diffeomorphisms. `F 0` is the identity.
In the real coordinate `F t` is `x ↦ x + t` near `0`, and it is the identity on `[w - 1, -w]`, where
`0 < w < -d₀`. `module: point-dilation` -/
theorem exists_translation_lifts {d₀ : ℝ} (hd : -(1 / 2) < d₀) (hd' : d₀ < 0) :
    ∃ (w r : ℝ) (F : ℝ → ℝ → ℝ), 0 < w ∧ w < -d₀ ∧ 0 < r ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) ∧
      (∀ t ∈ Ico 0 r, ∃ ψ : DiffeoLift, ⇑ψ.val = F t) ∧ (∀ τ, F 0 τ = τ) ∧
      (∀ t x : ℝ, |Real.arctan x / Real.pi| ≤ w / 2 →
        F t (Real.arctan x / Real.pi) = Real.arctan (x + t) / Real.pi) ∧
      ∀ t, ∀ τ ∈ Icc (w - 1) (-w), F t τ = τ := by
  have hπ := Real.pi_pos
  obtain ⟨w, hw, hwd⟩ := exists_between (neg_pos.2 hd')
  let α : ContDiffBump (0 : ℝ) := ⟨w / 2, w, by linarith, by linarith⟩
  have hαs : ContDiff ℝ ∞ α := α.contDiff
  have hα0 (τ : ℝ) (h : w ≤ |τ|) : α τ = 0 := α.zero_of_le_dist (by simpa using h)
  have hα1 (τ : ℝ) (h : |τ| ≤ w / 2) : α τ = 1 :=
    α.one_of_mem_closedBall (by simpa using h)
  obtain ⟨M, hM⟩ := (hαs.continuous_deriv (by simp)).bounded_above_of_compact_support
    α.hasCompactSupport.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- the displacement near `0`
  let β (τ t : ℝ) : ℝ := if τ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) then
    Real.arctan (Real.tan (Real.pi * τ) + t * α τ) / Real.pi - τ else 0
  have hβ0 (τ : ℝ) (h : w ≤ |τ|) : β τ = 0 := funext fun t ↦ by
    refine ite_eq_right_iff.2 fun hτ ↦ ?_
    rw [hα0 τ h, mul_zero, add_zero, arctan_tan_div_pi hτ, sub_self]
  have hβs (p : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ β p.2 p.1) p := by
    rcases lt_or_ge |p.2| (1 / 2) with h | h
    · have hτ := abs_lt.1 h
      have hev : (fun p : ℝ × ℝ ↦ β p.2 p.1) =ᶠ[𝓝 p] fun p ↦
          Real.arctan (Real.tan (Real.pi * p.2) + p.1 * α p.2) / Real.pi - p.2 := by
        filter_upwards [continuous_snd.continuousAt.eventually (Ioo_mem_nhds hτ.1 hτ.2)] with q hq
        exact ite_eq_left hq
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have htan : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ Real.tan (Real.pi * p.2)) p :=
        ContDiffAt.comp (g := Real.tan) p (Real.contDiffAt_tan.2 (cos_pi_mul_pos hτ).ne')
          (contDiffAt_const.mul contDiffAt_snd)
      exact ((Real.contDiff_arctan.contDiffAt.comp p (htan.add
        (contDiffAt_fst.mul (hαs.contDiffAt.comp p contDiffAt_snd)))).div_const _).sub
          contDiffAt_snd
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.eventually
        (Ioi_mem_nhds (by linarith : w < |p.2|))] with q hq
      rw [hβ0 q.2 (le_of_lt hq), Pi.zero_apply]
  obtain ⟨P, hP, hPβ, hloc⟩ := exists_periodic_extension (β := β) (a := -(1 / 2)) (a' := -w)
    (b' := w) (by linarith) (by linarith) fun τ h ↦ hβ0 τ (by
      by_contra! h'
      exact h ⟨(abs_lt.1 h').1.le, (abs_lt.1 h').2.le⟩)
  let F (t τ : ℝ) : ℝ := τ + P τ t
  have hFs : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) := by
    refine contDiff_snd.add (contDiff_iff_contDiffAt.2 fun p ↦ ?_)
    obtain ⟨n, hn⟩ := hloc p.2
    refine ((hβs (p.1, p.2 - n)).comp p (f := fun p : ℝ × ℝ ↦ (p.1, p.2 - (n : ℝ)))
      (by fun_prop)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually hn] with q hq
    exact congrFun hq q.1
  have hFadd (t τ : ℝ) : F t (τ + 1) = F t τ + 1 := by
    simp only [F, hP τ]
    ring
  have hFin (t : ℝ) {τ : ℝ} (hτ : τ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
      F t τ = Real.arctan (Real.tan (Real.pi * τ) + t * α τ) / Real.pi := by
    simp only [F]
    rw [hPβ τ ⟨hτ.1.le, by linarith [hτ.2]⟩, show β τ t = _ from ite_eq_left hτ, add_sub_cancel]
  have hFid (t τ : ℝ) (hτ : τ ∈ Icc (w - 1) (-w)) : F t τ = τ := by
    simp only [F, add_eq_left]
    rcases le_total (-(1 / 2)) τ with h | h
    · rw [hPβ τ ⟨h, by linarith [hτ.2]⟩, hβ0 τ (by linarith [neg_le_abs τ, hτ.2]), Pi.zero_apply]
    · rw [← hP τ, hPβ (τ + 1) ⟨by linarith [hτ.1], by linarith⟩,
        hβ0 _ (by linarith [le_abs_self (τ + 1), hτ.1]), Pi.zero_apply]
  have hF' (t : ℝ) (ht : t ∈ Ico 0 (Real.pi / (1 + M))) (τ : ℝ)
      (hτ : τ ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) : 0 < deriv (F t) τ := by
    rcases hτ.1.eq_or_lt with rfl | h
    · have : F t =ᶠ[𝓝 (-(1 / 2))] fun τ ↦ τ := by
        filter_upwards [Icc_mem_nhds (by linarith : w - 1 < -(1 / 2))
          (by linarith : -(1 / 2) < -w)] with τ hτ using hFid t τ hτ
      rw [this.deriv_eq, deriv_id'']
      exact one_pos
    · have hev : F t =ᶠ[𝓝 τ] fun τ ↦
          Real.arctan (Real.tan (Real.pi * τ) + t * α τ) / Real.pi := by
        filter_upwards [Ioo_mem_nhds h hτ.2] with σ hσ using hFin t hσ
      have hc := cos_pi_mul_pos ⟨h, hτ.2⟩
      have hd : HasDerivAt (fun τ ↦ Real.tan (Real.pi * τ) + t * α τ)
          (1 / Real.cos (Real.pi * τ) ^ 2 * (Real.pi * 1) + t * deriv α τ) τ :=
        ((Real.hasDerivAt_tan hc.ne').comp τ ((hasDerivAt_id' τ).const_mul Real.pi)).add
          ((hαs.differentiable (by simp) τ).hasDerivAt.const_mul t)
      rw [hev.deriv_eq, (hd.arctan.div_const Real.pi).deriv]
      have h₁ : 1 ≤ 1 / Real.cos (Real.pi * τ) ^ 2 :=
        (one_le_div (by positivity)).2 (pow_le_one₀ hc.le (Real.cos_le_one _))
      have h₂ : t * (1 + M) < Real.pi := (lt_div_iff₀ (by linarith)).1 ht.2
      have h₃ : -(t * M) ≤ t * deriv α τ := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hM τ)) ht.1
      have h₄ : 0 < 1 / Real.cos (Real.pi * τ) ^ 2 * (Real.pi * 1) + t * deriv α τ := by
        nlinarith [ht.1]
      positivity
  refine ⟨w, Real.pi / (1 + M), F, hw, hwd, by positivity, hFs, fun t ht ↦ ?_, fun τ ↦ ?_,
    fun t x hx ↦ ?_, hFid⟩
  · refine (DiffeoLift.exists_coe_eq (hFs.comp (contDiff_const.prodMk contDiff_id)) (hFadd t)
      fun τ ↦ ?_).imp fun _ h ↦ h
    have hper : Function.Periodic (deriv (F t)) 1 := fun σ ↦ by
      rw [← deriv_comp_add_const, funext (hFadd t), deriv_add_const]
    obtain ⟨σ, hσ, hτσ⟩ := hper.exists_mem_Ico one_pos τ (-(1 / 2))
    exact hτσ ▸ hF' t ht σ ⟨hσ.1, by linarith [hσ.2]⟩
  · have hper : Function.Periodic (fun τ ↦ F 0 τ - τ) 1 := fun σ ↦ by
      simp only [hFadd, add_sub_add_right_eq_sub]
    obtain ⟨σ, hσ, hτσ⟩ := hper.exists_mem_Ico one_pos τ (-(1 / 2))
    refine sub_eq_zero.1 (hτσ.trans (sub_eq_zero.2 ?_))
    rcases hσ.1.eq_or_lt with rfl | h
    · exact hFid 0 _ ⟨by linarith, by linarith⟩
    · have hσ' : σ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨h, by linarith [hσ.2]⟩
      rw [hFin 0 hσ', zero_mul, add_zero, arctan_tan_div_pi hσ']
  · have h := abs_le.1 hx
    rw [hFin t ⟨by linarith, by linarith⟩, hα1 _ hx, mul_one, mul_div_cancel₀ _ hπ.ne',
      Real.tan_arctan]

end CftAnyons
