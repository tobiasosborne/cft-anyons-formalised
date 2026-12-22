/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GevreyBump
public import CftAnyons.ForMathlib.ExpLogBounds
public import CftAnyons.Results.Modes.GevreyBumpBound.Bound
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The Gevrey bump is smooth with Gevrey derivative bounds

For `s₀ > 1`, the Gevrey bump `CftAnyons.gevreyBump s₀` is smooth, and its
iterated derivatives satisfy a Gevrey bound of order `s₀`. The proof applies
Cauchy's estimate to the holomorphic extension `z ↦ exp (-z ^ (-p))`,
`p = 1 / (s₀ - 1)`, on discs of radius `c * x` about points `x > 0`, with
`c = log (3 / 2) / (p + log (3 / 2))`, and passes from complex to real
derivatives at every order.
-/

@[expose] public section

open scoped ContDiff Topology
open Filter

namespace CftAnyons

/-- The exponent `p = 1 / (s₀ - 1)` of the Gevrey bump. -/
private noncomputable def gevreyP (s₀ : ℝ) : ℝ := 1 / (s₀ - 1)

/-- The relative radius `c = log (3 / 2) / (p + log (3 / 2))` of the discs
used in Cauchy's estimate for the Gevrey bump. -/
private noncomputable def gevreyC (s₀ : ℝ) : ℝ :=
  Real.log (3 / 2) / (gevreyP s₀ + Real.log (3 / 2))

/-- The holomorphic extension `z ↦ exp (-z ^ (-p))` of the Gevrey bump,
with the principal complex power. -/
private noncomputable def gevreyComplex (s₀ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z ^ (-((gevreyP s₀ : ℝ) : ℂ))))

/-- The candidate `n`-th derivative of the Gevrey bump: the real part of
the `n`-th complex derivative of its holomorphic extension for `x > 0`,
and `0` for `x ≤ 0`. -/
private noncomputable def gevreyG (s₀ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then (iteratedDeriv n (gevreyComplex s₀) (x : ℂ)).re else 0

private theorem gevreyP_pos {s₀ : ℝ} (hs : 1 < s₀) : 0 < gevreyP s₀ :=
  one_div_pos.2 (sub_pos.2 hs)

private theorem log_three_halves_pos : 0 < Real.log (3 / 2) :=
  Real.log_pos (by norm_num)

private theorem gevreyC_pos {s₀ : ℝ} (hs : 1 < s₀) : 0 < gevreyC s₀ := by
  have hp := gevreyP_pos hs
  have hL := log_three_halves_pos
  exact div_pos hL (by positivity)

private theorem gevreyC_lt_one {s₀ : ℝ} (hs : 1 < s₀) : gevreyC s₀ < 1 := by
  have hp := gevreyP_pos hs
  have hL := log_three_halves_pos
  rw [gevreyC, div_lt_one (by positivity)]
  linarith

private theorem one_sub_gevreyC {s₀ : ℝ} (hs : 1 < s₀) :
    1 - gevreyC s₀ = gevreyP s₀ / (gevreyP s₀ + Real.log (3 / 2)) := by
  have hp := gevreyP_pos hs
  have hL := log_three_halves_pos
  rw [gevreyC]
  field_simp
  ring

private theorem gevreyP_mul_gevreyC_div {s₀ : ℝ} (hs : 1 < s₀) :
    gevreyP s₀ * (gevreyC s₀ / (1 - gevreyC s₀)) = Real.log (3 / 2) := by
  have hp := gevreyP_pos hs
  have hL := log_three_halves_pos
  rw [one_sub_gevreyC hs, gevreyC]
  field_simp

private theorem differentiableOn_gevreyComplex (s₀ : ℝ) :
    DifferentiableOn ℂ (gevreyComplex s₀) {z : ℂ | 0 < z.re} := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hz' : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hz)
  exact (differentiableAt_id.cpow_const hz').neg.cexp

private theorem isOpen_halfPlane : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem differentiableOn_iteratedDeriv_gevreyComplex (s₀ : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n (gevreyComplex s₀)) {z : ℂ | 0 < z.re} := by
  induction n with
  | zero => simpa using differentiableOn_gevreyComplex s₀
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv isOpen_halfPlane

private theorem gevreyComplex_ofReal (s₀ : ℝ) {x : ℝ} (hx : 0 < x) :
    gevreyComplex s₀ (x : ℂ) = ((gevreyBump s₀ x : ℝ) : ℂ) := by
  rw [gevreyBump_of_pos hx, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_cpow hx.le]
  unfold gevreyComplex gevreyP
  push_cast
  ring_nf

private theorem half_le_re_one_add_cpow_neg {s₀ : ℝ} (hs : 1 < s₀) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ gevreyC s₀) :
    (1 : ℝ) / 2 ≤ ((1 + ζ) ^ (-((gevreyP s₀ : ℝ) : ℂ))).re := by
  have hp := gevreyP_pos hs
  have hc0 := gevreyC_pos hs
  have hc1 := gevreyC_lt_one hs
  have hζ1 : ‖ζ‖ < 1 := hζ.trans_lt hc1
  have hlog : ‖Complex.log (1 + ζ)‖ ≤ gevreyC s₀ / (1 - gevreyC s₀) := by
    refine (Complex.norm_log_one_add_le_div hζ1).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hζ, norm_nonneg ζ, hc0.le]
  have hu : ‖-((gevreyP s₀ : ℂ) * Complex.log (1 + ζ))‖ ≤ Real.log (3 / 2) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, ← gevreyP_mul_gevreyC_div hs]
    exact mul_le_mul_of_nonneg_left hlog hp.le
  have hne : (1 : ℂ) + ζ ≠ 0 := by
    intro h
    have : ζ = -1 := by linear_combination h
    rw [this] at hζ1
    simp at hζ1
  have hw : (1 + ζ) ^ (-((gevreyP s₀ : ℝ) : ℂ))
      = Complex.exp (-((gevreyP s₀ : ℂ) * Complex.log (1 + ζ))) := by
    rw [Complex.cpow_def_of_ne_zero hne]
    congr 1
    ring
  have hexp : ‖Complex.exp (-((gevreyP s₀ : ℂ) * Complex.log (1 + ζ))) - 1‖
      ≤ 1 / 2 := by
    refine (Complex.norm_exp_sub_one_le_exp_norm_sub_one _).trans ?_
    have h1 : Real.exp ‖-((gevreyP s₀ : ℂ) * Complex.log (1 + ζ))‖
        ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.2 hu
    rw [Real.exp_log (by norm_num)] at h1
    linarith
  have hre : (-(1 / 2 : ℝ))
      ≤ (Complex.exp (-((gevreyP s₀ : ℂ) * Complex.log (1 + ζ))) - 1).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _ |>.trans hexp)
  rw [hw]
  have h2 : (Complex.exp (-((gevreyP s₀ : ℂ) * Complex.log (1 + ζ)))).re
      = 1 + (Complex.exp (-((gevreyP s₀ : ℂ) * Complex.log (1 + ζ))) - 1).re := by
    simp
  linarith

private theorem norm_gevreyComplex_le_of_mem_sphere {s₀ : ℝ} (hs : 1 < s₀)
    {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z ∈ Metric.sphere (x : ℂ) (gevreyC s₀ * x)) :
    ‖gevreyComplex s₀ z‖ ≤ Real.exp (-(x ^ (-gevreyP s₀) / 2)) := by
  have hzne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have hdist : ‖z - (x : ℂ)‖ = gevreyC s₀ * x := by
    rw [Metric.mem_sphere] at hz
    rwa [dist_eq_norm] at hz
  set w := z / (x : ℂ) with hw_def
  have hw1 : ‖w - 1‖ = gevreyC s₀ := by
    have h1 : w - 1 = (z - (x : ℂ)) / (x : ℂ) := by
      rw [hw_def, sub_div, div_self hzne]
    rw [h1, norm_div, hdist, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx, mul_div_cancel_right₀ _ hx.ne']
  have hzw : z = (x : ℂ) * w := by
    rw [hw_def, mul_comm, div_mul_cancel₀ _ hzne]
  have hcpow : z ^ (-((gevreyP s₀ : ℝ) : ℂ))
      = ((x ^ (-gevreyP s₀) : ℝ) : ℂ) * (w ^ (-((gevreyP s₀ : ℝ) : ℂ))) := by
    have harg : ((x : ℂ)).arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hx.le, zero_add]
      exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    rw [hzw, Complex.mul_cpow harg]
    congr 1
    rw [show (-((gevreyP s₀ : ℝ) : ℂ)) = ((-(gevreyP s₀) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cpow hx.le]
  have hrw : (1 : ℝ) / 2 ≤ (w ^ (-((gevreyP s₀ : ℝ) : ℂ))).re := by
    have h := half_le_re_one_add_cpow_neg hs (ζ := w - 1) hw1.le
    rwa [add_sub_cancel] at h
  have hxp : 0 < x ^ (-gevreyP s₀) := Real.rpow_pos_of_pos hx _
  have hre : x ^ (-gevreyP s₀) / 2 ≤ (z ^ (-((gevreyP s₀ : ℝ) : ℂ))).re := by
    have hre_eq : (((x ^ (-gevreyP s₀) : ℝ) : ℂ)
        * (w ^ (-((gevreyP s₀ : ℝ) : ℂ)))).re
        = x ^ (-gevreyP s₀) * (w ^ (-((gevreyP s₀ : ℝ) : ℂ))).re := by
      rw [Complex.mul_re]; simp
    calc x ^ (-gevreyP s₀) / 2 = x ^ (-gevreyP s₀) * (1 / 2) := by ring
      _ ≤ x ^ (-gevreyP s₀) * (w ^ (-((gevreyP s₀ : ℝ) : ℂ))).re :=
        mul_le_mul_of_nonneg_left hrw hxp.le
      _ = (z ^ (-((gevreyP s₀ : ℝ) : ℂ))).re := by rw [hcpow, hre_eq]
  unfold gevreyComplex
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_le_exp.2 (neg_le_neg hre)

private theorem norm_iteratedDeriv_gevreyComplex_le {s₀ : ℝ} (hs : 1 < s₀)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖iteratedDeriv n (gevreyComplex s₀) (x : ℂ)‖
      ≤ (n.factorial / gevreyC s₀ ^ n) * x ^ (-(n : ℝ))
        * Real.exp (-(x ^ (-gevreyP s₀) / 2)) := by
  have hc0 := gevreyC_pos hs
  have hc1 := gevreyC_lt_one hs
  have hcne : gevreyC s₀ ≠ 0 := hc0.ne'
  have hxne : x ≠ 0 := hx.ne'
  have hR : 0 < gevreyC s₀ * x := mul_pos hc0 hx
  have hclosed : closure (Metric.ball (x : ℂ) (gevreyC s₀ * x))
      ⊆ {z : ℂ | 0 < z.re} := by
    refine Metric.closure_ball_subset_closedBall.trans fun z hz => ?_
    rw [Metric.mem_closedBall] at hz
    have h1 : x - z.re ≤ gevreyC s₀ * x := by
      calc x - z.re = ((x : ℂ) - z).re := by simp
        _ ≤ ‖(x : ℂ) - z‖ := Complex.re_le_norm _
        _ = dist z (x : ℂ) := by rw [dist_eq_norm, norm_sub_rev]
        _ ≤ gevreyC s₀ * x := hz
    have h2 : (1 - gevreyC s₀) * x ≤ z.re := by
      have e : (1 - gevreyC s₀) * x = x - gevreyC s₀ * x := by ring
      linarith
    exact (mul_pos (sub_pos.2 hc1) hx).trans_le h2
  have hdiff : DiffContOnCl ℂ (gevreyComplex s₀)
      (Metric.ball (x : ℂ) (gevreyC s₀ * x)) :=
    ((differentiableOn_gevreyComplex s₀).mono hclosed).diffContOnCl
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    hdiff (fun z hz => norm_gevreyComplex_le_of_mem_sphere hs hx hz)
  refine h.trans_eq ?_
  have hxn : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
    rw [Real.rpow_neg hx.le, Real.rpow_natCast]
  rw [hxn, mul_pow]
  field_simp

private theorem gevreyG_of_pos (s₀ : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    gevreyG s₀ n x = (iteratedDeriv n (gevreyComplex s₀) (x : ℂ)).re := by
  simp [gevreyG, hx]

private theorem gevreyG_of_nonpos (s₀ : ℝ) (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    gevreyG s₀ n x = 0 := by
  simp [gevreyG, not_lt.2 hx]

private theorem abs_gevreyG_le {s₀ : ℝ} (hs : 1 < s₀) (n : ℕ) {x : ℝ}
    (hx : 0 < x) :
    |gevreyG s₀ n x| ≤ (n.factorial / gevreyC s₀ ^ n) * x ^ (-(n : ℝ))
      * Real.exp (-(x ^ (-gevreyP s₀) / 2)) := by
  rw [gevreyG_of_pos s₀ n hx]
  exact (Complex.abs_re_le_norm _).trans
    (norm_iteratedDeriv_gevreyComplex_le hs n hx)

private theorem tendsto_rpow_mul_exp_neg {s₀ : ℝ} (hs : 1 < s₀) (k : ℝ) :
    Tendsto (fun x : ℝ => x ^ (-k) * Real.exp (-(x ^ (-gevreyP s₀) / 2)))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hp := gevreyP_pos hs
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / gevreyP s₀)
    (1 / 2) (by norm_num)).comp
    (tendsto_rpow_neg_nhdsGT_zero (show -gevreyP s₀ < 0 by linarith))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hx0.le]
  have e1 : -gevreyP s₀ * (k / gevreyP s₀) = -k := by
    field_simp
  rw [e1]
  congr 2
  ring

private theorem hasDerivAt_gevreyG {s₀ : ℝ} (hs : 1 < s₀) (n : ℕ) (x : ℝ) :
    HasDerivAt (gevreyG s₀ n) (gevreyG s₀ (n + 1) x) x := by
  have hc := (gevreyC_pos hs).le
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hev : gevreyG s₀ n =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hx)
        fun t ht => gevreyG_of_nonpos s₀ n ht.le
    rw [gevreyG_of_nonpos s₀ (n + 1) hx.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · subst hx
    rw [gevreyG_of_nonpos s₀ (n + 1) le_rfl, hasDerivAt_iff_tendsto_slope]
    have htend : Tendsto
        (fun t : ℝ => (n.factorial / gevreyC s₀ ^ n)
          * (|t| ^ (-((n : ℝ) + 1)) * Real.exp (-(|t| ^ (-gevreyP s₀) / 2))))
        (𝓝[≠] 0) (𝓝 0) := by
      have habs : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝[Set.Ioi 0] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact abs_pos.2 ht
      have hψ : Tendsto
          (fun x : ℝ => (n.factorial / gevreyC s₀ ^ n)
            * (x ^ (-((n : ℝ) + 1)) * Real.exp (-(x ^ (-gevreyP s₀) / 2))))
          (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_rpow_mul_exp_neg hs ((n : ℝ) + 1))
      simpa [Function.comp_def] using hψ.comp habs
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have hg0 : gevreyG s₀ n 0 = 0 := gevreyG_of_nonpos s₀ n le_rfl
    by_cases htp : 0 < t
    · have hbound := abs_gevreyG_le hs n htp
      have hnorm : ‖slope (gevreyG s₀ n) 0 t‖ = |gevreyG s₀ n t| / t := by
        rw [slope, hg0]
        simp only [vsub_eq_sub, sub_zero, smul_eq_mul]
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos htp]
        ring
      have hexp : t ^ (-(n : ℝ)) / t = t ^ (-((n : ℝ) + 1)) := by
        rw [show (-((n : ℝ) + 1)) = -(n : ℝ) + (-1) by ring, Real.rpow_add htp,
          Real.rpow_neg_one, div_eq_mul_inv]
      have step1 : |gevreyG s₀ n t| / t
          ≤ ((n.factorial / gevreyC s₀ ^ n) * t ^ (-(n : ℝ))
            * Real.exp (-(t ^ (-gevreyP s₀) / 2))) / t := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hbound (by positivity)
      have step2 : ((n.factorial / gevreyC s₀ ^ n) * t ^ (-(n : ℝ))
            * Real.exp (-(t ^ (-gevreyP s₀) / 2))) / t
          = (n.factorial / gevreyC s₀ ^ n)
            * (t ^ (-((n : ℝ) + 1)) * Real.exp (-(t ^ (-gevreyP s₀) / 2))) := by
        rw [← hexp]; ring
      rw [hnorm, abs_of_pos htp]
      exact step1.trans_eq step2
    · have htn : t < 0 := lt_of_le_of_ne (le_of_not_gt htp) ht0
      have hslope : slope (gevreyG s₀ n) 0 t = 0 := by
        rw [slope, hg0, gevreyG_of_nonpos s₀ n htn.le]; simp
      rw [hslope, norm_zero]
      positivity
  · have hdiff : DifferentiableAt ℂ (iteratedDeriv n (gevreyComplex s₀)) (x : ℂ) :=
      (differentiableOn_iteratedDeriv_gevreyComplex s₀ n).differentiableAt
        (isOpen_halfPlane.mem_nhds (by simpa using hx))
    have hder : HasDerivAt (iteratedDeriv n (gevreyComplex s₀))
        (iteratedDeriv (n + 1) (gevreyComplex s₀) (x : ℂ)) (x : ℂ) := by
      simpa [iteratedDeriv_succ] using hdiff.hasDerivAt
    have hev : gevreyG s₀ n =ᶠ[𝓝 x]
        (fun t : ℝ => (iteratedDeriv n (gevreyComplex s₀) (t : ℂ)).re) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx)
        fun t ht => gevreyG_of_pos s₀ n ht
    rw [gevreyG_of_pos s₀ (n + 1) hx]
    exact hder.real_of_complex.congr_of_eventuallyEq hev

private theorem iteratedDeriv_gevreyBump_eq {s₀ : ℝ} (hs : 1 < s₀) (n : ℕ) :
    iteratedDeriv n (gevreyBump s₀) = gevreyG s₀ n := by
  induction n with
  | zero =>
    ext x
    by_cases hx : 0 < x
    · rw [iteratedDeriv_zero, gevreyG_of_pos s₀ 0 hx, iteratedDeriv_zero,
        gevreyComplex_ofReal s₀ hx]
      simp
    · rw [iteratedDeriv_zero, gevreyBump_of_nonpos (le_of_not_gt hx),
        gevreyG_of_nonpos s₀ 0 (le_of_not_gt hx)]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    exact (hasDerivAt_gevreyG hs n x).deriv

/-- The Gevrey bump is smooth.
`module: gevrey-bump-bound.smooth` -/
theorem contDiff_gevreyBump (s₀ : ℝ) (hs : 1 < s₀) :
    ContDiff ℝ ∞ (gevreyBump s₀) := by
  refine contDiff_of_differentiable_iteratedDeriv (n := ⊤) fun m _ => ?_
  rw [iteratedDeriv_gevreyBump_eq hs m]
  exact fun x => (hasDerivAt_gevreyG hs m x).differentiableAt

/-- The Gevrey bound for the derivatives of the Gevrey bump, with the
explicit constant `(2 * (s₀ - 1)) ^ (s₀ - 1) / c`, where
`c = log (3 / 2) / (1 / (s₀ - 1) + log (3 / 2))`. -/
theorem abs_iteratedDeriv_gevreyBump_le (s₀ : ℝ) (hs : 1 < s₀) (n : ℕ)
    (x : ℝ) :
    |iteratedDeriv n (gevreyBump s₀) x|
      ≤ ((2 * (s₀ - 1)) ^ (s₀ - 1)
        / (Real.log (3 / 2) / (1 / (s₀ - 1) + Real.log (3 / 2)))) ^ n
        * (n.factorial : ℝ) ^ s₀ := by
  rw [iteratedDeriv_gevreyBump_eq hs n]
  have hp : gevreyP s₀ * (s₀ - 1) = 1 := by
    rw [gevreyP]
    exact one_div_mul_cancel (sub_ne_zero.2 hs.ne')
  exact abs_le_pow_mul_rpow_factorial_of_exp_neg_rpow_le (by linarith) hp
    (gevreyC_pos hs) (fun n x hx => abs_gevreyG_le hs n hx)
    (fun n x hx => gevreyG_of_nonpos s₀ n hx) n x

/-- There is `C₀ > 0` such that the derivatives of the Gevrey bump satisfy
`|ρ⁽ⁿ⁾(x)| ≤ C₀ ^ n * (n !) ^ s₀` for all `n` and `x`. The witness is the
explicit constant of `CftAnyons.abs_iteratedDeriv_gevreyBump_le`.
`module: gevrey-bump-bound.deriv` -/
theorem norm_iteratedDeriv_gevreyBump_le (s₀ : ℝ) (hs : 1 < s₀) :
    ∃ C₀ > 0, ∀ (n : ℕ) (x : ℝ),
      |iteratedDeriv n (gevreyBump s₀) x| ≤ C₀ ^ n * (n.factorial : ℝ) ^ s₀ := by
  have hc : 0 < Real.log (3 / 2) / (1 / (s₀ - 1) + Real.log (3 / 2)) :=
    gevreyC_pos hs
  exact ⟨(2 * (s₀ - 1)) ^ (s₀ - 1)
      / (Real.log (3 / 2) / (1 / (s₀ - 1) + Real.log (3 / 2))),
    div_pos (Real.rpow_pos_of_pos (by linarith) _) hc,
    fun n x => abs_iteratedDeriv_gevreyBump_le s₀ hs n x⟩

end CftAnyons
