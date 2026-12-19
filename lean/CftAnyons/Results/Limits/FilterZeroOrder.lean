/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.LaurentPolynomialEval
public import CftAnyons.Results.Limits.FilterFolding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The order of the filter zero at minus one -/

@[expose] public section

open scoped InnerProductSpace LaurentPolynomial Topology
open Filter LaurentPolynomial

namespace CftAnyons.FineChain

local notation "ev" => LaurentPolynomial.eval₂ (algebraMap ℝ ℂ)
local notation "evR" => LaurentPolynomial.eval₂ (RingHom.id ℝ)
local notation "κ(" n ")" => ((n : ℝ) / (2 * Real.pi))
local notation "t(" n "," k ")" =>
  (Circle.toUnits.compAddChar (ZMod.toCircle (N := 2 * (n : ℕ)))) (-(k : ZMod (2 * (n : ℕ))))
local notation "F(" c "," W "," n "," k ")" =>
  ⟪FineChain.Ω (c n), ⁅FineChain.filteredMode (c n) κ(n) W (-k),
    ⁅Complex.ofReal κ(n) • FineChain.G (c n), FineChain.filteredMode (c n) κ(n) W k⁆⁆
      (FineChain.Ω (c n))⟫_ℂ
local notation "τ(" c "," a "," W "," N "," k ")" =>
  (a ^ 2 * κ(N) ^ 3 * (2 * (N : ℝ)) / 4 * ‖ev (-t(N,k)) W‖ ^ 2 *
    FineChain.moment (c N) 1 ((k : ZMod (2 * (N : ℕ))) + (N : ℕ)))
local notation "Cₐ(" a ")" => (a ^ 2 / (16 * Real.pi ^ 3))

private noncomputable def angle (N : ℕ+) (k : ℤ) : ℝ := Real.pi * k / (2 * (N : ℝ))
private noncomputable def v (N : ℕ+) (k : ℤ) : ℝ := Real.sin (angle N k) ^ 2
private noncomputable def x (N : ℕ+) (k : ℤ) : ℝ := (N : ℝ) ^ 2 * v N k

private theorem toReal_pos (N : ℕ+) : (0 : ℝ) < N := by exact_mod_cast N.pos

private theorem tendsto_size : Tendsto (fun N : ℕ+ ↦ (N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

private theorem tendsto_angle (k : ℤ) : Tendsto (fun N ↦ angle N k) atTop (𝓝 0) := by
  simpa only [angle, div_mul_eq_div_div] using
    (tendsto_size.const_div_atTop (Real.pi * k / 2))

private theorem tendsto_v (k : ℤ) : Tendsto (fun N ↦ v N k) atTop (𝓝 0) := by
  simpa [v] using ((Real.continuous_sin.tendsto 0).comp (tendsto_angle k)).pow 2

private theorem tendsto_x (k : ℤ) :
    Tendsto (fun N ↦ x N k) atTop (𝓝 ((Real.pi * k / 2) ^ 2)) := by
  by_cases hk : k = 0
  · subst k
    simp [x, v, angle]
  have hn (N : ℕ+) : angle N k ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hk))
      (mul_ne_zero (by norm_num) (toReal_pos N).ne')
  have hp : Tendsto (fun N ↦ angle N k) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_angle k, Eventually.of_forall hn⟩
  have ht := ((Real.tendsto_sin_div_nhdsNE_zero.comp hp).const_mul (Real.pi * k / 2)).pow 2
  refine (by simpa only [mul_one] using ht :
    Tendsto _ _ (𝓝 ((Real.pi * k / 2) ^ 2))).congr (fun N ↦ ?_)
  dsimp [x, v] at *
  have he : Real.pi * (k : ℝ) / 2 = (N : ℝ) * angle N k := by
    unfold angle
    field_simp [(toReal_pos N).ne']
  rw [he, mul_assoc, mul_div_cancel₀ _ (hn N), mul_pow]

private theorem coe_t_eq_exp (N : ℕ+) (k : ℤ) :
    (t(N,k) : ℂ) = Complex.exp (Complex.ofReal (-2 * angle N k) * Complex.I) := by
  change ZMod.stdAddChar (N := 2 * (N : ℕ)) (-(k : ZMod (2 * (N : ℕ)))) = _
  rw [← Int.cast_neg, ZMod.stdAddChar_coe]
  congr 1
  unfold angle
  push_cast
  ring

private theorem tendsto_coe_t (k : ℤ) : Tendsto (fun N : ℕ+ ↦ (t(N,k) : ℂ)) atTop (𝓝 1) := by
  simp_rw [coe_t_eq_exp]
  have ha : Tendsto (fun N ↦ -2 * angle N k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_angle k).const_mul (-2)
  have h := (Complex.continuous_ofReal.tendsto 0).comp ha
  simp only [Complex.ofReal_zero] at h
  have hi : Tendsto (fun N ↦ Complex.ofReal (-2 * angle N k) * Complex.I) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using h.mul_const Complex.I
  simpa only [Complex.exp_zero, Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp hi

private theorem tendsto_eval_t (W : ℝ[T;T⁻¹]) (k : ℤ) :
    Tendsto (fun N : ℕ+ ↦ ev (t(N,k)) W) atTop (𝓝 (ev 1 W)) :=
  tendsto_eval₂_of_coe _ (tendsto_coe_t k) W

private theorem tendsto_eval_neg_t (W : ℝ[T;T⁻¹]) (k : ℤ) :
    Tendsto (fun N : ℕ+ ↦ ev (-t(N,k)) W) atTop (𝓝 (ev (-1) W)) :=
  tendsto_eval₂_of_coe _ (tendsto_coe_t k).neg W

private theorem re_char_int (N : ℕ+) (k : ℤ) :
    (ZMod.stdAddChar (N := 2 * (N : ℕ)) (k : ZMod (2 * (N : ℕ)))).re =
      Real.cos (2 * angle N k) := by
  have h := congrArg Complex.re (coe_t_eq_exp N k)
  change (ZMod.stdAddChar (-(k : ZMod (2 * (N : ℕ))))).re = _ at h
  rw [← ZMod.star_stdAddChar, Complex.star_def, Complex.conj_re,
    Complex.exp_ofReal_mul_I_re] at h
  simpa using h

private theorem v_eq_half_one_sub_re (N : ℕ+) (k : ℤ) :
    v N k = (1 - (ZMod.stdAddChar (N := 2 * (N : ℕ))
      (k : ZMod (2 * (N : ℕ)))).re) / 2 := by
  rw [v, re_char_int, Real.cos_two_mul_eq_one_sub]
  ring

private theorem v_at_val (N : ℕ+) (k : ℤ) :
    v N ((k : ZMod (2 * (N : ℕ))).val : ℤ) = v N k := by
  let q : ZMod (2 * (N : ℕ)) := k
  change v N (q.val : ℤ) = _
  rw [v_eq_half_one_sub_re, v_eq_half_one_sub_re, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem v_add_size (N : ℕ+) (k : ℤ) : v N (k + (N : ℕ)) = 1 - v N k := by
  rw [v_eq_half_one_sub_re, v_eq_half_one_sub_re, Int.cast_add, Int.cast_natCast,
    AddChar.map_add_eq_mul, ZMod.stdAddChar_half, mul_neg_one, Complex.neg_re]
  ring

private theorem norm_one_sub_t_sq (N : ℕ+) (k : ℤ) :
    ‖1 - (t(N,k) : ℂ)‖ ^ 2 = 4 * v N k := by
  have hnorm : ‖(t(N,k) : ℂ)‖ = 1 := ZMod.norm_stdAddChar _
  have hre : (t(N,k) : ℂ).re = (ZMod.stdAddChar (k : ZMod (2 * (N : ℕ)))).re := by
    change (ZMod.stdAddChar (-(k : ZMod (2 * (N : ℕ))))).re = _
    rw [← ZMod.star_stdAddChar, Complex.star_def, Complex.conj_re]
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
    hnorm, one_mul, starRingEnd_apply, Complex.star_def, Complex.conj_re,
    v_eq_half_one_sub_re, hre]
  ring

private theorem norm_eval_factor (V : ℝ[T;T⁻¹]) (m : ℕ) (N : ℕ+) (k : ℤ) :
    ‖ev (-t(N,k)) ((1 + T 1) ^ m * V)‖ ^ 2 =
      (4 * v N k) ^ m * ‖ev (-t(N,k)) V‖ ^ 2 := by
  simp only [map_mul, map_pow, map_add, map_one, eval₂_T, zpow_one, Units.val_neg,
    ← sub_eq_add_neg, norm_mul, norm_pow, mul_pow]
  rw [← pow_mul, mul_comm m 2, pow_mul, norm_one_sub_t_sq, mul_pow]

private theorem scaled_v_pow (m : ℕ) (N : ℕ+) (k : ℤ) :
    (N : ℝ) ^ 4 * (4 * v N k) ^ m =
      (N : ℝ) ^ (4 - 2 * (m : ℤ)) * (4 ^ m * x N k ^ m) := by
  rw [zpow_sub₀ (toReal_pos N).ne', show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast,
    show (2 : ℤ) = (2 : ℕ) by rfl, ← Int.natCast_mul, zpow_natCast, x, mul_pow, mul_pow,
    ← pow_mul]
  field_simp [(toReal_pos N).ne']

private theorem pow_scale (a : ℝ) (N : ℕ+) :
    a ^ 2 * κ(N) ^ 3 * (2 * (N : ℝ)) / 4 = Cₐ(a) * (N : ℝ) ^ 4 := by
  field_simp [Real.pi_ne_zero]
  ring

variable {H : ℕ+ → Type*} [∀ N, NormedAddCommGroup (H N)]
  [∀ N, InnerProductSpace ℂ (H N)] [∀ N, CompleteSpace (H N)]
  (c : ∀ N : ℕ+, FineChain N (H N))

private theorem eventually_quadratic (a u : ℝ)
    (hca : ∀ᶠ N in atTop, (c N).a = a) (hu : ∀ᶠ N in atTop, ∀ r, ‖(c N).U r‖ ≤ u)
    (hT : ∀ᶠ N in atTop, WordInvariant (c N).U (c N).Ω 3) :
    ∃ A B : ℕ+ → ℝ, ∀ᶠ N in atTop,
      |A N| ≤ 400 * |a| * u ^ 3 ∧ |B N| ≤ 400 * |a| * u ^ 3 ∧
        ∀ k : ℤ,
          (c N).moment 1 k = v N k * (A N + B N * v N k) ∧
          (c N).moment 1 ((k : ZMod (2 * (N : ℕ))) + (N : ℕ)) =
            (1 - v N k) * (A N + B N * (1 - v N k)) := by
  have hN : ∀ᶠ N : ℕ+ in atTop, 3 ≤ (N : ℕ) :=
    tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop 3)
  have h (N : ℕ+) : ∃ A B : ℝ, ((c N).a = a ∧ (∀ r, ‖(c N).U r‖ ≤ u) ∧
      WordInvariant (c N).U (c N).Ω 3 ∧ 3 ≤ (N : ℕ)) →
      |A| ≤ 400 * |a| * u ^ 3 ∧ |B| ≤ 400 * |a| * u ^ 3 ∧
        ∀ q : ZMod (2 * (N : ℕ)), (c N).moment 1 q = v N (q.val : ℤ) *
          (A + B * v N (q.val : ℤ)) := by
    by_cases hc : (c N).a = a ∧ (∀ r, ‖(c N).U r‖ ≤ u) ∧
        WordInvariant (c N).U (c N).Ω 3 ∧ 3 ≤ (N : ℕ)
    · obtain ⟨A, B, hA, hB, hq⟩ := (c N).moment_one_eq_quadratic hc.2.2.2 hc.2.2.1 u hc.2.1
      refine ⟨A, B, fun _ ↦ ⟨hc.1 ▸ hA, hc.1 ▸ hB, fun q ↦ ?_⟩⟩
      simpa only [v, angle, Int.cast_natCast] using hq q
    · exact ⟨0, 0, fun h ↦ (hc h).elim⟩
  choose A B hAB using h
  refine ⟨A, B, ?_⟩
  filter_upwards [hca, hu, hT, hN] with N hca hu hT hN
  obtain ⟨hA, hB, hq⟩ := hAB N ⟨hca, hu, hT, hN⟩
  refine ⟨hA, hB, fun k ↦ ⟨?_, ?_⟩⟩
  · simpa only [v_at_val] using hq k
  · have hh := hq ((k : ZMod (2 * (N : ℕ))) + (N : ℕ))
    rw [← Int.cast_natCast, ← Int.cast_add] at hh
    rw [v_at_val, v_add_size] at hh
    simpa only [Int.cast_add, Int.cast_natCast] using hh

private noncomputable def smoothFactor (a : ℝ) (W : ℝ[T;T⁻¹]) (N : ℕ+) (k : ℤ) : ℝ :=
  Cₐ(a) * ‖ev (t(N,k)) W‖ ^ 2 * x N k

private noncomputable def staggeredFactor (a : ℝ) (V : ℝ[T;T⁻¹]) (m : ℕ) (N : ℕ+) (k : ℤ) : ℝ :=
  Cₐ(a) * (4 ^ m * x N k ^ m) * ‖ev (-t(N,k)) V‖ ^ 2 * (1 - v N k)

private theorem tendsto_smoothFactor (a : ℝ) (W : ℝ[T;T⁻¹]) (k : ℤ) :
    Tendsto (fun N ↦ smoothFactor a W N k) atTop
      (𝓝 (Cₐ(a) * ‖ev 1 W‖ ^ 2 * (Real.pi * k / 2) ^ 2)) :=
  ((tendsto_eval_t W k).norm.pow 2 |>.const_mul Cₐ(a)).mul (tendsto_x k)

private theorem tendsto_staggeredFactor (a : ℝ) (V : ℝ[T;T⁻¹]) (m : ℕ) (k : ℤ) :
    Tendsto (fun N ↦ staggeredFactor a V m N k) atTop
      (𝓝 (Cₐ(a) * (4 ^ m * ((Real.pi * k / 2) ^ 2) ^ m) * ‖ev (-1) V‖ ^ 2)) := by
  have h := (((tendsto_x k).pow m).const_mul (4 ^ m)).const_mul Cₐ(a) |>.mul
    ((tendsto_eval_neg_t V k).norm.pow 2)
  simpa only [staggeredFactor, sub_zero, mul_one] using h.mul ((tendsto_v k).const_sub 1)

private theorem staggered_eq (a : ℝ) (V : ℝ[T;T⁻¹]) (m : ℕ) (N : ℕ+) (k : ℤ) (A B : ℝ)
    (h : (c N).moment 1 ((k : ZMod (2 * (N : ℕ))) + (N : ℕ)) =
      (1 - v N k) * (A + B * (1 - v N k))) :
    τ(c,a,(1 + T 1) ^ m * V,N,k) =
      staggeredFactor a V m N k * ((N : ℝ) ^ (4 - 2 * (m : ℤ)) * (A + B * (1 - v N k))) := by
  rw [pow_scale, norm_eval_factor, h]
  calc
    _ = Cₐ(a) * ((N : ℝ) ^ 4 * (4 * v N k) ^ m) * ‖ev (-t(N,k)) V‖ ^ 2 *
        ((1 - v N k) * (A + B * (1 - v N k))) := by ring
    _ = _ := by rw [scaled_v_pow]; unfold staggeredFactor; ring

/-- A filter with a zero of order at least `m` has a nonnegative staggered contribution
bounded by a constant times `N ^ (4 - 2 * m)`, which vanishes when `3 ≤ m`.
`module: filter-zero-order.staggered` -/
theorem staggered_summand_le (W : ℝ[T;T⁻¹]) (a u : ℝ) (_ha : a ≠ 0)
    (hca : ∀ᶠ N in atTop, (c N).a = a) (hu : ∀ᶠ N in atTop, ∀ r, ‖(c N).U r‖ ≤ u)
    (hT : ∀ᶠ N in atTop, WordInvariant (c N).U (c N).Ω 3)
    (m : ℕ) (hm : (1 + T 1) ^ m ∣ W) (k : ℤ) :
    let τ (N : ℕ+) : ℝ := τ(c,a,W,N,k)
    (∃ K : ℝ, ∀ᶠ N in atTop, 0 ≤ τ N ∧ τ N ≤ K * (N : ℝ) ^ (4 - 2 * (m : ℤ))) ∧
      (3 ≤ m → Tendsto τ atTop (𝓝 0)) := by
  obtain ⟨V, rfl⟩ := hm
  obtain ⟨A, B, hquad⟩ := eventually_quadratic c a u hca hu hT
  let L := Cₐ(a) * (4 ^ m * ((Real.pi * k / 2) ^ 2) ^ m) * ‖ev (-1) V‖ ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hb : ∀ᶠ N : ℕ+ in atTop, 0 ≤ τ(c,a,(1 + T 1) ^ m * V,N,k) ∧
      τ(c,a,(1 + T 1) ^ m * V,N,k) ≤
        ((L + 1) * (800 * |a| * u ^ 3)) * (N : ℝ) ^ (4 - 2 * (m : ℤ)) := by
    have hg := (tendsto_staggeredFactor a V m k).eventually (gt_mem_nhds (lt_add_one L))
    filter_upwards [hquad, hg] with N hq hg
    have hpos : 0 ≤ τ(c,a,(1 + T 1) ^ m * V,N,k) :=
      by positivity [(c N).moment_nonneg 1 ((k : ZMod (2 * (N : ℕ))) + (N : ℕ))]
    have hv0 : 0 ≤ v N k := sq_nonneg _
    have hv1 : v N k ≤ 1 := Real.sin_sq_le_one _
    have hC : 0 ≤ 400 * |a| * u ^ 3 := (abs_nonneg _).trans hq.1
    have hM : A N + B N * (1 - v N k) ≤ 800 * |a| * u ^ 3 := by
      calc
        _ ≤ |A N| + |B N| * (1 - v N k) := by
          gcongr <;> apply le_abs_self
        _ ≤ 400 * |a| * u ^ 3 + (400 * |a| * u ^ 3) * 1 := by
          gcongr
          · exact hq.1
          · exact hq.2.1
          · linarith
        _ = _ := by ring
    have hG : 0 ≤ staggeredFactor a V m N k := by
      unfold staggeredFactor
      positivity [sub_nonneg.mpr hv1, show 0 ≤ x N k by unfold x; positivity]
    refine ⟨hpos, ?_⟩
    rw [staggered_eq c a V m N k _ _ (hq.2.2 k).2]
    calc
      _ = staggeredFactor a V m N k * (A N + B N * (1 - v N k)) *
          (N : ℝ) ^ (4 - 2 * (m : ℤ)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (toReal_pos N).le _)
        have hC' : 0 ≤ 800 * |a| * u ^ 3 := by linarith only [hC]
        exact (mul_le_mul_of_nonneg_left hM hG).trans
          (mul_le_mul_of_nonneg_right hg.le hC')
  refine ⟨⟨_, hb⟩, fun h ↦ ?_⟩
  refine tendsto_const_nhds.squeeze' ?_ (hb.mono fun _ h ↦ h.1) (hb.mono fun _ h ↦ h.2)
  simpa only [mul_zero, Function.comp_def] using
    ((tendsto_zpow_atTop_zero (show (4 - 2 * (m : ℤ)) < 0 by omega)).comp tendsto_size).const_mul
      ((L + 1) * (800 * |a| * u ^ 3))

private theorem exists_factor_order_one_or_two (W : ℝ[T;T⁻¹]) (hW0 : evR (-1) W = 0)
    (hW : ¬ (1 + T 1) ^ 3 ∣ W) :
    ∃ (m : ℕ) (V : ℝ[T;T⁻¹]), (m = 1 ∨ m = 2) ∧ W = (1 + T 1) ^ m * V ∧
      evR (-1) V ≠ 0 := by
  have hroot (P : ℝ[T;T⁻¹]) (hp : evR (-1) P = 0) : 1 + T 1 ∣ P := by
    simpa [sub_eq_add_neg, add_comm] using T_sub_C_dvd_of_eval₂_eq_zero P (-1) hp
  obtain ⟨V, hV⟩ := hroot W hW0
  by_cases hv : evR (-1) V = 0
  · obtain ⟨U, hU⟩ := hroot V hv
    refine ⟨2, U, Or.inr rfl, by rw [hV, hU, pow_two, mul_assoc], fun hu ↦ ?_⟩
    obtain ⟨P, hP⟩ := hroot U hu
    exact hW ⟨P, by rw [hV, hU, hP]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]⟩
  · exact ⟨1, V, Or.inl rfl, by simpa using hV, hv⟩

private theorem eval_at_one (W : ℝ[T;T⁻¹]) : ev 1 W = (evR 1 W : ℂ) := by
  simpa using (map_eval₂ (RingHom.id ℝ) (algebraMap ℝ ℂ) 1 W).symm

private theorem eval_at_neg_one (W : ℝ[T;T⁻¹]) : ev (-1) W = (evR (-1) W : ℂ) := by
  have h : Units.map (algebraMap ℝ ℂ).toMonoidHom (-1 : ℝˣ) = (-1 : ℂˣ) := by
    ext
    simp
  change ev (-1) W = algebraMap ℝ ℂ (evR (-1) W)
  simpa only [h, RingHom.comp_id] using
    (map_eval₂ (RingHom.id ℝ) (algebraMap ℝ ℂ) (-1) W).symm

private theorem tendsto_zpow_of_nonpos (j : ℤ) (hj : j ≤ 0) :
    ∃ P : ℝ, Tendsto (fun N : ℕ+ ↦ (N : ℝ) ^ j) atTop (𝓝 P) := by
  rcases hj.eq_or_lt with rfl | hj
  · exact ⟨1, by simp⟩
  · exact ⟨0, (tendsto_zpow_atTop_zero hj).comp tendsto_size⟩

/-- If the first vacuum target vanishes and the second does not, the filter is divisible by
`(1 + T 1) ^ 3`. `module: filter-zero-order.necessary` -/
theorem one_add_T_pow_three_dvd (W : ℝ[T;T⁻¹]) (hW1 : evR 1 W = 2) (hW0 : evR (-1) W = 0)
    (a u : ℝ) (ha : a ≠ 0)
    (hca : ∀ᶠ N in atTop, (c N).a = a) (hu : ∀ᶠ N in atTop, ∀ r, ‖(c N).U r‖ ≤ u)
    (hT : ∀ᶠ N in atTop, WordInvariant (c N).U (c N).Ω 3)
    (h1 : Tendsto (fun N : ℕ+ ↦ F(c,W,N,(1 : ℤ))) atTop (𝓝 0))
    (h2 : ¬ Tendsto (fun N : ℕ+ ↦ F(c,W,N,(2 : ℤ))) atTop (𝓝 0)) :
    (1 + T 1) ^ 3 ∣ W := by
  by_contra hW
  obtain ⟨m, V, hm, hWV, hV0⟩ := exists_factor_order_one_or_two W hW0 hW
  obtain ⟨A, B, hquad⟩ := eventually_quadratic c a u hca hu hT
  let e : ℤ := 4 - 2 * (m : ℤ)
  let L (N : ℕ+) (k : ℤ) := (N : ℝ) ^ 2 * (A N + B N * v N k)
  let R (N : ℕ+) (k : ℤ) := (N : ℝ) ^ e * (A N + B N * (1 - v N k))
  let σ (N : ℕ+) (k : ℤ) := smoothFactor a W N k * L N k
  let τ₀ (N : ℕ+) (k : ℤ) := staggeredFactor a V m N k * R N k
  have hfold : ∀ᶠ N in atTop, ∀ k : ℤ,
      F(c,W,N,k) = ((σ N k + τ₀ N k : ℝ) : ℂ) ∧ 0 ≤ σ N k ∧ 0 ≤ τ₀ N k := by
    filter_upwards [hca, hT, hquad] with N hca hT hq
    intro k
    let s := a ^ 2 * κ(N) ^ 3 * (2 * (N : ℝ)) / 4 * ‖ev (t(N,k)) W‖ ^ 2 *
      (c N).moment 1 k
    have hs : s = σ N k := by
      dsimp [s, σ, L, smoothFactor]
      rw [pow_scale, (hq.2.2 k).1]
      unfold x
      ring
    have ht : τ(c,a,W,N,k) = τ₀ N k := by
      rw [hWV, staggered_eq c a V m N k _ _ (hq.2.2 k).2]
    have hn (q : ZMod (2 * (N : ℕ))) := (c N).energy_filteredMode_eq.1 1 q
    refine ⟨?_, hs ▸ ?_, ht ▸ ?_⟩
    · rw [(c N).energy_filteredMode_eq.2 W κ(N) hT k, hca, ← hs, ← ht]
      dsimp only [s]
      congr 1
      ring
    · dsimp [s]
      positivity [hn k]
    · positivity [hn ((k : ZMod (2 * (N : ℕ))) + (N : ℕ))]
  have h1r : Tendsto (fun N ↦ σ N 1 + τ₀ N 1) atTop (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto 0).comp h1
    rw [Complex.zero_re] at h
    refine h.congr' ?_
    filter_upwards [hfold] with N h
    change (F(c,W,N,(1 : ℤ))).re = _
    rw [(h 1).1, Complex.ofReal_re]
  have hs₀ : Tendsto (fun N ↦ σ N 1) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' h1r (hfold.mono fun N h ↦ (h 1).2.1)
      (hfold.mono fun N h ↦ le_add_of_nonneg_right (h 1).2.2)
  have ht₀ : Tendsto (fun N ↦ τ₀ N 1) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' h1r (hfold.mono fun N h ↦ (h 1).2.2)
      (hfold.mono fun N h ↦ le_add_of_nonneg_left (h 1).2.1)
  have hw : ev 1 W = 2 := by rw [eval_at_one, hW1]; norm_num
  have hv : ev (-1) V ≠ 0 := by
    rw [eval_at_neg_one]
    exact Complex.ofReal_ne_zero.mpr hV0
  have hp := Real.pi_pos
  have hL : Tendsto (fun N ↦ L N 1) atTop (𝓝 0) := by
    have hf := tendsto_smoothFactor a W 1
    have hfpos : 0 < Cₐ(a) * ‖ev 1 W‖ ^ 2 * (Real.pi * (1 : ℤ) / 2) ^ 2 := by
      rw [hw, Int.cast_one, mul_one]
      have htwo : 0 < ‖(2 : ℂ)‖ := norm_pos_iff.mpr (by norm_num)
      exact mul_pos (mul_pos (div_pos (sq_pos_of_ne_zero ha) (by positivity)) (pow_pos htwo 2))
        (pow_pos (div_pos hp (by norm_num)) 2)
    have hh := hs₀.div hf hfpos.ne'
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [(tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hf hfpos] with N hN
    exact mul_div_cancel_left₀ (L N 1) hN.ne'
  have hR : Tendsto (fun N ↦ R N 1) atTop (𝓝 0) := by
    have hg := tendsto_staggeredFactor a V m 1
    have hgpos : 0 < Cₐ(a) * (4 ^ m * ((Real.pi * (1 : ℤ) / 2) ^ 2) ^ m) *
        ‖ev (-1) V‖ ^ 2 := by positivity
    have hh := ht₀.div hg hgpos.ne'
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [(tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hg hgpos] with N hN
    exact mul_div_cancel_left₀ (R N 1) hN.ne'
  have he : 0 ≤ e ∧ e ≤ 2 := by rcases hm with rfl | rfl <;> decide
  obtain ⟨P, hP⟩ := tendsto_zpow_of_nonpos (e - 2) (by linarith [he.2])
  obtain ⟨Q, hQ⟩ := tendsto_zpow_of_nonpos (-e) (by linarith [he.1])
  have hscale (N : ℕ+) (y : ℝ) :
      (N : ℝ) ^ (e - 2) * ((N : ℝ) ^ 2 * y) = (N : ℝ) ^ e * y := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (toReal_pos N).ne']
    congr 2
    omega
  have hsmall : Tendsto (fun N : ℕ+ ↦ (N : ℝ) ^ e * (A N + B N * v N 1)) atTop (𝓝 0) :=
    (by simpa only [mul_zero] using hP.mul hL : Tendsto _ _ (𝓝 (0 : ℝ))).congr
      (fun N ↦ hscale N _)
  have hvhalf : Tendsto (fun N ↦ 1 - 2 * v N 1) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using ((tendsto_v 1).const_mul 2).const_sub 1
  have hBs : Tendsto (fun N : ℕ+ ↦ (N : ℝ) ^ e * B N) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ+ ↦ (N : ℝ) ^ e * B N * (1 - 2 * v N 1)) atTop (𝓝 0) :=
      (by simpa only [sub_zero] using hR.sub hsmall : Tendsto _ _ (𝓝 (0 : ℝ))).congr
        (fun N ↦ by dsimp [R]; ring)
    refine (by simpa only [zero_div] using hsub.div hvhalf one_ne_zero :
      Tendsto _ _ (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [(tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hvhalf zero_lt_one] with N hN
    exact mul_div_cancel_right₀ _ hN.ne'
  have hB : Tendsto B atTop (𝓝 0) :=
    (by simpa only [mul_zero] using hQ.mul hBs : Tendsto _ _ (𝓝 (0 : ℝ))).congr (fun N ↦ by
      rw [← mul_assoc, ← zpow_add₀ (toReal_pos N).ne', neg_add_cancel, zpow_zero, one_mul])
  have hAs : Tendsto (fun N : ℕ+ ↦ (N : ℝ) ^ 2 * A N) atTop (𝓝 0) :=
    (by simpa only [zero_mul, sub_zero] using hL.sub (hB.mul (tendsto_x 1)) :
      Tendsto _ _ (𝓝 (0 : ℝ))).congr (fun N ↦ by dsimp [L, x]; ring)
  have hL₂ : Tendsto (fun N ↦ L N 2) atTop (𝓝 0) :=
    (by simpa only [zero_mul, add_zero] using hAs.add (hB.mul (tendsto_x 2)) :
      Tendsto _ _ (𝓝 (0 : ℝ))).congr (fun N ↦ by dsimp [L, x]; ring)
  have hR₂ : Tendsto (fun N ↦ R N 2) atTop (𝓝 0) :=
    (by simpa only [mul_zero, zero_mul, add_zero] using
        (hP.mul hAs).add (hBs.mul ((tendsto_v 2).const_sub 1)) :
      Tendsto _ _ (𝓝 (0 : ℝ))).congr (fun N ↦ by dsimp [R]; rw [hscale]; ring)
  have hσ : Tendsto (fun N ↦ σ N 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_smoothFactor a W 2).mul hL₂
  have hτ : Tendsto (fun N ↦ τ₀ N 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_staggeredFactor a V m 2).mul hR₂
  apply h2
  have hsum : Tendsto (fun N ↦ σ N 2 + τ₀ N 2) atTop (𝓝 0) := by
    simpa only [add_zero] using hσ.add hτ
  refine (by simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp hsum : Tendsto _ _ (𝓝 (0 : ℂ))).congr' ?_
  exact hfold.mono fun N h ↦ (h 2).1.symm

end CftAnyons.FineChain
