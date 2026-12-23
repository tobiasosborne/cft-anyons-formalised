/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcIsometryComp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Complex powers of the logit of a positive contraction

For `0 ≤ X ≤ 1` the operators `(X (1 - X))² (X / (1 - X)) ^ (i z)` are values of the continuous
functional calculus for `|Im z| < 2`. They depend holomorphically on `z` in the norm.

The function of `w` is `(w (1 - w))² exp (i z (log ‖w‖ - log ‖1 - w‖))`. As `Real.log 0 = 0`, it
vanishes at `0` and at `1`.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Topology

namespace Complex

/-- The function `(w (1 - w))² (w / (1 - w)) ^ (i z)` of `w`. -/
local notation "κ[" z "]" => fun w : ℂ ↦
  (w * (1 - w)) ^ 2 * exp (I * z * (Real.log ‖w‖ - Real.log ‖1 - w‖ : ℝ))

/-- The logarithm of `‖w / (1 - w)‖`. -/
local notation "ℓ" => fun w : ℂ ↦ Real.log ‖w‖ - Real.log ‖1 - w‖

private theorem norm_logitPower (z w : ℂ) :
    ‖κ[z] w‖ = (‖w‖ * ‖1 - w‖) ^ 2 * Real.exp (-z.im * ℓ w) := by
  simp only [norm_mul, norm_pow, norm_exp]
  congr 2
  simp [-ofReal_sub]

private theorem norm_logitPower_eq_rpow {z : ℂ} (hz : |z.im| < 2) (w : ℂ) :
    ‖κ[z] w‖ = ‖w‖ ^ (2 - z.im) * ‖1 - w‖ ^ (2 + z.im) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hz
  rw [norm_logitPower]
  rcases (norm_nonneg w).eq_or_lt with hx | hx
  · rw [← hx, Real.zero_rpow (by linarith)]
    simp
  rcases (norm_nonneg (1 - w)).eq_or_lt with hy | hy
  · rw [← hy, Real.zero_rpow (by linarith)]
    simp
  rw [Real.rpow_sub hx, Real.rpow_add hy, Real.rpow_two, Real.rpow_two, Real.rpow_def_of_pos hx,
    Real.rpow_def_of_pos hy, div_eq_mul_inv, ← Real.exp_neg, mul_pow]
  rw [show -z.im * (Real.log ‖w‖ - Real.log ‖1 - w‖) =
    -(Real.log ‖w‖ * z.im) + Real.log ‖1 - w‖ * z.im by ring, Real.exp_add]
  ring

private theorem logitPower_eq_zero {w : ℂ} (hw : w = 0 ∨ 1 - w = 0) (z : ℂ) : κ[z] w = 0 := by
  rcases hw with hw | hw <;> simp [hw]

private theorem continuousAt_logit {w : ℂ} (hw : ¬(w = 0 ∨ 1 - w = 0)) : ContinuousAt ℓ w := by
  rw [not_or] at hw
  exact (continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hw.1)).sub
    ((by fun_prop : ContinuousAt (fun w : ℂ ↦ ‖1 - w‖) w).log (norm_ne_zero_iff.mpr hw.2))

/-- The function `(w (1 - w))² (w / (1 - w)) ^ (i z)` is continuous for `|Im z| < 2`. -/
theorem continuous_logitPower {z : ℂ} (hz : |z.im| < 2) : Continuous κ[z] := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0 ∨ 1 - w = 0
  · obtain ⟨h1, h2⟩ := abs_lt.mp hz
    have hc : Continuous fun w : ℂ ↦ ‖w‖ ^ (2 - z.im) * ‖1 - w‖ ^ (2 + z.im) :=
      (continuous_norm.rpow_const fun _ ↦ .inr (by linarith)).mul
        ((by fun_prop : Continuous fun w : ℂ ↦ ‖1 - w‖).rpow_const fun _ ↦ .inr (by linarith))
    have hκ := logitPower_eq_zero hw z
    beta_reduce at hκ
    rw [ContinuousAt, hκ, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_logitPower_eq_rpow hz]
    convert hc.tendsto w
    rw [← norm_logitPower_eq_rpow hz, logitPower_eq_zero hw, norm_zero]
  · have := continuousAt_logit hw
    fun_prop

private theorem norm_logitPower_mul_exp_le {z w : ℂ} (h0 : ‖w‖ ≤ 1) (h1 : ‖1 - w‖ ≤ 1) {c : ℝ}
    (hc : |z.im| + c ≤ 2) : ‖κ[z] w‖ * Real.exp (c * |ℓ w|) ≤ 1 := by
  by_cases hw : w = 0 ∨ 1 - w = 0
  · rw [logitPower_eq_zero hw, norm_zero, zero_mul]
    exact zero_le_one
  rw [not_or] at hw
  have hx : 0 < ‖w‖ := norm_pos_iff.mpr hw.1
  have hy : 0 < ‖1 - w‖ := norm_pos_iff.mpr hw.2
  have key : ‖w‖ * ‖1 - w‖ * Real.exp |ℓ w| ≤ 1 := by
    rcases abs_cases (ℓ w) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
      calc _ = ‖w‖ * ‖w‖ := by field_simp
        _ ≤ 1 := by nlinarith
    · rw [h, neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
      calc _ = ‖1 - w‖ * ‖1 - w‖ := by field_simp
        _ ≤ 1 := by nlinarith
  have hb : -z.im * ℓ w ≤ |z.im| * |ℓ w| := by
    rw [← abs_neg z.im, ← abs_mul]
    exact le_abs_self _
  calc ‖κ[z] w‖ * Real.exp (c * |ℓ w|)
      = (‖w‖ * ‖1 - w‖) ^ 2 * Real.exp (-z.im * ℓ w + c * |ℓ w|) := by
        rw [norm_logitPower, mul_assoc, ← Real.exp_add]
    _ ≤ (‖w‖ * ‖1 - w‖) ^ 2 * Real.exp (2 * |ℓ w|) := by
        gcongr
        nlinarith [abs_nonneg (ℓ w)]
    _ = (‖w‖ * ‖1 - w‖ * Real.exp |ℓ w|) ^ 2 := by
        rw [mul_pow _ (Real.exp _), ← Real.exp_nat_mul, Nat.cast_ofNat]
    _ ≤ 1 := pow_le_one₀ (by positivity) key

/-- The function `(w (1 - w))² (w / (1 - w)) ^ (i z)` is at most `1` on the unit interval for
`|Im z| ≤ 2`. -/
theorem norm_logitPower_le_one {z w : ℂ} (hz : |z.im| ≤ 2) (h0 : ‖w‖ ≤ 1) (h1 : ‖1 - w‖ ≤ 1) :
    ‖κ[z] w‖ ≤ 1 := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    norm_logitPower_mul_exp_le (c := 0) h0 h1 (by simpa using hz)

private theorem abs_le_inv_mul_exp {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |s| ≤ ε⁻¹ * Real.exp (ε * |s|) := by
  rw [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]
  linarith [Real.add_one_le_exp (ε * |s|)]

private theorem sq_le_inv_sq_mul_exp {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |s| ^ 2 ≤ 2 * (ε⁻¹) ^ 2 * Real.exp (ε * |s|) := by
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hε.le (abs_nonneg s))
  have h' : (ε * |s|) ^ 2 ≤ 2 * Real.exp (ε * |s|) := by
    nlinarith [mul_nonneg hε.le (abs_nonneg s)]
  calc |s| ^ 2 = (ε⁻¹) ^ 2 * (ε * |s|) ^ 2 := by field_simp
    _ ≤ (ε⁻¹) ^ 2 * (2 * Real.exp (ε * |s|)) := by gcongr
    _ = _ := by ring

private theorem continuous_logit_mul_logitPower {z : ℂ} (hz : |z.im| < 2) :
    Continuous fun w ↦ I * (ℓ w : ℝ) * κ[z] w := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0 ∨ 1 - w = 0
  · set ε := (2 - |z.im|) / 2 with hε
    have hε0 : 0 < ε := by linarith
    have hp : |(z + ε * I).im| < 2 := by
      have : (z + ε * I).im = z.im + ε := by simp
      rw [this]
      linarith [abs_add_le z.im ε, abs_of_pos hε0]
    have hm : |(z - ε * I).im| < 2 := by
      have : (z - ε * I).im = z.im - ε := by simp
      rw [this]
      linarith [abs_sub z.im ε, abs_of_pos hε0]
    have hc : Continuous fun w ↦ ε⁻¹ * (‖κ[z + ε * I] w‖ + ‖κ[z - ε * I] w‖) :=
      continuous_const.mul ((continuous_logitPower hp).norm.add (continuous_logitPower hm).norm)
    have hle (w : ℂ) : ‖I * (ℓ w : ℝ) * κ[z] w‖ ≤
        ε⁻¹ * (‖κ[z + ε * I] w‖ + ‖κ[z - ε * I] w‖) := by
      have hexp : Real.exp (ε * |ℓ w|) ≤ Real.exp (-ε * ℓ w) + Real.exp (ε * ℓ w) := by
        rcases abs_cases (ℓ w) with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]
          linarith [Real.exp_pos (-ε * ℓ w)]
        · rw [h, mul_neg, ← neg_mul]
          linarith [Real.exp_pos (ε * ℓ w)]
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
      calc _ ≤ ε⁻¹ * Real.exp (ε * |ℓ w|) * ‖κ[z] w‖ := by
            gcongr
            exact abs_le_inv_mul_exp hε0 _
        _ ≤ ε⁻¹ * (Real.exp (-ε * ℓ w) + Real.exp (ε * ℓ w)) * ‖κ[z] w‖ := by gcongr
        _ = _ := by
            rw [norm_logitPower, norm_logitPower, norm_logitPower,
              show -(z + ε * I).im * ℓ w = -z.im * ℓ w + -ε * ℓ w by simp; ring,
              show -(z - ε * I).im * ℓ w = -z.im * ℓ w + ε * ℓ w by simp; ring,
              Real.exp_add, Real.exp_add]
            ring
    have h0 : I * (ℓ w : ℝ) * κ[z] w = 0 := by rw [logitPower_eq_zero hw, mul_zero]
    rw [ContinuousAt, h0]
    apply squeeze_zero_norm hle
    simpa only [logitPower_eq_zero hw, norm_zero, add_zero, mul_zero] using hc.tendsto w
  · have := continuousAt_logit hw
    fun_prop

private theorem norm_logitPower_add_sub_le {z : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : |z.im| + 2 * ε ≤ 2) {h : ℂ} (hh : ‖h‖ ≤ ε) {w : ℂ} (h0 : ‖w‖ ≤ 1) (h1 : ‖1 - w‖ ≤ 1) :
    ‖κ[z + h] w - κ[z] w - h * (I * (ℓ w : ℝ) * κ[z] w)‖ ≤ 2 * (ε⁻¹) ^ 2 * ‖h‖ ^ 2 := by
  set u : ℂ := I * h * (ℓ w : ℝ) with hu
  have hn : ‖u‖ = ‖h‖ * |ℓ w| := by
    rw [hu, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  have he : κ[z + h] w - κ[z] w - h * (I * (ℓ w : ℝ) * κ[z] w) = κ[z] w * (exp u - (1 + u)) := by
    simp only [mul_add, add_mul, exp_add, hu]
    ring
  have hT : ‖exp u - (1 + u)‖ ≤ ‖u‖ ^ 2 * Real.exp ‖u‖ := by
    simpa [Finset.sum_range_succ] using norm_exp_sub_sum_le_norm_mul_exp u 2
  rw [he, norm_mul]
  calc _ ≤ ‖κ[z] w‖ * (‖h‖ ^ 2 * |ℓ w| ^ 2 * Real.exp (ε * |ℓ w|)) := by
        gcongr
        refine hT.trans ?_
        rw [hn, mul_pow]
        gcongr
    _ ≤ ‖κ[z] w‖ *
        (‖h‖ ^ 2 * (2 * (ε⁻¹) ^ 2 * Real.exp (ε * |ℓ w|)) * Real.exp (ε * |ℓ w|)) := by
        gcongr
        exact sq_le_inv_sq_mul_exp hε _
    _ = 2 * (ε⁻¹) ^ 2 * ‖h‖ ^ 2 * (‖κ[z] w‖ * Real.exp (2 * ε * |ℓ w|)) := by
        rw [show 2 * ε * |ℓ w| = ε * |ℓ w| + ε * |ℓ w| by ring, Real.exp_add]
        ring
    _ ≤ 2 * (ε⁻¹) ^ 2 * ‖h‖ ^ 2 * 1 := by
        gcongr
        exact norm_logitPower_mul_exp_le h0 h1 hz
    _ = _ := mul_one _

section CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {X : A}

private theorem exists_real_of_mem_spectrum (h0 : 0 ≤ X) (h1 : X ≤ 1) {w : ℂ}
    (hw : w ∈ spectrum ℂ X) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ w = x ∧ ‖w‖ = x ∧ ‖1 - w‖ = 1 - x := by
  obtain ⟨hx0, hx1⟩ := spectrum_re_mem_unitInterval_of_nonneg_le_one h0 h1 hw
  have he := (IsSelfAdjoint.of_nonneg h0).mem_spectrum_eq_re hw
  refine ⟨w.re, hx0, hx1, he, ?_, ?_⟩
  · rw [he, ofReal_re, norm_real, Real.norm_of_nonneg hx0]
  · rw [he, ofReal_re, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hx1)]

private theorem norm_le_one_of_mem_spectrum (h0 : 0 ≤ X) (h1 : X ≤ 1) {w : ℂ}
    (hw : w ∈ spectrum ℂ X) : ‖w‖ ≤ 1 ∧ ‖1 - w‖ ≤ 1 := by
  obtain ⟨x, hx0, hx1, -, h, h'⟩ := exists_real_of_mem_spectrum h0 h1 hw
  exact ⟨h.le.trans hx1, by linarith⟩

/-- For `0 ≤ X ≤ 1` the operator `(X (1 - X))² (X / (1 - X)) ^ (i z)` has norm at most `1` for
`|Im z| ≤ 2`. -/
theorem norm_cfc_logitPower_le_one (h0 : 0 ≤ X) (h1 : X ≤ 1) {z : ℂ} (hz : |z.im| ≤ 2) :
    ‖cfc κ[z] X‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun _ hw ↦
    norm_logitPower_le_one hz (norm_le_one_of_mem_spectrum h0 h1 hw).1
      (norm_le_one_of_mem_spectrum h0 h1 hw).2

/-- For `0 ≤ X ≤ 1` the operator `(X (1 - X))² (X / (1 - X)) ^ (i z)` is holomorphic in `z`
for `|Im z| < 2`, in the norm. -/
theorem differentiableOn_cfc_logitPower (h0 : 0 ≤ X) (h1 : X ≤ 1) :
    DifferentiableOn ℂ (fun z ↦ cfc κ[z] X) {z | |z.im| < 2} := by
  intro z (hz : |z.im| < 2)
  suffices h : HasDerivAt (fun z ↦ cfc κ[z] X) (cfc (fun w ↦ I * (ℓ w : ℝ) * κ[z] w) X) z from
    h.differentiableAt.differentiableWithinAt
  set ε := (2 - |z.im|) / 2 with hε
  have hε0 : 0 < ε := by linarith
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (g := fun h : ℂ ↦ h ^ 2) ?_ (isLittleO_pow_id one_lt_two)
  refine IsBigO.of_bound (2 * (ε⁻¹) ^ 2) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hε0] with h hh
  rw [mem_closedBall_zero_iff] at hh
  have hzh : |(z + h).im| < 2 := by
    rw [add_im]
    linarith [abs_add_le z.im h.im, abs_im_le_norm h]
  have hc := (continuous_logitPower hz).continuousOn (s := spectrum ℂ X)
  have hc' := (continuous_logitPower hzh).continuousOn (s := spectrum ℂ X)
  have hd := (continuous_logit_mul_logitPower hz).continuousOn (s := spectrum ℂ X)
  rw [← cfc_smul h _ X hd, ← cfc_sub _ _ X hc' hc,
    ← cfc_sub (fun w ↦ κ[z + h] w - κ[z] w) (fun w ↦ h • (I * (ℓ w : ℝ) * κ[z] w)) X
      (hc'.sub hc) (hd.const_smul h), norm_pow]
  refine norm_cfc_le (by positivity) fun w hw ↦ ?_
  obtain ⟨hw0, hw1⟩ := norm_le_one_of_mem_spectrum h0 h1 hw
  exact norm_logitPower_add_sub_le hε0 (by linarith) hh hw0 hw1

omit [PartialOrder A] [StarOrderedRing A] in
/-- The operators `(X (1 - X))² (X / (1 - X)) ^ (i z)` commute with each other. -/
theorem commute_cfc_logitPower (z z' : ℂ) : Commute (cfc κ[z] X) (cfc κ[z'] X) :=
  cfc_commute_cfc _ _ X

omit [PartialOrder A] [StarOrderedRing A] in
/-- The operator `(X (1 - X))² (X / (1 - X)) ^ (i z)` commutes with `X`. -/
theorem commute_cfc_logitPower_self (hX : IsSelfAdjoint X) (z : ℂ) : Commute (cfc κ[z] X) X := by
  simpa only [cfc_id' ℂ X hX.isStarNormal] using cfc_commute_cfc κ[z] (fun w ↦ w) X

omit [PartialOrder A] [StarOrderedRing A] in
/-- The operator `(X (1 - X))² (X / (1 - X)) ^ (i z)` commutes with `1 - X`. -/
theorem commute_cfc_logitPower_one_sub (hX : IsSelfAdjoint X) (z : ℂ) :
    Commute (cfc κ[z] X) (1 - X) :=
  (Commute.one_right _).sub_right (commute_cfc_logitPower_self hX z)

private theorem cfc_eq_aeval (h0 : 0 ≤ X) (h1 : X ≤ 1) {f : ℂ → ℂ} (q : Polynomial ℂ)
    (h : ∀ x : ℝ, 0 < x → x < 1 → f x = q.eval (x : ℂ)) (hf0 : f 0 = q.eval 0)
    (hf1 : f 1 = q.eval 1) : cfc f X = Polynomial.aeval X q := by
  rw [← cfc_polynomial q X (IsSelfAdjoint.of_nonneg h0).isStarNormal]
  refine cfc_congr fun w hw ↦ ?_
  obtain ⟨x, hx0, hx1, rfl, -⟩ := exists_real_of_mem_spectrum h0 h1 hw
  rcases hx0.eq_or_lt with rfl | hx0
  · simpa using hf0
  rcases hx1.eq_or_lt with rfl | hx1
  · simpa using hf1
  exact h x hx0 hx1

/-- For `0 ≤ X ≤ 1` the operator `(X (1 - X))² (X / (1 - X)) ^ (i z)` is `X (1 - X)³` at
`z = i`. -/
theorem cfc_logitPower_I (h0 : 0 ≤ X) (h1 : X ≤ 1) : cfc κ[I] X = X * (1 - X) ^ 3 := by
  rw [cfc_eq_aeval h0 h1 (.X * (1 - .X) ^ 3 : Polynomial ℂ) (fun x hx0 hx1 ↦ ?_) (by simp)
    (by simp)]
  · simp
  have hy : 0 < 1 - x := sub_pos.mpr hx1
  have hx : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have h : ‖1 - (x : ℂ)‖ = 1 - x := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg hy.le]
  rw [h, norm_real, Real.norm_of_nonneg hx0.le, I_mul_I, neg_one_mul, ← ofReal_neg, ← ofReal_exp,
    neg_sub, Real.exp_sub, Real.exp_log hx0, Real.exp_log hy]
  push_cast
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]
  field_simp

/-- For `0 ≤ X ≤ 1` the operator `(X (1 - X))² (X / (1 - X)) ^ (i z)` is `X³ (1 - X)` at
`z = -i`. -/
theorem cfc_logitPower_neg_I (h0 : 0 ≤ X) (h1 : X ≤ 1) : cfc κ[-I] X = X ^ 3 * (1 - X) := by
  rw [cfc_eq_aeval h0 h1 (.X ^ 3 * (1 - .X) : Polynomial ℂ) (fun x hx0 hx1 ↦ ?_) (by simp)
    (by simp)]
  · simp
  have hy : 0 < 1 - x := sub_pos.mpr hx1
  have hx : 1 - (x : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h : ‖1 - (x : ℂ)‖ = 1 - x := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg hy.le]
  rw [h, norm_real, Real.norm_of_nonneg hx0.le, mul_neg, I_mul_I, neg_neg, one_mul, ← ofReal_exp,
    Real.exp_sub, Real.exp_log hx0, Real.exp_log hy]
  push_cast
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]
  field_simp

end CStarAlgebra

end Complex
