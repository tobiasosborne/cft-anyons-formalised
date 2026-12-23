/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CayleyDisc
public import CftAnyons.Defs.MobiusCover
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Instances.ZMultiples

/-!
# A continuous logarithm of the denominator on the covering group of the Möbius group

A real matrix of determinant one acts on the unit disc by `w ↦ (α w + β) / (conj β w + conj α)`. The
denominators form a cocycle. On the covering group of the Möbius group they have a continuous
logarithm that is again a cocycle, so all their real powers are defined consistently on the group.

Two continuous logarithms of one function on a connected set agree if their imaginary parts agree at
one point. This proves the cocycle rule, compared at the boundary point `1` of the disc, where the
imaginary part of the logarithm is given by the lift, and the invariance of `log (1 - conj w * z)`,
compared at `(0, 0)`.
-/

@[expose] public section

open Metric Set Topology
open scoped ComplexConjugate

namespace CftAnyons

namespace mobiusCover

/-- Two continuous logarithms of one function on a connected set are equal if their imaginary parts
agree at one point. -/
private theorem eqOn_of_exp_eq {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {F G : X → ℂ} (hF : ContinuousOn F s) (hG : ContinuousOn G s)
    (h : ∀ x ∈ s, Complex.exp (F x) = Complex.exp (G x)) {x₀ : X} (hx₀ : x₀ ∈ s)
    (h₀ : (F x₀).im = (G x₀).im) : EqOn F G s := by
  have hT : IsDiscrete (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) :=
    isDiscrete_iff_discreteTopology.2 (inferInstanceAs
      (DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi))))
  have hc : ContinuousOn (fun x ↦ (F x - G x).im) s :=
    Complex.continuous_im.comp_continuousOn (hF.sub hG)
  have hm : MapsTo (fun x ↦ (F x - G x).im) s (AddSubgroup.zmultiples (2 * Real.pi)) := by
    intro x hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h x hx)
    exact ⟨n, by simp [hn]⟩
  intro x hx
  have him : (F x - G x).im = 0 :=
    (hs.constant_of_mapsTo hT hc hm hx hx₀).trans (by simp [h₀])
  refine Complex.ext ?_ (by simpa [sub_eq_zero] using him)
  have := congrArg norm (h x hx)
  rwa [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at this

/-! ### The circle -/

/-- The point of the circle whose square has `t` turns. -/
private noncomputable def halfTurn (t : ℝ) : ℂ := Complex.exp (Real.pi * t * Complex.I)

private theorem halfTurn_eq (t : ℝ) :
    halfTurn t = ⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩ := by
  rw [halfTurn, ← Complex.ofReal_mul]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)

private theorem norm_halfTurn (t : ℝ) : ‖halfTurn t‖ = 1 := by
  rw [halfTurn, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private theorem halfTurn_mul_conj (t : ℝ) : halfTurn t * conj (halfTurn t) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_halfTurn]
  simp

private theorem continuous_halfTurn : Continuous halfTurn := by
  unfold halfTurn
  fun_prop

/-- The matrix in the complex coordinate on the unit vectors. -/
private theorem exists_pos_mul_halfTurn (g : mobiusCover) (t : ℝ) : ∃ r : ℝ, 0 < r ∧
    cayleyA g.1.1 * halfTurn t + cayleyB g.1.1 * conj (halfTurn t) = r * halfTurn (g.1.2 t) := by
  obtain ⟨r, hr, h⟩ := g.2 t
  refine ⟨r, hr, ?_⟩
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h₀ h₁
  rw [halfTurn_eq, halfTurn_eq]
  apply Complex.ext
  · simp [cayleyA, cayleyB]
    linarith
  · simp [cayleyA, cayleyB]
    linarith

/-- The denominator on the circle. -/
private theorem exists_pos_denom_eq (g : mobiusCover) (t : ℝ) : ∃ r : ℝ, 0 < r ∧
    conj (cayleyB g.1.1) * halfTurn t ^ 2 + conj (cayleyA g.1.1) =
        r * (halfTurn t * conj (halfTurn (g.1.2 t))) ∧
      discAct g.1.1 (halfTurn t ^ 2) = halfTurn (g.1.2 t) ^ 2 := by
  obtain ⟨r, hr, h⟩ := exists_pos_mul_halfTurn g t
  have h' := congrArg conj h
  simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal] at h'
  have h₁ := halfTurn_mul_conj t
  have h₂ := halfTurn_mul_conj (g.1.2 t)
  have hd : conj (cayleyB g.1.1) * halfTurn t ^ 2 + conj (cayleyA g.1.1) =
      r * (halfTurn t * conj (halfTurn (g.1.2 t))) := by
    linear_combination halfTurn t * h' - conj (cayleyA g.1.1) * h₁
  refine ⟨r, hr, hd, ?_⟩
  rw [discAct, div_eq_iff (discAct_denom_ne_zero _ (by simp [norm_halfTurn])), hd]
  linear_combination halfTurn t * h - cayleyB g.1.1 * h₁ -
    r * halfTurn t * halfTurn (g.1.2 t) * h₂

/-! ### The logarithm -/

/-- The logarithm of the denominator. -/
private noncomputable def logDenom (g : mobiusCover) (w : ℂ) : ℂ :=
  Real.log ‖cayleyA g.1.1‖ - (Real.pi * g.1.2 0 +
    Complex.arg (1 + conj (cayleyB g.1.1) / conj (cayleyA g.1.1))) * Complex.I +
    Complex.log (1 + conj (cayleyB g.1.1) / conj (cayleyA g.1.1) * w)

private theorem conj_cayleyA_ne_zero (g : mobiusCover) : conj (cayleyA g.1.1) ≠ 0 := by
  simpa using discAct_denom_ne_zero g.1.1 (w := 0) (by simp)

private theorem mem_slitPlane (g : mobiusCover) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 + conj (cayleyB g.1.1) / conj (cayleyA g.1.1) * w ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_mul, norm_div, RCLike.norm_conj, RCLike.norm_conj]
  exact (mul_le_of_le_one_right (by positivity) hw).trans_lt
    ((div_lt_one ((norm_nonneg _).trans_lt (norm_cayleyB_lt _))).2 (norm_cayleyB_lt _))

private theorem exp_logDenom (g : mobiusCover) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Complex.exp (logDenom g w) = conj (cayleyB g.1.1) * w + conj (cayleyA g.1.1) := by
  have hA := conj_cayleyA_ne_zero g
  have hA' : 0 < ‖cayleyA g.1.1‖ := (norm_nonneg _).trans_lt (norm_cayleyB_lt _)
  obtain ⟨r, hr, h, -⟩ := exists_pos_denom_eq g 0
  have hp := Complex.slitPlane_ne_zero (mem_slitPlane g (w := 1) (by simp))
  have h0 : halfTurn 0 = 1 := by simp [halfTurn]
  rw [mul_one] at hp
  set p := 1 + conj (cayleyB g.1.1) / conj (cayleyA g.1.1) with hpdef
  have hAp : conj (cayleyA g.1.1) * p = r * conj (halfTurn (g.1.2 0)) := by
    rw [hpdef, mul_add, mul_div_cancel₀ _ hA]
    rw [h0] at h
    linear_combination h
  have hr' : ‖cayleyA g.1.1‖ * ‖p‖ = r := by
    have := congrArg norm hAp
    rwa [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, norm_halfTurn, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr.le] at this
  have hphase : (‖cayleyA g.1.1‖ : ℂ) * Complex.exp (-((Real.pi * g.1.2 0 + p.arg) * Complex.I)) =
      conj (cayleyA g.1.1) := by
    have h₁ := Complex.norm_mul_exp_arg_mul_I p
    have h₂ := halfTurn_mul_conj (g.1.2 0)
    have hn : (‖p‖ : ℂ) ≠ 0 := by simpa using hp
    rw [Complex.exp_neg, add_mul, Complex.exp_add]
    change _ * (halfTurn (g.1.2 0) * _)⁻¹ = _
    have hh : halfTurn (g.1.2 0) ≠ 0 := left_ne_zero_of_mul_eq_one h₂
    rw [← div_eq_mul_inv, div_eq_iff (mul_ne_zero hh (Complex.exp_ne_zero _))]
    refine mul_right_cancel₀ hn ?_
    rw [← hr'] at hAp
    push_cast at hAp
    linear_combination -halfTurn (g.1.2 0) * hAp - conj (cayleyA g.1.1) * halfTurn (g.1.2 0) * h₁ -
      ‖cayleyA g.1.1‖ * ‖p‖ * h₂
  rw [logDenom, Complex.exp_add, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log hA', hphase, Complex.exp_log (Complex.slitPlane_ne_zero (mem_slitPlane g hw))]
  field_simp
  ring

private theorem continuousOn_logDenom :
    ContinuousOn (Function.uncurry logDenom) (univ ×ˢ closedBall 0 1) := by
  have hpair : Continuous fun g : mobiusCover ↦ (g.1.1, g.1.2 0) := continuous_induced_dom
  have hA : Continuous fun g : mobiusCover ↦ cayleyA g.1.1 :=
    continuous_cayleyA.comp hpair.fst
  have hB : Continuous fun g : mobiusCover ↦ cayleyB g.1.1 :=
    continuous_cayleyB.comp hpair.fst
  have hq : Continuous fun g : mobiusCover ↦ conj (cayleyB g.1.1) / conj (cayleyA g.1.1) :=
    (Complex.continuous_conj.comp hB).div (Complex.continuous_conj.comp hA) conj_cayleyA_ne_zero
  have harg : Continuous fun g : mobiusCover ↦
      Complex.arg (1 + conj (cayleyB g.1.1) / conj (cayleyA g.1.1)) :=
    continuous_iff_continuousAt.2 fun g ↦
      (Complex.continuousAt_arg (by simpa using mem_slitPlane g (w := 1) (by simp))).comp
        (continuous_const.add hq).continuousAt
  have hlog : Continuous fun g : mobiusCover ↦ Real.log ‖cayleyA g.1.1‖ :=
    hA.norm.log fun g ↦ ((norm_nonneg _).trans_lt (norm_cayleyB_lt _)).ne'
  have h₁ : Continuous fun g : mobiusCover ↦ (Real.log ‖cayleyA g.1.1‖ : ℂ) - (Real.pi * g.1.2 0 +
      Complex.arg (1 + conj (cayleyB g.1.1) / conj (cayleyA g.1.1))) * Complex.I :=
    (Complex.continuous_ofReal.comp hlog).sub (((continuous_const.mul
      (Complex.continuous_ofReal.comp hpair.snd)).add
        (Complex.continuous_ofReal.comp harg)).mul continuous_const)
  refine (h₁.comp continuous_fst).continuousOn.add (ContinuousOn.clog ?_ ?_)
  · exact (continuous_const.add ((hq.comp continuous_fst).mul continuous_snd)).continuousOn
  · rintro ⟨g, w⟩ ⟨-, hw⟩
    exact mem_slitPlane g (by simpa using hw)

private theorem continuousOn_logDenom_right (g : mobiusCover) :
    ContinuousOn (logDenom g) (closedBall 0 1) :=
  ContinuousOn.comp (g := Function.uncurry logDenom) (f := fun w ↦ (g, w))
    (t := univ ×ˢ closedBall 0 1) continuousOn_logDenom (Continuous.prodMk_right g).continuousOn
    fun _ hw ↦ mk_mem_prod (mem_univ _) hw

/-- On the circle the imaginary part is given by the lift. -/
private theorem im_logDenom (g : mobiusCover) (t : ℝ) :
    (logDenom g (halfTurn t ^ 2)).im = Real.pi * (t - g.1.2 t) := by
  have hlift : Continuous g.1.2 := by
    rw [← CircleDeg1Lift.coe_toOrderIso]
    exact (CircleDeg1Lift.toOrderIso g.1.2).continuous
  have hmem (t : ℝ) : ‖halfTurn t ^ 2‖ ≤ 1 := by simp [norm_halfTurn]
  have hc : Continuous fun t ↦ halfTurn t ^ 2 := continuous_halfTurn.pow 2
  have hn : Continuous fun t ↦
      Real.log ‖conj (cayleyB g.1.1) * halfTurn t ^ 2 + conj (cayleyA g.1.1)‖ :=
    Continuous.log (by fun_prop) fun t ↦ norm_ne_zero_iff.2 (discAct_denom_ne_zero _ (hmem t))
  have hd : Continuous fun t ↦ Real.pi * (t - g.1.2 t) :=
    continuous_const.mul (continuous_id'.sub hlift)
  have key := eqOn_of_exp_eq (s := univ) isPreconnected_univ
    (F := fun t ↦ logDenom g (halfTurn t ^ 2))
    (G := fun t ↦ (Real.log ‖conj (cayleyB g.1.1) * halfTurn t ^ 2 + conj (cayleyA g.1.1)‖ : ℂ) +
      (Real.pi * (t - g.1.2 t) : ℝ) * Complex.I)
    ((continuousOn_logDenom_right g).comp hc.continuousOn fun t _ ↦ by simpa using hmem t)
    (Continuous.continuousOn (by fun_prop))
    (fun t _ ↦ ?_) (mem_univ 0) ?_
  · simpa using congrArg Complex.im (key (mem_univ t))
  · obtain ⟨r, hr, h, -⟩ := exists_pos_denom_eq g t
    have hn : ‖conj (cayleyB g.1.1) * halfTurn t ^ 2 + conj (cayleyA g.1.1)‖ = r := by
      rw [h, norm_mul, norm_mul, RCLike.norm_conj, norm_halfTurn, norm_halfTurn, Complex.norm_real,
        Real.norm_of_nonneg hr.le, mul_one, mul_one]
    rw [exp_logDenom g (hmem t), hn, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, h]
    congr 1
    rw [halfTurn, halfTurn, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp
    ring
  · simp [halfTurn, logDenom, Complex.log_im]

private theorem norm_discAct_le_one (g : mobiusCover) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖discAct g.1.1 w‖ ≤ 1 := by
  rw [discAct, norm_div, div_le_one (norm_pos_iff.2 (discAct_denom_ne_zero _ hw))]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have := norm_sq_denom_sub g.1.1 w
  nlinarith [norm_nonneg w]

private theorem continuousOn_discAct (g : mobiusCover) :
    ContinuousOn (discAct g.1.1) (closedBall 0 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hw ↦
    discAct_denom_ne_zero _ (by simpa using hw)

/-- The cocycle rule on the closed disc. -/
private theorem logDenom_mul (g h : mobiusCover) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    logDenom (g * h) w = logDenom g (discAct h.1.1 w) + logDenom h w := by
  have hmaps : MapsTo (discAct h.1.1) (closedBall 0 1) (closedBall 0 1) := fun w hw ↦ by
    simpa using norm_discAct_le_one h (by simpa using hw)
  refine eqOn_of_exp_eq (convex_closedBall (0 : ℂ) 1).isPreconnected
    (continuousOn_logDenom_right (g * h))
    (((continuousOn_logDenom_right g).comp (continuousOn_discAct h) hmaps).add
      (continuousOn_logDenom_right h)) (fun w hw ↦ ?_) (x₀ := 1) (by simp) ?_ (by simpa using hw)
  · have hw : ‖w‖ ≤ 1 := by simpa using hw
    change _ = Complex.exp (logDenom g (discAct h.1.1 w) + logDenom h w)
    rw [Complex.exp_add, exp_logDenom _ hw, exp_logDenom _ hw,
      exp_logDenom _ (norm_discAct_le_one h hw)]
    exact discAct_denom_mul g.1.1 h.1.1 hw
  · have h1 : (1 : ℂ) = halfTurn 0 ^ 2 := by simp [halfTurn]
    obtain ⟨-, -, -, h2⟩ := exists_pos_denom_eq h 0
    change _ = (logDenom g (discAct h.1.1 1) + logDenom h 1).im
    rw [Complex.add_im, h1, h2, im_logDenom, im_logDenom, im_logDenom]
    have : (g * h).1.2 0 = g.1.2 (h.1.2 0) := rfl
    rw [this]
    ring

private theorem logDenom_rot (x : ℝ) (w : ℂ) :
    logDenom (rot x) w = -(Real.pi * x * Complex.I) := by
  have hA : cayleyA (rot x).1.1 = halfTurn x := by
    rw [halfTurn_eq]
    apply Complex.ext <;> simp [cayleyA, rot]
  have hB : cayleyB (rot x).1.1 = 0 := by
    apply Complex.ext <;> simp [cayleyB, rot]
  have hx : (rot x).1.2 0 = x := by simp [rot]
  simp [logDenom, hA, hB, hx, norm_halfTurn]

/-- The invariance of `log (1 - conj w * z)` up to the logarithms of the denominators. -/
private theorem log_one_sub_discAct (g : mobiusCover) {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    Complex.log (1 - conj (discAct g.1.1 w) * discAct g.1.1 z) =
      Complex.log (1 - conj w * z) - conj (logDenom g w) - logDenom g z := by
  have hslit {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) : 1 - conj w * z ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz.le).trans_lt hw
  have hact : ContinuousOn (discAct g.1.1) (ball 0 1) :=
    (continuousOn_discAct g).mono ball_subset_closedBall
  have hlog : ContinuousOn (logDenom g) (ball 0 1) :=
    (continuousOn_logDenom_right g).mono ball_subset_closedBall
  have hfst : MapsTo Prod.fst (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) (ball 0 1) := fun _ h ↦ h.1
  have hsnd : MapsTo Prod.snd (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) (ball 0 1) := fun _ h ↦ h.2
  refine eqOn_of_exp_eq (s := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)
    (F := fun p ↦ Complex.log (1 - conj (discAct g.1.1 p.1) * discAct g.1.1 p.2))
    (G := fun p ↦ Complex.log (1 - conj p.1 * p.2) - conj (logDenom g p.1) - logDenom g p.2)
    ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected ?_ ?_ ?_ (x₀ := (0, 0))
    (by simp) ?_ (x := (w, z)) (by simp [hw, hz])
  · refine ContinuousOn.clog (continuousOn_const.sub
      ((Complex.continuous_conj.comp_continuousOn (hact.comp continuousOn_fst hfst)).mul
        (hact.comp continuousOn_snd hsnd))) fun p hp ↦ hslit ?_ ?_
    · exact norm_discAct_lt_one _ (by simpa using hp.1)
    · exact norm_discAct_lt_one _ (by simpa using hp.2)
  · refine ((ContinuousOn.clog (by fun_prop) fun p hp ↦ ?_).sub
      (Complex.continuous_conj.comp_continuousOn (hlog.comp continuousOn_fst hfst))).sub
      (hlog.comp continuousOn_snd hsnd)
    exact hslit (by simpa using hp.1) (by simpa using hp.2)
  · rintro ⟨w, z⟩ ⟨hw, hz⟩
    have hw : ‖w‖ < 1 := by simpa using hw
    have hz : ‖z‖ < 1 := by simpa using hz
    have hdw := (map_ne_zero (starRingEnd ℂ)).2 (discAct_denom_ne_zero g.1.1 hw.le)
    have hdz := discAct_denom_ne_zero g.1.1 hz.le
    dsimp only
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_conj, exp_logDenom g hw.le,
      exp_logDenom g hz.le, Complex.exp_log (Complex.slitPlane_ne_zero (hslit hw hz)),
      Complex.exp_log (Complex.slitPlane_ne_zero
        (hslit (norm_discAct_lt_one _ hw) (norm_discAct_lt_one _ hz))), div_div,
      eq_div_iff (mul_ne_zero hdw hdz), discAct, discAct, map_div₀, div_mul_div_comm, sub_mul,
      div_mul_cancel₀ _ (mul_ne_zero hdw hdz)]
    have hdet : cayleyA g.1.1 * conj (cayleyA g.1.1) -
        cayleyB g.1.1 * conj (cayleyB g.1.1) = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      exact_mod_cast norm_sq_cayleyA_sub g.1.1
    simp only [map_add, map_mul, Complex.conj_conj]
    linear_combination (1 - conj w * z) * hdet
  · have h1 : 1 - conj (discAct g.1.1 0) * discAct g.1.1 0 =
        ((1 - ‖discAct g.1.1 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have h2 := norm_discAct_lt_one g.1.1 (w := 0) (by simp)
    dsimp only
    rw [h1, ← Complex.ofReal_log (by nlinarith [norm_nonneg (discAct g.1.1 0)])]
    simp

/-- **A continuous logarithm of the denominator on the covering group.** On the covering group of
the Möbius group the denominator `conj β w + conj α` of the action on the unit disc has a continuous
logarithm which satisfies the cocycle rule, is `-iπx` on the rotation by `x` turns, and describes
how `log (1 - conj w * z)` changes under the action. `module: mobius-cover-cocycle.exists` -/
theorem exists_log_cocycle :
    ∃ l : mobiusCover → ℂ → ℂ,
      ContinuousOn (Function.uncurry l) (Set.univ ×ˢ Metric.ball 0 1) ∧
      (∀ g : mobiusCover, ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (l g w) =
        starRingEnd ℂ (cayleyB g.1.1) * w + starRingEnd ℂ (cayleyA g.1.1)) ∧
      (∀ g h : mobiusCover, ∀ w ∈ Metric.ball (0 : ℂ) 1,
        l (g * h) w = l g (discAct h.1.1 w) + l h w) ∧
      (∀ x : ℝ, ∀ w ∈ Metric.ball (0 : ℂ) 1, l (rot x) w = -(Real.pi * x * Complex.I)) ∧
      ∀ g : mobiusCover, ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.log (1 - starRingEnd ℂ (discAct g.1.1 w) * discAct g.1.1 z) =
          Complex.log (1 - starRingEnd ℂ w * z) - starRingEnd ℂ (l g w) - l g z := by
  simp only [mem_ball_zero_iff]
  exact ⟨logDenom, continuousOn_logDenom.mono (prod_mono_right ball_subset_closedBall),
    fun g w hw ↦ exp_logDenom g hw.le, fun g h w hw ↦ logDenom_mul g h hw.le,
    fun x w _ ↦ logDenom_rot x w, fun g w hw z hz ↦ log_one_sub_discAct g hw hz⟩

end mobiusCover

end CftAnyons
