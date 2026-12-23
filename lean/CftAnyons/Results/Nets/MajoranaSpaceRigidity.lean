/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace
import CftAnyons.ForMathlib.FourierRealForm
import CftAnyons.ForMathlib.SimpleFuncUniformApprox
import CftAnyons.Results.Nets.MajoranaOneParticle

/-!
# Rigidity of the localised one-particle vectors of the real fermion

A bounded complex-linear map of `ℓ²(ℕ)` that keeps the space of the one-particle vectors localised
in `S`, for every set `S` of points of the circle, is a real multiple of the identity.

In the function picture such a map commutes with the multiplication by indicator functions, hence by
simple functions, and by uniform approximation with the multiplication by `cos (2 π t)`. In
coordinates the latter is half the sum of the two shifts, up to the antilinear term
`conj (x 0) / 2` at `0`. The antilinear term makes the image of the first unit vector a real
multiple of it, and the shifts carry this multiple to all unit vectors.

Complex linearity is needed: the multiplication by any bounded real function is real-linear and
keeps all the spaces.
-/

@[expose] public section

open AddCircle MeasureTheory Set
open scoped ComplexConjugate

namespace CftAnyons

section multiplication

variable {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}

/-- In the function picture `ι` the vector `y` is `x` multiplied by the real function `p`. -/
private def IsMul (ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2) (p : AddCircle (1 : ℝ) → ℝ)
    (x y : lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  ∀ᵐ t, ι y t = p t * ι x t

private theorem IsMul.sub {p q : AddCircle (1 : ℝ) → ℝ} {x y z : lp (fun _ : ℕ ↦ ℂ) 2}
    (hy : IsMul ι p x y) (hz : IsMul ι q x z) : IsMul ι (p - q) x (y - z) := by
  rw [IsMul, map_sub]
  filter_upwards [hy, hz, Lp.coeFn_sub (ι y) (ι z)] with t h₁ h₂ h₃
  rw [h₃, Pi.sub_apply, h₁, h₂, Pi.sub_apply, Complex.ofReal_sub, sub_mul]

private theorem IsMul.add {p q : AddCircle (1 : ℝ) → ℝ} {x y z : lp (fun _ : ℕ ↦ ℂ) 2}
    (hy : IsMul ι p x y) (hz : IsMul ι q x z) : IsMul ι (p + q) x (y + z) := by
  rw [IsMul, map_add]
  filter_upwards [hy, hz, Lp.coeFn_add (ι y) (ι z)] with t h₁ h₂ h₃
  rw [h₃, Pi.add_apply, h₁, h₂, Pi.add_apply, Complex.ofReal_add, add_mul]

private theorem IsMul.smul {p : AddCircle (1 : ℝ) → ℝ} {x y : lp (fun _ : ℕ ↦ ℂ) 2}
    (hy : IsMul ι p x y) (r : ℝ) : IsMul ι p (r • x) (r • y) := by
  rw [IsMul, map_smul, map_smul]
  filter_upwards [hy, Lp.coeFn_smul r (ι x), Lp.coeFn_smul r (ι y)] with t h₁ h₂ h₃
  rw [h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₁, mul_smul_comm]

private theorem IsMul.norm_le {p : AddCircle (1 : ℝ) → ℝ} {x y : lp (fun _ : ℕ ↦ ℂ) 2}
    (hy : IsMul ι p x y) {C : ℝ} (hC : ∀ t, |p t| ≤ C) : ‖y‖ ≤ C * ‖x‖ := by
  rw [← ι.norm_map y, ← ι.norm_map x]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hy] with t h
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact hC t

private theorem IsMul.unique {p : AddCircle (1 : ℝ) → ℝ} {x y z : lp (fun _ : ℕ ↦ ℂ) 2}
    (hy : IsMul ι p x y) (hz : IsMul ι p x z) : y = z := by
  refine ι.injective (Lp.ext ?_)
  filter_upwards [hy, hz] with t h₁ h₂
  rw [h₁, h₂]

variable (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f)
include hι

/-- The multiplication by a bounded measurable real function is defined on all vectors. -/
private theorem exists_isMul {p : AddCircle (1 : ℝ) → ℝ} (hp : Measurable p) {C : ℝ}
    (hC : ∀ t, |p t| ≤ C) (x : lp (fun _ : ℕ ↦ ℂ) 2) : ∃ y, IsMul ι p x y := by
  have hmem : MemLp (fun t ↦ (p t : ℂ) * ι x t) 2 volume := by
    refine (Lp.memLp (ι x)).of_le_mul (c := C) ?_ (.of_forall fun t ↦ ?_)
    · exact (Complex.measurable_ofReal.comp hp).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact hC t
  obtain ⟨y, hy⟩ := exists_isMajoranaVector (f := hmem.toLp) <| by
    filter_upwards [hmem.coeFn_toLp, ((hι _ x).mpr rfl).1] with t h₁ h₂
    rw [h₁, map_mul, Complex.conj_ofReal, h₂, mul_left_comm]
  refine ⟨y, ?_⟩
  rw [IsMul, (hι _ _).mp hy]
  exact hmem.coeFn_toLp

/-- The coordinates of a vector multiplied by `cos (2 π t)`. -/
private theorem IsMul.coord {x y : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsMul ι (fun t ↦ (fourier (1 : ℤ) t : ℂ).re) x y) :
    y 0 = (conj (x 0) + x 1) / 2 ∧ ∀ n : ℕ, y (n + 1) = (x n + x (n + 2)) / 2 := by
  have hx := (hι _ x).mpr rfl
  have hy := (hι _ y).mpr rfl
  have hint : Integrable (ι x) haarAddCircle := by
    rw [← volume_eq_haarAddCircle_one]
    exact (Lp.memLp (ι x)).integrable one_le_two
  have hcoeff (n : ℤ) : fourierCoeff (ι y) n =
      (fourierCoeff (ι x) (n - 1) + fourierCoeff (ι x) (n + 1)) / 2 := by
    have h' : ι y =ᵐ[haarAddCircle] fun t ↦ (1 / 2 : ℂ) *
        ((fun t ↦ fourier (1 : ℤ) t * ι x t) + fun t ↦ fourier (-1 : ℤ) t * ι x t) t := by
      rw [← volume_eq_haarAddCircle_one]
      filter_upwards [h] with t ht
      rw [ht, Pi.add_apply, fourier_neg, Complex.re_eq_add_conj]
      ring
    have hadd := congrFun (fourierCoeff.add (hint.fourier_smul 1) (hint.fourier_smul (-1))) n
    simp only [smul_eq_mul, Pi.add_apply, fourierCoeff_fourier_mul, sub_neg_eq_add] at hadd
    rw [fourierCoeff_congr_ae h', fourierCoeff.const_mul, hadd]
    ring
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  constructor
  · have h₀ := hcoeff (0 : ℕ)
    rw [show ((0 : ℕ) : ℤ) - 1 = -(0 : ℕ) - 1 by simp,
      show ((0 : ℕ) : ℤ) + 1 = (1 : ℕ) by simp, hy.fourierCoeff_natCast,
      hx.fourierCoeff_neg_sub_one, hx.fourierCoeff_natCast] at h₀
    rw [← (starRingEnd ℂ).injective.eq_iff]
    field_simp at h₀
    simp only [map_div₀, map_add, Complex.conj_conj, map_ofNat]
    linear_combination h₀ / 2
  · intro n
    have h₀ := hcoeff (n + 1 : ℕ)
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℕ) by simp,
      show ((n + 1 : ℕ) : ℤ) + 1 = (n + 2 : ℕ) by push_cast; ring, hy.fourierCoeff_natCast,
      hx.fourierCoeff_natCast, hx.fourierCoeff_natCast] at h₀
    rw [← (starRingEnd ℂ).injective.eq_iff]
    field_simp at h₀
    simp only [map_div₀, map_add, map_ofNat]
    linear_combination h₀ / 2

variable {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
  (hT : ∀ S : Set (OnePoint ℝ), ∀ x ∈ majoranaSpace S, T x ∈ majoranaSpace S)
include hT

/-- A map that keeps all localised subspaces commutes with the multiplication by a multiple of an
indicator function. -/
private theorem isMul_map_piecewise (c : ℝ) {A : Set (AddCircle (1 : ℝ))} (hA : MeasurableSet A)
    {x y : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsMul ι (SimpleFunc.piecewise A hA (.const _ c) (.const _ 0)) x y) :
    IsMul ι (SimpleFunc.piecewise A hA (.const _ c) (.const _ 0)) (T x) (T y) := by
  classical
  let S : Set (OnePoint ℝ) := circleTurnPoint_periodic.lift '' A
  have hS (t) : circleTurnPoint_periodic.lift t ∈ S ↔ t ∈ A :=
    circleTurnPoint_lift_injective.mem_set_image
  have hy : y ∈ majoranaSpace S := by
    rw [mem_majoranaSpace_iff_ae hι]
    filter_upwards [h] with t ht htA
    simp [ht, (hS t).not.mp htA]
  have hz : c • x - y ∈ majoranaSpace Sᶜ := by
    rw [mem_majoranaSpace_iff_ae hι, map_sub, map_smul]
    filter_upwards [h, Lp.coeFn_sub (c • ι x) (ι y), Lp.coeFn_smul c (ι x)] with t h₁ h₂ h₃ htA
    have htA' : t ∈ A := (hS t).mp (not_not.mp htA)
    rw [h₂, Pi.sub_apply, h₃, Pi.smul_apply, h₁]
    simp [htA']
  have hy' := (mem_majoranaSpace_iff_ae hι).mp (hT _ _ hy)
  have hz' := (mem_majoranaSpace_iff_ae hι).mp (hT _ _ hz)
  have hTz : T (c • x - y) = c • T x - T y := by
    rw [map_sub, T.map_smul_of_tower]
  rw [hTz, map_sub, map_smul] at hz'
  filter_upwards [hy', hz', Lp.coeFn_sub (c • ι (T x)) (ι (T y)), Lp.coeFn_smul c (ι (T x))]
    with t h₁ h₂ h₃ h₄
  by_cases ht : t ∈ A
  · have h₅ := h₂ (not_not.mpr ((hS t).mpr ht))
    rw [h₃, Pi.sub_apply, h₄, Pi.smul_apply, sub_eq_zero] at h₅
    simp [← h₅, ht]
  · simp [h₁ ((hS t).not.mpr ht), ht]

/-- A map that keeps all localised subspaces commutes with the multiplication by a simple
function. -/
private theorem isMul_map_simpleFunc (s : SimpleFunc (AddCircle (1 : ℝ)) ℝ)
    {x y : lp (fun _ : ℕ ↦ ℂ) 2} (h : IsMul ι s x y) : IsMul ι s (T x) (T y) := by
  induction s using SimpleFunc.induction generalizing y with
  | const c hA => exact isMul_map_piecewise hι hT c hA h
  | @add f g _ hf hg =>
    obtain ⟨C, hC⟩ := f.exists_forall_norm_le
    obtain ⟨z, hz⟩ := exists_isMul hι f.measurable hC x
    have hyz : IsMul ι g x (y - z) := by
      simpa only [FunLike.coe_add, add_sub_cancel_left] using h.sub hz
    simpa only [← map_add, add_sub_cancel, ← FunLike.coe_add] using (hf hz).add (hg hyz)

/-- A map that keeps all localised subspaces commutes with the multiplication by a bounded
measurable real function. -/
private theorem isMul_map {q : AddCircle (1 : ℝ) → ℝ} (hq : Measurable q) {C : ℝ}
    (hC : ∀ t, |q t| ≤ C) {x y : lp (fun _ : ℕ ↦ ℂ) 2} (h : IsMul ι q x y) :
    IsMul ι q (T x) (T y) := by
  obtain ⟨z, hz⟩ := exists_isMul hι hq hC (T x)
  suffices T y = z from this ▸ hz
  have hle (ε : ℝ) (hε : 0 < ε) : ‖T y - z‖ ≤ ε * (‖T‖ * ‖x‖ + ‖T x‖) := by
    obtain ⟨s, hs⟩ := SimpleFunc.exists_abs_sub_le_of_abs_le hq hC hε
    obtain ⟨D, hD⟩ := s.exists_forall_norm_le
    obtain ⟨w, hw⟩ := exists_isMul hι s.measurable hD x
    have h₁ : ‖w - y‖ ≤ ε * ‖x‖ := (hw.sub h).norm_le hs
    have h₂ : ‖T w - z‖ ≤ ε * ‖T x‖ := ((isMul_map_simpleFunc hι hT s hw).sub hz).norm_le hs
    calc ‖T y - z‖ = ‖(T w - z) - T (w - y)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ε * ‖T x‖ + ‖T‖ * (ε * ‖x‖) :=
        (norm_sub_le _ _).trans (add_le_add h₂ ((T.le_opNorm _).trans (by gcongr)))
      _ = _ := by ring
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hK : 0 < ‖T‖ * ‖x‖ + ‖T x‖ + 1 := by positivity
  refine (hle (δ / (‖T‖ * ‖x‖ + ‖T x‖ + 1)) (by positivity)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ hK]
  exact mul_le_mul_of_nonneg_left (by linarith) hδ.le

end multiplication

/-- **Rigidity of the localised subspaces**: a bounded complex-linear map that keeps the space of
the one-particle vectors localised in `S`, for every set `S` of points of the circle, is a real
multiple of the identity. `module: majorana-space-rigidity.scalar` -/
theorem exists_eq_smul_one_of_majoranaSpace
    {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hT : ∀ S : Set (OnePoint ℝ), ∀ x ∈ majoranaSpace S, T x ∈ majoranaSpace S) :
    ∃ a : ℝ, T = (a : ℂ) • 1 := by
  obtain ⟨ι, hι, -⟩ := exists_isMajoranaVector_iff
  let δ (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n 1
  have hδ (n k : ℕ) : δ n k = if k = n then 1 else 0 := by
    simp [δ, lp.single_apply, Pi.single_apply]
  have hqm : Measurable fun t : AddCircle (1 : ℝ) ↦ (fourier (1 : ℤ) t : ℂ).re :=
    (Complex.continuous_re.comp (fourier (1 : ℤ)).continuous).measurable
  have hqb (t : AddCircle (1 : ℝ)) : |(fourier (1 : ℤ) t : ℂ).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by simp [fourier_apply])
  -- The products of `δ 0`, `i δ 0` and `δ (n + 1)` with `cos (2 π t)`.
  have hmul {x z : lp (fun _ : ℕ ↦ ℂ) 2} (h₀ : z 0 = (conj (x 0) + x 1) / 2)
      (h₁ : ∀ n : ℕ, z (n + 1) = (x n + x (n + 2)) / 2) :
      IsMul ι (fun t ↦ (fourier (1 : ℤ) t : ℂ).re) x z := by
    obtain ⟨y, hy⟩ := exists_isMul hι hqm hqb x
    suffices y = z from this ▸ hy
    ext n
    obtain _ | n := n
    · rw [(hy.coord hι).1, h₀]
    · rw [(hy.coord hι).2, h₁]
  have hadd (c : ℂ) (x z : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : (c • (x + z)) n = c * (x n + z n) := rfl
  have hsub (c : ℂ) (x z : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : (c • (x - z)) n = c * (x n - z n) := rfl
  have hsmul (c : ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : (c • x) n = c * x n := rfl
  have hzero : IsMul ι (fun t ↦ (fourier (1 : ℤ) t : ℂ).re) (δ 0) ((1 / 2 : ℂ) • (δ 0 + δ 1)) := by
    refine hmul ?_ fun n ↦ ?_ <;> rw [hadd] <;> simp [hδ, div_eq_inv_mul]
  have hzeroI : IsMul ι (fun t ↦ (fourier (1 : ℤ) t : ℂ).re) (Complex.I • δ 0)
      ((Complex.I / 2 : ℂ) • (δ 1 - δ 0)) := by
    refine hmul ?_ fun n ↦ ?_ <;> rw [hsub] <;> simp [hsmul, hδ, neg_div, ite_div]
  have hsucc (n : ℕ) : IsMul ι (fun t ↦ (fourier (1 : ℤ) t : ℂ).re) (δ (n + 1))
      ((1 / 2 : ℂ) • (δ n + δ (n + 2))) := by
    refine hmul ?_ fun k ↦ ?_
    · rw [hadd]
      simp [hδ, div_eq_inv_mul, eq_comm]
    · rw [hadd, add_comm (δ n (k + 1))]
      simp [hδ, div_eq_inv_mul]
  -- The image of `δ 0` is a real multiple `a` of `δ 0`.
  have h₁ := (isMul_map hι hT hqm hqb hzero).coord hι
  have h₂ := (isMul_map hι hT hqm hqb hzeroI).coord hι
  simp only [map_smul, map_add, map_sub, hadd, hsub, hsmul, map_mul, Complex.conj_I] at h₁ h₂
  have hreal : conj (T (δ 0) 0) = T (δ 0) 0 := by
    linear_combination -h₁.1 - Complex.I * h₂.1 +
      (T (δ 1) 0 - T (δ 0) 0 + conj (T (δ 0) 0) - T (δ 0) 1) / 2 * Complex.I_sq
  have h₀ : T (δ 0) = ((T (δ 0) 0).re : ℂ) • δ 0 := by
    ext n
    rw [hsmul, hδ, Complex.conj_eq_iff_re.mp hreal]
    obtain _ | n := n
    · simp
    · rw [ite_eq_right n.succ_ne_zero, mul_zero]
      linear_combination h₁.2 n + Complex.I * h₂.2 n -
        (T (δ 1) (n + 1) - T (δ 0) (n + 1) - T (δ 0) n - T (δ 0) (n + 2)) / 2 * Complex.I_sq
  set a : ℝ := (T (δ 0) 0).re
  -- The recursion along the unit vectors.
  have hstep {x y : lp (fun _ : ℕ ↦ ℂ) 2} (h : IsMul ι (fun t ↦ (fourier (1 : ℤ) t : ℂ).re) x y)
      (hx : T x = (a : ℂ) • x) : T y = (a : ℂ) • y := by
    have hy := isMul_map hι hT hqm hqb h
    rw [hx, Complex.coe_smul] at hy
    rw [Complex.coe_smul]
    exact hy.unique (h.smul a)
  have hδa (n : ℕ) : T (δ n) = (a : ℂ) • δ n ∧ T (δ (n + 1)) = (a : ℂ) • δ (n + 1) := by
    have hcancel {x y : lp (fun _ : ℕ ↦ ℂ) 2} (hx : T x = (a : ℂ) • x)
        (h : T ((1 / 2 : ℂ) • (x + y)) = (a : ℂ) • (1 / 2 : ℂ) • (x + y)) :
        T y = (a : ℂ) • y := by
      rw [map_smul, smul_comm (a : ℂ), map_add, smul_add (a : ℂ), hx] at h
      exact add_left_cancel (smul_right_injective _ (by norm_num : (1 / 2 : ℂ) ≠ 0) h)
    induction n with
    | zero => exact ⟨h₀, hcancel h₀ (hstep hzero h₀)⟩
    | succ n ih => exact ⟨ih.2, hcancel ih.1 (hstep (hsucc n) ih.2)⟩
  refine ⟨a, lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun n ↦ ?_⟩
  ext1
  exact (hδa n).1

end CftAnyons
