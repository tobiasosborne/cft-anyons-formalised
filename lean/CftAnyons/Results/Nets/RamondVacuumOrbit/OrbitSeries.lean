/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CftAnyons.ForMathlib.OneSubCpowSeries

/-!
# The orbit of the vacuum as a power series in the disc

Let `u 0, u 1, …` be orthogonal vectors with `‖u 0‖ = 1` and
`(n + 1) ‖u (n + 1)‖² = (n + 1 / 8) ‖u n‖²`. The series `Φ w = ∑ w ^ n u n` converges in the open
unit disc, it is continuous, and its inner products are `(1 - conj w z) ^ (-1 / 8)`. An operator
that depends linearly and continuously on a continuous function of the turn acts on `Φ w` term by
term. This is the analytic part of `module: ramond-vacuum-orbit.exists`.
-/

public section

open Finset Metric Topology
open scoped ComplexConjugate

namespace CftAnyons

local notation "𝕋" => AddCircle (1 : ℝ)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {u : ℕ → F}

/-- The norms of the descendants do not increase, so they are at most `1`. -/
theorem norm_descendant_le_one (h₀ : ‖u 0‖ = 1)
    (hu : ∀ n : ℕ, (n + 1 : ℂ) * inner ℂ (u (n + 1)) (u (n + 1)) =
      (n - (-1 / 8)) * inner ℂ (u n) (u n)) (n : ℕ) : ‖u n‖ ≤ 1 := by
  induction n with
  | zero => exact h₀.le
  | succ n ih =>
    have h := hu n
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : (n + 1 : ℝ) * ‖u (n + 1)‖ ^ 2 = (n + 1 / 8) * ‖u n‖ ^ 2 := by
      apply Complex.ofReal_injective
      push_cast
      simp only [Complex.coe_algebraMap] at h
      rw [h]
      ring
    have h₁ : ‖u n‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ih
    have h₂ : (0 : ℝ) ≤ n := n.cast_nonneg
    refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
    nlinarith [sq_nonneg ‖u n‖, sq_nonneg ‖u (n + 1)‖]

/-- **The orbit in the disc.** The series `Φ w = ∑ w ^ n u n` converges absolutely for `‖w‖ < 1`,
it is continuous there, and `⟪Φ w, Φ z⟫ = (1 - conj w z) ^ (-1 / 8)`. -/
theorem exists_orbit_series [CompleteSpace F] (h₀ : ‖u 0‖ = 1)
    (horth : ∀ m n, m ≠ n → inner ℂ (u m) (u n) = 0)
    (hu : ∀ n : ℕ, (n + 1 : ℂ) * inner ℂ (u (n + 1)) (u (n + 1)) =
      (n - (-1 / 8)) * inner ℂ (u n) (u n)) :
    ∃ Φ : ℂ → F, Φ 0 = u 0 ∧ (∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ w ^ n • u n) (Φ w)) ∧
      ContinuousOn Φ (ball 0 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
        inner ℂ (Φ w) (Φ z) = Complex.exp (-(1 / 8) * Complex.log (1 - conj w * z)) := by
  have hle := norm_descendant_le_one h₀ hu
  have hb (w : ℂ) (n : ℕ) : ‖w ^ n • u n‖ ≤ ‖w‖ ^ n := by
    rw [norm_smul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (hle n)
  have hsum : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ w ^ n • u n) (∑' n, w ^ n • u n) :=
    fun w hw ↦ (Summable.of_norm_bounded
      (summable_geometric_of_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)) (hb w)).hasSum
  refine ⟨fun w ↦ ∑' n, w ^ n • u n, ?_, hsum, fun w hw ↦ ?_, fun w hw z hz ↦ ?_⟩
  · change ∑' n, (0 : ℂ) ^ n • u n = u 0
    rw [tsum_eq_single 0 fun n hn ↦ by rw [zero_pow hn, zero_smul], pow_zero, one_smul]
  · obtain ⟨r, hwr, hr⟩ := exists_between (mem_ball_zero_iff.mp hw)
    have h₁ : ContinuousOn (fun w ↦ ∑' n, w ^ n • u n) (ball (0 : ℂ) r) := by
      refine continuousOn_tsum (u := fun n ↦ r ^ n) (fun n ↦ by fun_prop)
        (summable_geometric_of_lt_one ((norm_nonneg w).trans hwr.le) hr) fun n z hz ↦ ?_
      exact (hb z n).trans
        (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le n)
    exact (h₁.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hwr))).continuousWithinAt
  · have h₁ (n : ℕ) : inner ℂ (∑' n, w ^ n • u n) (u n) = conj w ^ n * inner ℂ (u n) (u n) := by
      have h := (innerSL ℂ (u n)).hasSum (hsum w hw)
      have h' := h.unique (hasSum_single n fun m hm ↦ by simp [horth n m hm.symm])
      rw [← inner_conj_symm]
      change conj ((innerSL ℂ (u n)) _) = _
      rw [h']
      simp only [map_smul, innerSL_apply_apply, smul_eq_mul, map_mul, map_pow,
        inner_conj_symm]
    have hc₀ : inner ℂ (u 0) (u 0) = 1 := by simp [inner_self_eq_norm_sq_to_K, h₀]
    have hlt : ‖conj w * z‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      rw [mem_ball_zero_iff] at hw hz
      nlinarith [norm_nonneg w, norm_nonneg z]
    have hne : 1 - conj w * z ≠ 0 := fun h ↦ by
      rw [← sub_eq_zero.mp h, norm_one] at hlt
      exact lt_irrefl _ hlt
    have h₂ := (innerSL ℂ (∑' n, w ^ n • u n)).hasSum (hsum z hz)
    have h₃ := Complex.hasSum_one_sub_cpow (c := fun n ↦ inner ℂ (u n) (u n)) hc₀ hu hlt
    rw [Complex.cpow_def_of_ne_zero hne] at h₃
    refine (h₂.unique (h₃.congr_fun fun n ↦ ?_)).trans (congrArg _ (by ring))
    simp only [map_smul, innerSL_apply_apply, smul_eq_mul, h₁, mul_pow]
    ring

/-- An operator `C e` that is linear and continuous in the function `e` acts on `Φ w` term by term:
if for the coefficients `b` of `(1 - x) ^ (n - 1 / 2)` the sum of the terms
`b k • C (ζ ^ (n - k)) (u m)` with `k + m = N` is `T (u N)` for every `N`, then
`C e (Φ w) = T (Φ w)` for `e = ζ ^ n (1 - w / ζ) ^ (n - 1 / 2)`. -/
theorem apply_orbit_series_eq [CompleteSpace F] (hle : ∀ n, ‖u n‖ ≤ 1)
    (C : C(𝕋, ℂ) →L[ℂ] (F →L[ℂ] F)) (T : F →L[ℂ] F) (n : ℕ)
    (hT : ∀ b : ℕ → ℂ, b 0 = 1 → (∀ k : ℕ, (k + 1) * b (k + 1) = (k - (n - 1 / 2)) * b k) →
      ∀ N, ∑ p ∈ antidiagonal N, b p.1 • C (fourier (n - p.1)) (u p.2) = T (u N))
    {w : ℂ} (hw : ‖w‖ < 1) {x : F} (hx : HasSum (fun n ↦ w ^ n • u n) x) {e : C(𝕋, ℂ)}
    (he : ∀ t, e t = fourier n t * (1 - w * fourier (-1) t) ^ (n - 1 / 2 : ℂ)) :
    C e x = T x := by
  obtain ⟨b, hb₀, hb⟩ := Complex.exists_coeff_one_sub_cpow (n - 1 / 2)
  have hnorm : ‖w • (fourier (-1) : C(𝕋, ℂ))‖ < 1 := by
    rwa [norm_smul, fourier_norm, mul_one]
  obtain ⟨y, hy, hyt⟩ := ContinuousMap.exists_hasSum_one_sub_cpow hb₀ hb hnorm
  -- The function `e` as a series of characters.
  have hes : HasSum (fun k : ℕ ↦ (b k * w ^ k) • (fourier (n - k) : C(𝕋, ℂ))) e := by
    have h₁ : e = fourier n * y := by
      ext t
      rw [he, ContinuousMap.mul_apply, hyt]
      rfl
    rw [h₁]
    refine (hy.mul_left (fourier n : C(𝕋, ℂ))).congr_fun fun k ↦ ?_
    ext t
    have h₂ : (fourier (n - k : ℤ) t : ℂ) = fourier n t * fourier (-1) t ^ k := by
      rw [sub_eq_add_neg, fourier_add]
      congr 1
      rw [fourier_apply, fourier_apply, ← Circle.coe_pow, ← AddCircle.toCircle_nsmul,
        ← natCast_zsmul, smul_smul, mul_neg_one]
    simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      smul_eq_mul, h₂]
    ring
  -- The double series.
  let f (p : ℕ × ℕ) : F := (b p.1 * w ^ p.1 * w ^ p.2) • C (fourier (n - p.1)) (u p.2)
  have hf : Summable f := by
    have h₁ := (Complex.summable_norm_coeff_one_sub_cpow hb₀ hb (norm_nonneg w) hw).mul_right ‖C‖
    have h₂ := summable_geometric_of_lt_one (norm_nonneg w) hw
    refine .of_norm_bounded (h₁.mul_of_nonneg h₂ (fun k ↦ by positivity) fun k ↦ by positivity)
      fun p ↦ ?_
    have h₃ : ‖C (fourier (n - p.1)) (u p.2)‖ ≤ ‖C‖ := by
      refine ((C _).le_of_opNorm_le (C.le_opNorm _) _).trans ?_
      rw [fourier_norm, mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (hle _)
    rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖b p.1‖ * ‖w‖ ^ p.1 * ‖w‖ ^ p.2 * ‖C (fourier (n - p.1)) (u p.2)‖
        ≤ ‖b p.1‖ * ‖w‖ ^ p.1 * ‖w‖ ^ p.2 * ‖C‖ := by gcongr
      _ = _ := by ring
  have h₁ : HasSum (fun k : ℕ ↦ (b k * w ^ k) • C (fourier (n - k)) x) (∑' p, f p) := by
    refine hf.hasSum.prod_fiberwise fun k ↦ ?_
    refine (((C (fourier (n - k))).hasSum hx).const_smul (b k * w ^ k)).congr_fun fun m ↦ ?_
    simp only [f, map_smul, smul_smul]
  have h₂ : HasSum (fun k : ℕ ↦ (b k * w ^ k) • C (fourier (n - k)) x) (C e x) := by
    refine ((ContinuousLinearMap.apply ℂ F x).hasSum (C.hasSum hes)).congr_fun fun k ↦ ?_
    simp
  have h₃ : HasSum (fun N ↦ ∑ p ∈ antidiagonal N, f p) (∑' p, f p) := by
    refine (((HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hf.hasSum).sigma
      fun N ↦ ?_)
    exact (antidiagonal N).hasSum f
  rw [h₂.unique h₁]
  refine h₃.unique ((T.hasSum hx).congr_fun fun N ↦ ?_)
  rw [map_smul, ← hT b hb₀ hb N, smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [smul_smul, ← mem_antidiagonal.mp hp, pow_add]
  change (b p.1 * w ^ p.1 * w ^ p.2) • _ = _
  congr 1
  ring

end CftAnyons
