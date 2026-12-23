/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-! # Isometries whose matrix elements converge up to phases

If the moduli of all matrix elements of a family of linear isometries converge to those of a linear
isometry, then phases make the family converge strongly.
-/

@[expose] public section

open Filter Topology RCLike

variable {ι 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The squared distance of two vectors of the norm of `x`. -/
private theorem norm_sub_sq_of_norm_eq {a b : F} {r : ℝ} (ha : ‖a‖ = r) (hb : ‖b‖ = r) :
    ‖a - b‖ ^ 2 = 2 * r ^ 2 - 2 * re (inner 𝕜 b a) := by
  rw [@norm_sub_sq 𝕜, ha, hb, inner_re_symm]
  ring

/-- If the moduli of `a k` and of `a k + b k` converge to `r` and `r + β`, where `b k` converges to
the real number `β ≥ 1`, then the real part of `a k` converges to `r`. -/
private theorem tendsto_re_of_tendsto_norm {l : Filter ι} {a b : ι → 𝕜} {r β : ℝ} (hβ : 1 ≤ β)
    (ha : Tendsto (fun k ↦ ‖a k‖) l (𝓝 r)) (hb : Tendsto b l (𝓝 (β : 𝕜)))
    (hab : Tendsto (fun k ↦ ‖a k + b k‖) l (𝓝 (r + β))) :
    Tendsto (fun k ↦ re (a k)) l (𝓝 r) := by
  have h : Tendsto (fun k ↦ ‖a k + (β : 𝕜)‖) l (𝓝 (r + β)) := by
    have hd : Tendsto (fun k ↦ ‖a k + (β : 𝕜)‖ - ‖a k + b k‖) l (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hb)
      refine (abs_norm_sub_norm_le _ _).trans_eq ?_
      rw [add_sub_add_left_eq_sub, norm_sub_rev]
    simpa using hd.add hab
  have hre (k : ι) : re (a k) = (‖a k + (β : 𝕜)‖ ^ 2 - ‖a k‖ ^ 2 - β ^ 2) / (2 * β) := by
    rw [norm_sq_eq_def, norm_sq_eq_def, map_add, map_add, ofReal_re, ofReal_im]
    field_simp
    ring
  simp_rw [hre]
  convert (((h.pow 2).sub (ha.pow 2)).sub_const (β ^ 2)).div_const (2 * β) using 2
  field_simp
  ring

/-- If the moduli of the matrix elements of linear isometries `v k` converge to those of a linear
isometry `u`, and `v k` converges to `u` on one unit vector, then it converges at every vector. -/
private theorem LinearIsometry.tendsto_apply_of_tendsto_norm_inner {l : Filter ι}
    {v : ι → E →ₗᵢ[𝕜] F} {u : E →ₗᵢ[𝕜] F}
    (h : ∀ x y, Tendsto (fun k ↦ ‖inner 𝕜 y (v k x)‖) l (𝓝 ‖inner 𝕜 y (u x)‖))
    {x₀ : E} (hx₀ : ‖x₀‖ = 1) (h₀ : Tendsto (fun k ↦ v k x₀) l (𝓝 (u x₀))) (x : E) :
    Tendsto (fun k ↦ v k x) l (𝓝 (u x)) := by
  obtain ⟨s, hs, hβ⟩ : ∃ s : ℝ, s * s = 1 ∧ 1 ≤ 1 + 2 * (s * re (inner 𝕜 x₀ x)) := by
    rcases le_total 0 (re (inner 𝕜 x₀ x)) with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have h₁ : Tendsto (fun k ↦ inner 𝕜 (u x₀) (v k x)) l (𝓝 (inner 𝕜 x₀ x)) := by
    have hd : Tendsto (fun k ↦ inner 𝕜 (u x₀ - v k x₀) (v k x)) l (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k ↦ ‖v k x₀ - u x₀‖ * ‖x‖) (fun k ↦ ?_) ?_
      · refine (norm_inner_le_norm _ _).trans_eq ?_
        rw [norm_sub_rev, (v k).norm_map]
      · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h₀).mul_const ‖x‖
    refine (by simpa using hd.add_const (inner 𝕜 x₀ x) : Tendsto _ l _).congr fun k ↦ ?_
    rw [inner_sub_left, (v k).inner_map_map, sub_add_cancel]
  have h₂ : Tendsto (fun k ↦ inner 𝕜 (u x) (v k x₀)) l (𝓝 (inner 𝕜 x x₀)) := by
    simpa using (tendsto_const_nhds (x := u x)).inner (𝕜 := 𝕜) h₀
  have h₃ : Tendsto (fun k ↦ inner 𝕜 (u x₀) (v k x₀)) l (𝓝 1) := by
    simpa [inner_self_eq_norm_sq_to_K, hx₀] using
      (tendsto_const_nhds (x := u x₀)).inner (𝕜 := 𝕜) h₀
  have hsum : (s : 𝕜) * inner 𝕜 x x₀ + s * inner 𝕜 x₀ x + 1 =
      ((1 + 2 * (s * re (inner 𝕜 x₀ x)) : ℝ) : 𝕜) := by
    rw [← mul_add, ← inner_conj_symm x x₀, add_comm (starRingEnd 𝕜 _), add_conj]
    push_cast
    ring
  have hb : Tendsto (fun k ↦ (s : 𝕜) * inner 𝕜 (u x) (v k x₀) + s * inner 𝕜 (u x₀) (v k x) +
      inner 𝕜 (u x₀) (v k x₀)) l (𝓝 ((1 + 2 * (s * re (inner 𝕜 x₀ x)) : ℝ) : 𝕜)) :=
    hsum ▸ ((h₂.const_mul _).add (h₁.const_mul _)).add h₃
  have hself (y : E) : ‖inner 𝕜 (u y) (u y)‖ = ‖y‖ ^ 2 := by
    rw [u.inner_map_map, inner_self_eq_norm_sq_to_K, norm_pow, norm_ofReal, abs_norm]
  have hre : Tendsto (fun k ↦ re (inner 𝕜 (u x) (v k x))) l (𝓝 (‖x‖ ^ 2)) := by
    refine tendsto_re_of_tendsto_norm hβ (hself x ▸ h x (u x)) hb ?_
    have hs' : (s : 𝕜) * s = 1 := mod_cast hs
    have hn : ‖x + (s : 𝕜) • x₀‖ ^ 2 = ‖x‖ ^ 2 + (1 + 2 * (s * re (inner 𝕜 x₀ x))) := by
      rw [@norm_add_sq 𝕜, inner_smul_right, re_ofReal_mul, inner_re_symm, norm_smul, hx₀, mul_one,
        norm_ofReal, sq_abs, sq s, hs]
      ring
    rw [← hn, ← hself]
    refine (h (x + (s : 𝕜) • x₀) (u (x + (s : 𝕜) • x₀))).congr fun k ↦ ?_
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_ofReal]
    congr 1
    linear_combination (inner 𝕜 (u x₀) (v k x₀)) * hs'
  have hsq : Tendsto (fun k ↦ ‖v k x - u x‖ ^ 2) l (𝓝 0) := by
    simp_rw [norm_sub_sq_of_norm_eq (𝕜 := 𝕜) ((v _).norm_map x) (u.norm_map x)]
    convert (hre.const_mul 2).const_sub (2 * ‖x‖ ^ 2) using 2
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hsq.sqrt

/-- If the moduli of all matrix elements of linear isometries `v k` converge to those of a linear
isometry `u`, then there are phases `z k` such that `z k • v k` converges strongly to `u`. -/
theorem LinearIsometry.exists_phase_tendsto_apply {l : Filter ι} {v : ι → E →ₗᵢ[𝕜] F}
    {u : E →ₗᵢ[𝕜] F}
    (h : ∀ x y, Tendsto (fun k ↦ ‖inner 𝕜 y (v k x)‖) l (𝓝 ‖inner 𝕜 y (u x)‖)) :
    ∃ z : ι → 𝕜, (∀ k, ‖z k‖ = 1) ∧ ∀ x, Tendsto (fun k ↦ z k • v k x) l (𝓝 (u x)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨fun _ ↦ 1, fun _ ↦ norm_one, fun x ↦ by
      simpa [Subsingleton.elim x 0] using tendsto_const_nhds⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, ‖x₀‖ = 1 := ⟨_, norm_smul_inv_norm (𝕜 := 𝕜) hy⟩
  have hz (k : ι) : ∃ z : 𝕜, ‖z‖ = 1 ∧
      z * inner 𝕜 (u x₀) (v k x₀) = (‖inner 𝕜 (u x₀) (v k x₀)‖ : 𝕜) := by
    obtain ⟨z, hz, he⟩ := exists_norm_eq_mul_self (inner 𝕜 (u x₀) (v k x₀))
    exact ⟨z, hz, he.symm⟩
  choose z hz hz' using hz
  let w (k : ι) : E →ₗᵢ[𝕜] F := ⟨z k • (v k).toLinearMap, fun x ↦ by simp [norm_smul, hz]⟩
  have hw (k : ι) (x : E) : w k x = z k • v k x := rfl
  refine ⟨z, hz, LinearIsometry.tendsto_apply_of_tendsto_norm_inner (v := w) (fun x y ↦ ?_) hx₀ ?_⟩
  · simpa only [hw, inner_smul_right, norm_mul, hz, one_mul] using h x y
  · have hsq : Tendsto (fun k ↦ ‖w k x₀ - u x₀‖ ^ 2) l (𝓝 0) := by
      simp_rw [norm_sub_sq_of_norm_eq (𝕜 := 𝕜) ((w _).norm_map x₀) (u.norm_map x₀), hw,
        inner_smul_right, hz', ofReal_re, hx₀]
      have h₁ : Tendsto (fun k ↦ ‖inner 𝕜 (u x₀) (v k x₀)‖) l (𝓝 1) := by
        simpa [inner_self_eq_norm_sq_to_K, hx₀] using h x₀ (u x₀)
      convert (h₁.const_mul 2).const_sub (2 * 1 ^ 2) using 2
      norm_num
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using hsq.sqrt
