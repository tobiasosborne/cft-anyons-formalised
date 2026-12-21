/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Compressed lifts converge on the finite codes in the full output norm

Module `full-output-lifts`.
-/

@[expose] public section

namespace CftAnyons

open Filter
open scoped InnerProduct Topology

/-- `module: full-output-lifts.compression` -/
theorem adjoint_compression_and_norm_le {𝒦 𝒟 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ
    𝒦] [CompleteSpace 𝒦] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] (e : 𝒦
    →L[ℂ] 𝒟) (he : e† ∘L e = 1) (b : 𝒟 →L[ℂ] 𝒟) : (e† ∘L b ∘L e)† = e† ∘L b† ∘L e ∧ ‖e† ∘L b ∘L e‖
    ≤ ‖b‖ := by
  have hen : ‖e‖ ≤ 1 := by
    refine e.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [e.norm_map_iff_adjoint_comp_self.mpr he, one_mul]
  have hdn : ‖e†‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ e).le.trans hen
  constructor
  · simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  · have hb : ‖b ∘L e‖ ≤ ‖b‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hen)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hdn).trans hb)

/-- `module: full-output-lifts.tendsto` -/
theorem tendsto_norm_compression_comp_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ
    H] [CompleteSpace H] {𝒦 𝒟 : ℕ → Type*} [∀ k, NormedAddCommGroup (𝒦 k)] [∀ k, InnerProductSpace
    ℂ (𝒦 k)] [∀ k, CompleteSpace (𝒦 k)] [∀ k, NormedAddCommGroup (𝒟 k)] [∀ k, InnerProductSpace ℂ
    (𝒟 k)] [∀ k, CompleteSpace (𝒟 k)] (e : ∀ k, 𝒦 k →L[ℂ] 𝒟 k) (he : ∀ k, (e k)† ∘L e k = 1) (𝒯 : ∀
    k, H →L[ℂ] 𝒟 k) (h𝒯 : ∀ k, ‖𝒯 k‖ ≤ 1) (P : ℕ → H →L[ℂ] H) (hPlim : ∀ ξ, Tendsto (fun k ↦ P k ξ)
    atTop (𝓝 ξ)) (T : ∀ k, H →L[ℂ] 𝒦 k) (hT𝒯 : Tendsto (fun k ↦ ‖e k ∘L T k - 𝒯 k ∘L P k‖) atTop (𝓝
    0)) (a : H →L[ℂ] H) (b : ∀ k, 𝒟 k →L[ℂ] 𝒟 k) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) (hb𝒯 : Tendsto (fun
    k ↦ ‖b k ∘L 𝒯 k - 𝒯 k ∘L a‖) atTop (𝓝 0)) (ξ : H) : Tendsto (fun k ↦ ‖((e k)† ∘L b k ∘L e k) (T
    k ξ) - T k (a ξ)‖) atTop (𝓝 0) := by
  let E (k : ℕ) := e k ∘L T k - 𝒯 k ∘L P k
  let F (k : ℕ) := b k ∘L 𝒯 k - 𝒯 k ∘L a
  have h₁ := (tendsto_const_nhds (x := C)).mul (hT𝒯.mul
    (tendsto_const_nhds (x := ‖ξ‖)))
  have h₂ := hb𝒯.mul (hPlim ξ).norm
  have h₃ := (tendsto_const_nhds (x := ‖a‖)).mul
    (((hPlim ξ).sub (tendsto_const_nhds (x := ξ))).norm)
  have h₄ := ((tendsto_const_nhds (x := a ξ)).sub (hPlim (a ξ))).norm
  have h₅ := hT𝒯.mul (tendsto_const_nhds (x := ‖a ξ‖))
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun k ↦ C * (‖E k‖ * ‖ξ‖) + ‖F k‖ * ‖P k ξ‖ +
      ‖a‖ * ‖P k ξ - ξ‖ + ‖a ξ - P k (a ξ)‖ + ‖E k‖ * ‖a ξ‖) ?_ ?_
  · intro k
    have hleft (x : 𝒦 k) : ((e k)†) (e k x) = x :=
      DFunLike.congr_fun (he k) x
    have hen : ‖e k‖ ≤ 1 := by
      refine (e k).opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [(e k).norm_map_iff_adjoint_comp_self.mpr (he k), one_mul]
    have hdn : ‖(e k)†‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ (e k)).le.trans hen
    let x₁ := b k (E k ξ)
    let x₂ := F k (P k ξ)
    let x₃ := 𝒯 k (a (P k ξ - ξ))
    let x₄ := 𝒯 k (a ξ - P k (a ξ))
    let x₅ := -E k (a ξ)
    have hsplit : ((e k)† ∘L b k ∘L e k) (T k ξ) - T k (a ξ) =
        ((e k)†) (x₁ + x₂ + x₃ + x₄ + x₅) := by
      simp only [x₁, x₂, x₃, x₄, x₅, E, F, ContinuousLinearMap.comp_apply,
        sub_apply, map_add, map_sub, map_neg, hleft]
      abel
    have hb₁ : ‖x₁‖ ≤ C * (‖E k‖ * ‖ξ‖) := by
      calc
        ‖x₁‖ ≤ ‖b k‖ * ‖E k ξ‖ := (b k).le_opNorm _
        _ ≤ _ := mul_le_mul (hb k) ((E k).le_opNorm _) (norm_nonneg _)
          ((norm_nonneg _).trans (hb k))
    have hb₂ : ‖x₂‖ ≤ ‖F k‖ * ‖P k ξ‖ := (F k).le_opNorm _
    have hb₃ : ‖x₃‖ ≤ ‖a‖ * ‖P k ξ - ξ‖ :=
      ((𝒯 k).le_opNorm _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) (h𝒯 k)).trans (a.le_opNorm _)
    have hb₄ : ‖x₄‖ ≤ ‖a ξ - P k (a ξ)‖ :=
      ((𝒯 k).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (h𝒯 k))
    have hb₅ : ‖x₅‖ ≤ ‖E k‖ * ‖a ξ‖ := by
      simpa only [x₅, norm_neg] using (E k).le_opNorm (a ξ)
    rw [hsplit]
    refine ((((e k)†).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hdn)).trans ?_
    refine (norm_add_le _ _).trans (add_le_add ?_ hb₅)
    refine (norm_add_le _ _).trans (add_le_add ?_ hb₄)
    refine (norm_add_le _ _).trans (add_le_add ?_ hb₃)
    exact (norm_add_le _ _).trans (add_le_add hb₁ hb₂)
  · simpa only [E, F, zero_mul, mul_zero, sub_self, norm_zero, add_zero] using
      ((((h₁.add h₂).add h₃).add h₄).add h₅)

end CftAnyons
