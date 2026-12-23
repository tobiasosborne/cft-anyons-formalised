/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.UpperExtension
import CftAnyons.ForMathlib.PoissonExtension
import CftAnyons.Results.Nets.RotationWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Positive rotation energy gives positive translations

Module `positive-translations`. The rotation through `2 a exp (-s)`, conjugated by the dilation by
`exp s`, tends to the translation through `a` as `s → ∞`. In a strongly continuous representation
with positive rotation energy the conjugated rotations act on a total set of vectors by characters
`exp (i m a)` with `m ≥ 0`, so the Poisson average of the translations is a contractive extension to
the upper half-plane.

## Main result

* `CftAnyons.hasUpperExtension_mobiusTranslate`: the translations have a contractive extension.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : PSL →* unitary (H →L[ℂ] H)}

/-- The rotation through `2 * a * exp (-s)`, conjugated by the dilation by `exp s`, tends to the
translation through `a`. -/
private theorem tendsto_mobiusDilate_mul_rot_mul_neg (a : ℝ) :
    Tendsto (fun s : ℝ ↦
      mobiusDilate s * mobiusRot (2 * a * Real.exp (-s)) * mobiusDilate (-s)) atTop
      (𝓝 (mobiusTranslate a)) := by
  have hg (s : ℝ) : ∃ g : SL, (g : PSL) =
      mobiusDilate s * mobiusRot (2 * a * Real.exp (-s)) * mobiusDilate (-s) ∧
      (g : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos (a * Real.exp (-s)), Real.exp s * Real.sin (a * Real.exp (-s));
          -(Real.exp (-s) * Real.sin (a * Real.exp (-s))), Real.cos (a * Real.exp (-s))] := by
    obtain ⟨r, hr, hr'⟩ := mobiusRot_matrix (2 * a * Real.exp (-s))
    refine ⟨_, by rw [← hr]; rfl, ?_⟩
    have h1 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by rw [← Real.exp_add, add_halves]
    have h2 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : Real.exp (-(s / 2)) * Real.exp (-(s / 2)) = Real.exp (-s) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : 2 * a * Real.exp (-s) / 2 = a * Real.exp (-s) := by ring
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hr', h4]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div] <;> grind
  choose g hg hm using hg
  simp_rw [← hg]
  refine (continuous_quotient_mk'.tendsto
    (⟨!![(1 : ℝ), a; 0, 1], by simp [Matrix.det_fin_two]⟩ : SL)).comp ?_
  have he : Tendsto (fun s : ℝ ↦ a * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul a
  have hcos : Tendsto (fun s : ℝ ↦ Real.cos (a * Real.exp (-s))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp he
  have hsin0 : Tendsto (fun s : ℝ ↦ -(Real.exp (-s) * Real.sin (a * Real.exp (-s)))) atTop
      (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.mul ((Real.continuous_sin.tendsto 0).comp he)).neg
  have hsin : Tendsto (fun s : ℝ ↦ Real.exp s * Real.sin (a * Real.exp (-s))) atTop (𝓝 a) := by
    have h : Tendsto (fun s : ℝ ↦ a * Real.sinc (a * Real.exp (-s))) atTop (𝓝 a) := by
      simpa [Function.comp_def] using ((Real.continuous_sinc.tendsto 0).comp he).const_mul a
    refine h.congr fun s ↦ ?_
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero ha (Real.exp_ne_zero _)), Real.exp_neg]
      field_simp
  refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
  simp_rw [hm]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;>
    simpa using by first | exact hcos | exact hsin | exact hsin0
/-- The images of the weight vectors of the rotations under the dilation by `exp s` are total, and
the conjugated rotations act on them by characters with nonnegative frequency. -/
private theorem dense_span_character
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    (s : ℝ) :
    Dense (Submodule.span ℂ {ξ : H | ∃ m : ℝ, 0 ≤ m ∧ ∀ u : ℝ,
      (U (mobiusDilate s * mobiusRot (2 * u * Real.exp (-s)) * mobiusDilate (-s)) : H →L[ℂ] H) ξ =
        Complex.exp (m * u * Complex.I) • ξ} : Set H) := by
  have hneg : mobiusDilate (-s) * mobiusDilate s = 1 := by
    rw [← mobiusDilate_add, neg_add_cancel, mobiusDilate_zero]
  have hsurj : Function.Surjective (U (mobiusDilate s) : H →L[ℂ] H) := fun ξ ↦
    ⟨(U (mobiusDilate (-s)) : H →L[ℂ] H) ξ, by
      change (U (mobiusDilate s) * U (mobiusDilate (-s)) : unitary (H →L[ℂ] H)).1 ξ = ξ
      rw [← map_mul, ← mobiusDilate_add, add_neg_cancel, mobiusDilate_zero, map_one]
      rfl⟩
  have hd : Dense ((⨆ n : ℕ, rotationWeightSpace U n : Submodule ℂ H) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (topologicalClosure_iSup_rotationWeightSpace hc hU)
  refine (hsurj.denseRange.dense_image (U (mobiusDilate s) : H →L[ℂ] H).continuous hd).mono ?_
  rw [Set.image_subset_iff]
  change (⨆ n : ℕ, rotationWeightSpace U n) ≤
    (Submodule.span ℂ _).comap (U (mobiusDilate s) : H →L[ℂ] H).toLinearMap
  refine iSup_le fun n ξ hξ ↦
    Submodule.subset_span ⟨2 * n * Real.exp (-s), by positivity, fun u ↦ ?_⟩
  change (U (mobiusDilate s * mobiusRot (2 * u * Real.exp (-s)) * mobiusDilate (-s)) *
    U (mobiusDilate s) : unitary (H →L[ℂ] H)).1 ξ = _
  rw [← map_mul, mul_assoc, hneg, mul_one, map_mul]
  change (U (mobiusDilate s) : H →L[ℂ] H) ((U (mobiusRot _) : H →L[ℂ] H) ξ) = _
  rw [mem_rotationWeightSpace.mp hξ, map_smul]
  change Complex.exp _ • (U (mobiusDilate s) : H →L[ℂ] H) ξ =
    Complex.exp _ • (U (mobiusDilate s) : H →L[ℂ] H) ξ
  congr 2
  push_cast
  ring

/-- In a strongly continuous representation of the Möbius group with positive rotation energy the
translations extend to a strongly continuous family of contractions that is holomorphic in the upper
half-plane. -/
private theorem exists_extension_mobiusTranslate
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U) :
    ∃ S : ℂ → H →L[ℂ] H, (∀ a : ℝ, S a = U (mobiusTranslate a)) ∧ (∀ z, ‖S z‖ ≤ 1) ∧
      (∀ ξ, Continuous fun z ↦ S z ξ) ∧
      ∀ ξ, DifferentiableOn ℂ (fun z ↦ S z ξ) {z | 0 < z.im} := by
  have hb (g : PSL) : ‖(U g : H →L[ℂ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
      rw [ContinuousLinearMap.norm_map_of_mem_unitary (U g).2, one_mul]
  refine exists_contractive_extension_of_tendsto
    (W := fun n u ↦ U (mobiusDilate n * mobiusRot (2 * u * Real.exp (-n)) * mobiusDilate (-n)))
    (fun ξ ↦ (hc ξ).comp continuous_mobiusTranslate)
    (fun _ ↦ hb _)
    (fun n ξ ↦ (hc ξ).comp ?_) (fun _ _ ↦ hb _)
    (fun n ↦ dense_span_character hc hU n)
    fun a ξ ↦ ((hc ξ).tendsto _).comp
      ((tendsto_mobiusDilate_mul_rot_mul_neg a).comp tendsto_natCast_atTop_atTop)
  exact (continuous_const.mul (continuous_mobiusRot.comp (by fun_prop))).mul continuous_const

/-- In a strongly continuous representation of the Möbius group with positive rotation energy the
translations have a contractive extension to the upper half-plane.
`module: positive-translations.main` -/
theorem hasUpperExtension_mobiusTranslate
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U) :
    HasUpperExtension fun a ↦ (U (mobiusTranslate a) : H →L[ℂ] H) := by
  obtain ⟨S, hS, hb, hcont, hd⟩ := exists_extension_mobiusTranslate hc hU
  exact ⟨S, hS, fun z _ ↦ hb z, fun ξ ↦ ⟨hd ξ, (hcont ξ).continuousOn⟩⟩

end CftAnyons
