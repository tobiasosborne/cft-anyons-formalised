/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalMobiusNet
import CftAnyons.ForMathlib.PeriodicFourierUniqueness
import CftAnyons.Results.Nets.RotationWeights
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A rotation-invariant vector is Möbius invariant

Module `rotation-invariant-vector`. Let `U` be a strongly continuous unitary representation of the
Möbius group with positive rotation energy, and `ξ` a vector fixed by the rotations. The function
`φ m = ⟪ξ, U m ξ⟫` does not change under rotations on either side. Every real matrix of determinant
one is `g gᵀ` times a rotation, so `φ mᵀ = φ m`. Hence `θ ↦ φ (g R(θ) gᵀ)` is even. It has no
negative frequencies, so it is constant, and its values at `0` and `π` are `φ (g gᵀ)` and `‖ξ‖ ^ 2`.
So `φ` is constant, and `U m ξ = ξ`.

## Main results

* `CftAnyons.apply_eq_of_forall_mobiusRot_apply_eq`: the invariance.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixGroups
open scoped Matrix.SpecialLinearGroup

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

/-! ### Matrices -/

/-- The matrix of the rotation through `θ`. -/
private noncomputable def rotSL (θ : ℝ) : SL :=
  ⟨!![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)], by
    rw [Matrix.det_fin_two_of]
    linear_combination Real.sin_sq_add_cos_sq (θ / 2)⟩

private theorem coe_rotSL (θ : ℝ) : (rotSL θ : PSL) = mobiusRot θ := by
  obtain ⟨g, hg, hm⟩ := mobiusRot_matrix θ
  rw [← hg]
  exact congrArg _ (Subtype.ext hm.symm)

private theorem transpose_mul (m m' : SL) : (m * m').transpose = m'.transpose * m.transpose :=
  Subtype.ext (Matrix.transpose_mul _ _)

private theorem transpose_rotSL (θ : ℝ) : (rotSL θ).transpose = rotSL (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotSL, Matrix.SpecialLinearGroup.transpose, neg_div]

private theorem rotSL_mul_neg (θ : ℝ) : rotSL θ * rotSL (-θ) = 1 := by
  have h := Real.sin_sq_add_cos_sq (θ / 2)
  apply Subtype.ext
  change (rotSL θ).1 * (rotSL (-θ)).1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotSL, Matrix.mul_apply, Fin.sum_univ_two, neg_div] <;> linarith

/-- Conjugation of the quarter turn of the plane, `R(π)`, by `g` and its transpose. -/
private theorem mul_rotSL_pi_mul_transpose (g : SL) :
    g * rotSL Real.pi * g.transpose = rotSL Real.pi := by
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  apply Subtype.ext
  change g.1 * (rotSL Real.pi).1 * g.1ᵀ = (rotSL Real.pi).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotSL, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Every real matrix of determinant one is a matrix `g gᵀ` times a rotation. -/
private theorem exists_eq_mul_transpose_mul_rotSL (m : SL) :
    ∃ (g : SL) (θ : ℝ), m = g * g.transpose * rotSL θ := by
  obtain ⟨a, b, c, d, hd, rfl⟩ : ∃ (a b c d : ℝ) (h : a * d - b * c = 1),
      m = ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of, h]⟩ :=
    ⟨m 0 0, m 0 1, m 1 0, m 1 1, by rw [← Matrix.det_fin_two, m.det_coe],
      Subtype.ext (Matrix.eta_fin_two _)⟩
  let z : ℂ := ⟨a + d, b - c⟩
  have hz2 : ‖z‖ ^ 2 = (a + d) ^ 2 + (b - c) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  have hr : 0 < ‖z‖ := by
    refine (norm_nonneg z).lt_of_ne' fun h ↦ ?_
    rw [h] at hz2
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hcos : Real.cos (2 * z.arg / 2) = (a + d) / ‖z‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.cos_arg (norm_pos_iff.mp hr)]
  have hsin : Real.sin (2 * z.arg / 2) = (b - c) / ‖z‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.sin_arg]
  generalize ‖z‖ = r at hz2 hr hcos hsin
  have hα : 0 < (a ^ 2 + b ^ 2 + 1) / r := by positivity
  let s := √((a ^ 2 + b ^ 2 + 1) / r)
  have hs : 0 < s := Real.sqrt_pos.mpr hα
  have hs2 : s * s = (a ^ 2 + b ^ 2 + 1) / r := Real.mul_self_sqrt hα.le
  let β := (a * c + b * d) / r
  have hγ : β / s * (β / s) + s⁻¹ * s⁻¹ = (c ^ 2 + d ^ 2 + 1) / r := by
    have : β / s * (β / s) + s⁻¹ * s⁻¹ = (β ^ 2 + 1) / (s * s) := by field_simp
    rw [this, hs2]
    simp only [β]
    field_simp
    rw [hz2]
    linear_combination (1 - (a * d - b * c)) * hd
  have hβ : s * (β / s) = β := mul_div_cancel₀ _ hs.ne'
  refine ⟨⟨!![s, 0; β / s, s⁻¹], by simp [hs.ne']⟩, 2 * z.arg, ?_⟩
  have hp : !![s, 0; β / s, s⁻¹] * !![s, 0; β / s, s⁻¹]ᵀ =
      !![(a ^ 2 + b ^ 2 + 1) / r, β; β, (c ^ 2 + d ^ 2 + 1) / r] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hs2, hβ, mul_comm _ s, hγ]
  apply Subtype.ext
  change !![a, b; c, d] = !![s, 0; β / s, s⁻¹] * !![s, 0; β / s, s⁻¹]ᵀ * (rotSL (2 * z.arg)).1
  have hρ : (rotSL (2 * z.arg)).1 =
      !![(a + d) / r, (b - c) / r; -((b - c) / r), (a + d) / r] := by
    rw [← hcos, ← hsin]; rfl
  rw [hp, hρ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, β] <;> field_simp <;> rw [hz2]
  · linear_combination (a + d) * hd
  · linear_combination (b - c) * hd
  · linear_combination (c - b) * hd
  · linear_combination (a + d) * hd

/-! ### The matrix coefficient -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : PSL →* unitary (H →L[ℂ] H)} {ξ : H}

private theorem apply_mul (g h : PSL) (ζ : H) :
    (U (g * h) : H →L[ℂ] H) ζ = (U g : H →L[ℂ] H) ((U h : H →L[ℂ] H) ζ) := by
  rw [map_mul]
  rfl

private theorem inner_rotSL_mul (hξ : ∀ θ : ℝ, (U (mobiusRot θ) : H →L[ℂ] H) ξ = ξ) (θ : ℝ)
    (m : SL) : ⟪ξ, (U (rotSL θ * m : SL) : H →L[ℂ] H) ξ⟫_ℂ = ⟪ξ, (U m : H →L[ℂ] H) ξ⟫_ℂ := by
  have h := ContinuousLinearMap.inner_map_map_of_mem_unitary (U (mobiusRot θ)).2 ξ
    ((U m : H →L[ℂ] H) ξ)
  rwa [hξ, ← apply_mul, ← coe_rotSL] at h

private theorem inner_mul_rotSL (hξ : ∀ θ : ℝ, (U (mobiusRot θ) : H →L[ℂ] H) ξ = ξ) (θ : ℝ)
    (m : SL) : ⟪ξ, (U (m * rotSL θ : SL) : H →L[ℂ] H) ξ⟫_ℂ = ⟪ξ, (U m : H →L[ℂ] H) ξ⟫_ℂ := by
  rw [QuotientGroup.mk_mul, apply_mul, coe_rotSL, hξ]

/-- The coefficient takes the same value at a matrix and its transpose. -/
private theorem inner_transpose (hξ : ∀ θ : ℝ, (U (mobiusRot θ) : H →L[ℂ] H) ξ = ξ) (m : SL) :
    ⟪ξ, (U m.transpose : H →L[ℂ] H) ξ⟫_ℂ = ⟪ξ, (U m : H →L[ℂ] H) ξ⟫_ℂ := by
  obtain ⟨g, θ, rfl⟩ := exists_eq_mul_transpose_mul_rotSL m
  rw [inner_mul_rotSL hξ, transpose_mul, transpose_mul, transpose_rotSL, inner_rotSL_mul hξ]
  rfl

/-- The coefficient at `g gᵀ` is `⟪ξ, ξ⟫`. -/
private theorem inner_mul_transpose (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ)
    (hU : HasPositiveRotationEnergy U) (hξ : ∀ θ : ℝ, (U (mobiusRot θ) : H →L[ℂ] H) ξ = ξ)
    (g : SL) : ⟪ξ, (U (g * g.transpose : SL) : H →L[ℂ] H) ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
  let f : ℝ → ℂ := fun θ ↦ ⟪ξ, (U (g * rotSL θ * g.transpose : SL) : H →L[ℂ] H) ξ⟫_ℂ
  have hf (θ : ℝ) : f θ = ⟪star (U g : H →L[ℂ] H) ξ,
      (U (mobiusRot θ) : H →L[ℂ] H) ((U g.transpose : H →L[ℂ] H) ξ)⟫_ℂ := by
    simp only [f]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, ← apply_mul,
      ← apply_mul, ← coe_rotSL]
    rfl
  have hper : Function.Periodic f (2 * Real.pi) := fun θ ↦ by rw [hf, hf, mobiusRot_periodic θ]
  have hcont : Continuous f := by
    rw [funext hf]
    exact continuous_const.inner ((hc _).comp continuous_mobiusRot)
  have heven (θ : ℝ) : f (-θ) = f θ := by
    simp only [f]
    rw [← inner_transpose hξ (g * rotSL θ * g.transpose), transpose_mul, transpose_mul,
      transpose_rotSL, ← mul_assoc]
    rfl
  have hneg {n : ℤ} (hn : n < 0) :
      ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) * f θ = 0 := by
    simp_rw [hf]
    exact integral_inner_mobiusRot_eq_zero hc hU hn _ _
  have hconst := hper.eq_of_integral_exp_mul_eq_zero hcont (fun n hn ↦ by
    rcases hn.lt_or_gt with hn | hn
    · exact hneg hn
    · rw [← hneg (neg_lt_zero.mpr hn), ← sub_zero (2 * Real.pi), ← sub_self (2 * Real.pi),
        ← intervalIntegral.integral_comp_sub_left _ (2 * Real.pi)]
      simp only [sub_self, sub_zero]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have h1 : f (2 * Real.pi - θ) = f θ := by rw [sub_eq_neg_add, hper, heven]
      simp only [h1]
      congr 1
      exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨-n, by push_cast; ring⟩) 0 Real.pi
  have h0 : rotSL 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotSL]
  simp only [f] at hconst
  rwa [h0, mul_one, mul_rotSL_pi_mul_transpose, coe_rotSL, hξ] at hconst

/-- Let `U` be a strongly continuous unitary representation of the Möbius group with positive
rotation energy. A vector fixed by the rotations is fixed by the whole group.
`module: rotation-invariant-vector.main` -/
theorem apply_eq_of_forall_mobiusRot_apply_eq
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    {ξ : H} (hξ : ∀ θ : ℝ, (U (mobiusRot θ) : H →L[ℂ] H) ξ = ξ) (g : PSL) :
    (U g : H →L[ℂ] H) ξ = ξ := by
  induction g using QuotientGroup.induction_on with
  | H m =>
    have h : ⟪ξ, (U (m : PSL) : H →L[ℂ] H) ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
      obtain ⟨g, θ, rfl⟩ := exists_eq_mul_transpose_mul_rotSL m
      rw [inner_mul_rotSL hξ, inner_mul_transpose hc hU hξ]
    have h2 := ContinuousLinearMap.inner_map_map_of_mem_unitary (U (m : PSL)).2 ξ ξ
    refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ).mp ?_)
    rw [inner_sub_sub_self, h2, h,
      ← inner_conj_symm ((U (m : PSL) : H →L[ℂ] H) ξ) ξ, h, inner_conj_symm]
    ring

end CftAnyons
