/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The continuous functional calculus on an eigenvector

On a complex Hilbert space of any dimension, `cfc h X` acts on an eigenvector of the normal operator
`X` with eigenvalue `y` as multiplication by `h y`. In finite dimension no continuity is needed, see
`ContinuousLinearMap.cfc_apply_of_apply_eq_smul`.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a continuous function `h` and a normal operator `X`, the operator `cfc h X` acts on an
eigenvector of `X` with eigenvalue `y` as multiplication by `h y`. -/
theorem cfc_apply_of_apply_eq_smul_of_continuous {h : ℂ → ℂ} (hh : Continuous h)
    (X : H →L[ℂ] H) [hX : IsStarNormal X] {y : ℂ} {ζ : H} (hζ : X ζ = y • ζ) :
    cfc h X ζ = h y • ζ := by
  suffices key : ∀ ε : ℝ, 0 < ε → ‖cfc h X ζ - h y • ζ‖ ≤ ε * ‖ζ‖ by
    refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
    refine (key (ε / (‖ζ‖ + 1)) (by positivity)).trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  intro ε hε
  obtain ⟨δ, hδ, hhδ⟩ := Metric.continuousAt_iff.mp hh.continuousAt ε hε
  -- `h z = h y + u z * (z - y) + r z` with `u`, `r` continuous and `‖r‖ ≤ ε`
  let d : ℂ → ℝ := fun z ↦ max ‖z - y‖ δ
  have hd (z : ℂ) : 0 < d z := hδ.trans_le (le_max_right _ _)
  have hdc : Continuous fun z ↦ ((d z : ℂ) ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun z ↦ by simpa using (hd z).ne'
  let u : ℂ → ℂ := fun z ↦ (h z - h y) * starRingEnd ℂ (z - y) * ((d z : ℂ) ^ 2)⁻¹
  let r : ℂ → ℂ := fun z ↦ h z - h y - u z * (z - y)
  have hu : Continuous u :=
    ((hh.sub continuous_const).mul (Complex.continuous_conj.comp (by fun_prop))).mul hdc
  have hr : Continuous r := by fun_prop
  have hrle (z : ℂ) : ‖r z‖ ≤ ε := by
    have e : r z = (h z - h y) * ((1 - ‖z - y‖ ^ 2 * (d z ^ 2)⁻¹ : ℝ) : ℂ) := by
      have := Complex.conj_mul' (z - y)
      simp only [r, u]
      push_cast
      rw [← this]
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_ge ‖z - y‖ δ with hz | hz
    · have h1 : ‖h z - h y‖ ≤ ε := by
        rw [← dist_eq_norm] at hz ⊢
        exact (hhδ hz).le
      have h2 : ‖z - y‖ ^ 2 * (d z ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        refine div_le_one_of_le₀ ?_ (by positivity)
        gcongr
        exact le_max_left _ _
      have h3 : 0 ≤ ‖z - y‖ ^ 2 * (d z ^ 2)⁻¹ := by positivity
      rw [abs_of_nonneg (sub_nonneg.mpr h2)]
      nlinarith [norm_nonneg (h z - h y)]
    · have hdz : d z = ‖z - y‖ := max_eq_left hz
      have : ‖z - y‖ ^ 2 ≠ 0 := by rw [← hdz]; exact (pow_pos (hd z) 2).ne'
      rw [hdz, mul_inv_cancel₀ this]
      simpa using hε.le
  have hsplit : cfc h X = cfc (fun _ : ℂ ↦ h y) X + cfc u X * (X - cfc (fun _ : ℂ ↦ y) X) +
      cfc r X := by
    conv_rhs => enter [1, 2, 2, 1]; rw [← cfc_id' ℂ X]
    rw [← cfc_sub _ _ X, ← cfc_mul _ _ X hu.continuousOn (by fun_prop),
      ← cfc_add X (fun _ ↦ h y) (fun z ↦ u z * (z - y)) (by fun_prop) (by fun_prop),
      ← cfc_add X (fun z ↦ h y + u z * (z - y)) r (by fun_prop) (by fun_prop)]
    congr 1
    ext z
    simp only [r]
    ring
  have hzero : (X - cfc (fun _ : ℂ ↦ y) X) ζ = 0 := by
    rw [cfc_const y X, sub_apply, hζ, algebraMap_apply, sub_self]
  have hval : cfc h X ζ - h y • ζ = cfc r X ζ := by
    rw [hsplit, cfc_const (h y) X, add_apply, add_apply, mul_apply_eq_comp, hzero, map_zero,
      algebraMap_apply, add_zero, add_sub_cancel_left]
  rw [hval]
  exact (cfc r X).le_of_opNorm_le (norm_cfc_le hε.le fun z _ ↦ hrle z) ζ

end ContinuousLinearMap
