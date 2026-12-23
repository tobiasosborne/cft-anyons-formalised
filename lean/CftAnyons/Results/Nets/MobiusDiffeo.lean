/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
import CftAnyons.ForMathlib.UnitDiscMobiusLift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Möbius maps are smooth diffeomorphisms of the circle

In the Cayley coordinate `w` of the circle a Möbius map acts by
`w ↦ (α w + β) / (conj β w + conj α)` with `|α|² - |β|² = 1`. For the matrix with the rows `(a, b)`
and `(c, d)`, `α = (a + d + i (b - c)) / 2` and `β = (d - a + i (b + c)) / 2`. Such a map has a lift
in turns whose derivative is `|conj β w + conj α|⁻²`. This is smooth and positive, so the lift is
that of a smooth diffeomorphism.

`module: mobius-diffeo`
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate ContDiff

namespace CftAnyons

/-- **The Möbius action in the Cayley coordinate** is a fractional linear map that preserves the
unit circle. `module: mobius-diffeo.cayley` -/
theorem exists_netCayley_mobius_smul (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) :
    ∃ α β : ℂ, ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 ∧ ∀ p : OnePoint ℝ,
      (netCayley (m • p) : ℂ) * (conj β * netCayley p + conj α) = α * netCayley p + β := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective m
  let α : ℂ := ⟨(g 0 0 + g 1 1) / 2, (g 0 1 - g 1 0) / 2⟩
  let β : ℂ := ⟨(g 1 1 - g 0 0) / 2, (g 0 1 + g 1 0) / 2⟩
  refine ⟨α, β, ?_, fun p ↦ ?_⟩
  · have h := g.det_coe
    rw [det_fin_two] at h
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    linear_combination h
  -- the point `p` in homogeneous coordinates
  obtain ⟨v, hv, rfl⟩ : ∃ (v : Fin 2 → ℝ) (hv : v ≠ 0),
      (OnePoint.equivProjectivization ℝ).symm (Projectivization.mk ℝ v hv) = p :=
    ⟨_, (OnePoint.equivProjectivization ℝ p).rep_ne_zero, by
      rw [Projectivization.mk_rep, Equiv.symm_apply_apply]⟩
  have hne {u : Fin 2 → ℝ} (hu : u ≠ 0) : Complex.mk (u 1) (-u 0) ≠ 0 := by
    refine fun h ↦ hu (funext fun i ↦ ?_)
    fin_cases i
    · simpa using congrArg Complex.im h
    · simpa using congrArg Complex.re h
  have h₁ : Complex.mk ((g • v) 1) ((g • v) 0) =
      α * Complex.mk (v 1) (v 0) + β * Complex.mk (v 1) (-v 0) := by
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_fin_two]
    apply Complex.ext <;> simp [α, β] <;> ring
  have h₂ : Complex.mk ((g • v) 1) (-(g • v) 0) =
      conj β * Complex.mk (v 1) (v 0) + conj α * Complex.mk (v 1) (-v 0) := by
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_fin_two]
    apply Complex.ext <;> simp [α, β] <;> ring
  have h₃ := hne ((smul_ne_zero_iff_ne g).mpr hv)
  have h₄ := hne hv
  rw [mobius_mk_smul g, Equiv.apply_symm_apply, Projectivization.smul_mk, netCayley_projective_mk,
    netCayley_projective_mk, h₁]
  rw [h₂] at h₃ ⊢
  generalize Complex.mk (v 1) (v 0) = w, Complex.mk (v 1) (-v 0) = w' at h₃ h₄ ⊢
  field_simp
  exact mul_div_cancel_right₀ _ (by simpa only [mul_comm] using h₃)

/-- **A Möbius map is a smooth diffeomorphism of the circle.** `module: mobius-diffeo.mem` -/
theorem exists_circleDiffeo_eq_mobius (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) :
    ∃ g : circleDiffeoGroup, ∀ p, g.val p = m • p := by
  obtain ⟨α, β, h, hm⟩ := exists_netCayley_mobius_smul m
  obtain ⟨φ, hadd, hφ⟩ := Complex.exists_hasDerivAt_lift_mobius h
  have hD (t : ℝ) : conj β * Circle.exp (2 * Real.pi * t) + conj α ≠ 0 := fun h₀ ↦ by
    have h₁ := congrArg norm (eq_neg_of_add_eq_zero_left h₀)
    rw [norm_neg, norm_mul, RCLike.norm_conj, RCLike.norm_conj, Circle.norm_coe, mul_one] at h₁
    rw [h₁, sub_self] at h
    exact zero_ne_one h
  have hderiv : deriv φ = fun t ↦ (‖conj β * Circle.exp (2 * Real.pi * t) + conj α‖ ^ 2)⁻¹ :=
    funext fun t ↦ (hφ t).1.deriv
  have hsmooth : ContDiff ℝ ∞ φ := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hφ t).1.differentiableAt, ?_⟩
    rw [hderiv]
    refine ContDiff.inv (ContDiff.norm_sq ℝ ?_) fun t ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hD t))
    simp only [Circle.coe_exp]
    exact (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp).add contDiff_const
  obtain ⟨g, hg⟩ := exists_circleDiffeo_of_deriv_pos hsmooth hadd fun t ↦ by
    rw [hderiv]
    exact inv_pos.mpr (pow_pos (norm_pos_iff.mpr (hD t)) 2)
  refine ⟨g, fun p ↦ ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, circleTurnPoint t = p := circleTurnPoint_surjective p
  have ht (s : ℝ) : netCayley (circleTurnPoint s) = Circle.exp (2 * Real.pi * s) :=
    netCayley.apply_symm_apply _
  rw [hg]
  refine netCayley.injective (Circle.ext (mul_right_cancel₀ (hD t) ?_))
  rw [ht, (hφ t).2, ← ht, hm]

end CftAnyons
