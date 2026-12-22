/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Annihilation and creation part of a real-linear field

A real-linear map `c` from a complex inner product space `h` to the bounded operators on `F` is the
sum of an antilinear part `(c f + i c (i f)) / 2`, the annihilation part, and a complex-linear part
`(c f - i c (i f)) / 2`, the creation part.

The rules below assume only that the operators `c f` are self-adjoint with `c f ^ 2 = ‖f‖ ^ 2`, as
hypotheses `hsa` and `hsq`. So they hold for the field of a Fock representation, and also for
`c ∘ₗ R` with a real-linear isometry `R`, where no vacuum is given.

## Main results

* `CftAnyons.field_anticomm`: `c f c g + c g c f = 2 Re ⟪f, g⟫`.
* `CftAnyons.fieldAnnihilation_mul_fieldCreation_add`: `a(f) a*(g) + a*(g) a(f) = ⟪f, g⟫`.
* `CftAnyons.adjoint_fieldAnnihilation`: `a*(f)` is the adjoint of `a(f)`.
* `CftAnyons.norm_fieldAnnihilation_le`, `CftAnyons.norm_fieldCreation_le`: norm bounds.
-/

@[expose] public section

open Complex ContinuousLinearMap

namespace CftAnyons

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The annihilation part `(c f + i c (i f)) / 2` of a real-linear field `c`. For a Fock
representation it is the annihilation operator of `f`. `db: field-annihilation` -/
noncomputable def fieldAnnihilation (c : h →ₗ[ℝ] (F →L[ℂ] F)) (f : h) : F →L[ℂ] F :=
  (2⁻¹ : ℂ) • (c f + Complex.I • c (Complex.I • f))

/-- The creation part `(c f - i c (i f)) / 2` of a real-linear field `c`. For a Fock representation
it is the creation operator of `f`. `db: field-creation` -/
noncomputable def fieldCreation (c : h →ₗ[ℝ] (F →L[ℂ] F)) (f : h) : F →L[ℂ] F :=
  (2⁻¹ : ℂ) • (c f - Complex.I • c (Complex.I • f))

/-! ### Linearity -/

section linear

variable (c : h →ₗ[ℝ] (F →L[ℂ] F))

private theorem field_I_smul_I_smul (f : h) : c (I • I • f) = -c f := by
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg]

private theorem smul_eq_re_add_im {E : Type*} [AddCommGroup E] [Module ℂ E] (z : ℂ) (x : E) :
    z • x = z.re • x + z.im • I • x := by
  conv_lhs => rw [← re_add_im z]
  rw [add_smul, mul_smul, coe_smul, coe_smul]

/-- The field is the sum of its annihilation and its creation part. `db: field-creation` -/
theorem fieldAnnihilation_add_fieldCreation (f : h) :
    fieldAnnihilation c f + fieldCreation c f = c f := by
  rw [fieldAnnihilation, fieldCreation]
  module

/-- The annihilation part is additive. `db: field-annihilation` -/
@[simp]
theorem fieldAnnihilation_add (f g : h) :
    fieldAnnihilation c (f + g) = fieldAnnihilation c f + fieldAnnihilation c g := by
  simp only [fieldAnnihilation, smul_add, map_add]
  abel

/-- The creation part is additive. `db: field-creation` -/
@[simp]
theorem fieldCreation_add (f g : h) :
    fieldCreation c (f + g) = fieldCreation c f + fieldCreation c g := by
  simp only [fieldCreation, smul_add, map_add]
  module

/-- The annihilation part is antilinear. `db: field-annihilation` -/
@[simp]
theorem fieldAnnihilation_smul (z : ℂ) (f : h) :
    fieldAnnihilation c (z • f) = (starRingEnd ℂ) z • fieldAnnihilation c f := by
  have h₁ : c (z • f) = z.re • c f + z.im • c (I • f) := by
    rw [smul_eq_re_add_im z f, map_add, c.map_smul, c.map_smul]
  have h₂ : c (I • z • f) = z.re • c (I • f) - z.im • c f := by
    rw [smul_comm, smul_eq_re_add_im z, map_add, c.map_smul, c.map_smul, field_I_smul_I_smul,
      smul_neg, sub_eq_add_neg]
  have hz : (starRingEnd ℂ) z = z.re - z.im * I := by
    apply Complex.ext <;> simp
  rw [fieldAnnihilation, fieldAnnihilation, h₁, h₂, hz, ← coe_smul, ← coe_smul, ← coe_smul,
    ← coe_smul]
  match_scalars
  · ring
  · linear_combination ((z.im : ℂ) / 2) * I_mul_I

/-- The creation part is complex linear. `db: field-creation` -/
@[simp]
theorem fieldCreation_smul (z : ℂ) (f : h) :
    fieldCreation c (z • f) = z • fieldCreation c f := by
  have h₁ : c (z • f) = z.re • c f + z.im • c (I • f) := by
    rw [smul_eq_re_add_im z f, map_add, c.map_smul, c.map_smul]
  have h₂ : c (I • z • f) = z.re • c (I • f) - z.im • c f := by
    rw [smul_comm, smul_eq_re_add_im z, map_add, c.map_smul, c.map_smul, field_I_smul_I_smul,
      smul_neg, sub_eq_add_neg]
  rw [fieldCreation, fieldCreation, h₁, h₂, ← coe_smul, ← coe_smul, ← coe_smul, ← coe_smul]
  conv_rhs => rw [← re_add_im z]
  match_scalars
  · ring
  · linear_combination ((z.im : ℂ) / 2) * I_mul_I

/-- The annihilation part at `0`. `db: field-annihilation` -/
@[simp]
theorem fieldAnnihilation_zero : fieldAnnihilation c 0 = 0 := by simp [fieldAnnihilation]

/-- The creation part at `0`. `db: field-creation` -/
@[simp]
theorem fieldCreation_zero : fieldCreation c 0 = 0 := by simp [fieldCreation]

/-- The annihilation part is odd. `db: field-annihilation` -/
@[simp]
theorem fieldAnnihilation_neg (f : h) : fieldAnnihilation c (-f) = -fieldAnnihilation c f := by
  simpa using fieldAnnihilation_smul c (-1) f

/-- The creation part is odd. `db: field-creation` -/
@[simp]
theorem fieldCreation_neg (f : h) : fieldCreation c (-f) = -fieldCreation c f := by
  simpa using fieldCreation_smul c (-1) f

end linear

/-! ### Relations -/

section relations

variable {c : h →ₗ[ℝ] (F →L[ℂ] F)}

/-- Polarisation of `c f ^ 2 = ‖f‖ ^ 2`: the anticommutator of two field operators is twice the real
part of the inner product. `db: fock-representation` -/
theorem field_anticomm (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f g : h) :
    c f * c g + c g * c f = ((2 * (inner ℂ f g).re : ℝ) : ℂ) • 1 := by
  have h₁ := hsq (f + g)
  have h₂ : ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + 2 * (inner ℂ f g).re + ‖g‖ ^ 2 := norm_add_sq (𝕜 := ℂ) f g
  rw [map_add, add_mul, mul_add, mul_add, hsq, hsq, h₂, ofReal_add, ofReal_add, add_smul,
    add_smul] at h₁
  refine add_left_cancel (a := ((‖f‖ ^ 2 : ℝ) : ℂ) • (1 : F →L[ℂ] F))
    (add_right_cancel (b := ((‖g‖ ^ 2 : ℝ) : ℂ) • (1 : F →L[ℂ] F)) ?_)
  rw [← h₁]
  abel

private theorem field_anticomm_I (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f g : h) :
    c f * c g + c g * c f = (2 * (inner ℂ f g).re : ℂ) • 1 ∧
    c (I • f) * c (I • g) + c (I • g) * c (I • f) = (2 * (inner ℂ f g).re : ℂ) • 1 ∧
    c f * c (I • g) + c (I • g) * c f = (-2 * (inner ℂ f g).im : ℂ) • 1 ∧
    c (I • f) * c g + c g * c (I • f) = (2 * (inner ℂ f g).im : ℂ) • 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [field_anticomm hsq] <;> congr 1 <;>
    simp [inner_smul_left, inner_smul_right]

/-- Two annihilation parts anticommute. `db: field-annihilation` -/
theorem fieldAnnihilation_anticomm (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f g : h) :
    fieldAnnihilation c f * fieldAnnihilation c g +
      fieldAnnihilation c g * fieldAnnihilation c f = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := field_anticomm_I hsq f g
  have e : fieldAnnihilation c f * fieldAnnihilation c g +
      fieldAnnihilation c g * fieldAnnihilation c f = (4⁻¹ : ℂ) •
        ((c f * c g + c g * c f) + (I * I) • (c (I • f) * c (I • g) + c (I • g) * c (I • f)) +
          I • (c f * c (I • g) + c (I • g) * c f) +
          I • (c (I • f) * c g + c g * c (I • f))) := by
    simp only [fieldAnnihilation, add_mul, mul_add, mul_smul_comm,
      smul_mul_assoc]
    module
  rw [e, h₁, h₂, h₃, h₄, I_mul_I]
  module

/-- Two creation parts anticommute. `db: field-creation` -/
theorem fieldCreation_anticomm (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f g : h) :
    fieldCreation c f * fieldCreation c g + fieldCreation c g * fieldCreation c f = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := field_anticomm_I hsq f g
  have e : fieldCreation c f * fieldCreation c g + fieldCreation c g * fieldCreation c f =
      (4⁻¹ : ℂ) •
        ((c f * c g + c g * c f) + (I * I) • (c (I • f) * c (I • g) + c (I • g) * c (I • f)) -
          I • (c f * c (I • g) + c (I • g) * c f) -
          I • (c (I • f) * c g + c g * c (I • f))) := by
    simp only [fieldCreation, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc]
    module
  rw [e, h₁, h₂, h₃, h₄, I_mul_I]
  module

/-- The anticommutator of an annihilation and a creation part is the inner product.
`db: field-creation` -/
theorem fieldAnnihilation_mul_fieldCreation_add
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f g : h) :
    fieldAnnihilation c f * fieldCreation c g + fieldCreation c g * fieldAnnihilation c f =
      (inner ℂ f g : ℂ) • 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := field_anticomm_I hsq f g
  have e : fieldAnnihilation c f * fieldCreation c g + fieldCreation c g * fieldAnnihilation c f =
      (4⁻¹ : ℂ) •
        ((c f * c g + c g * c f) - (I * I) • (c (I • f) * c (I • g) + c (I • g) * c (I • f)) -
          I • (c f * c (I • g) + c (I • g) * c f) +
          I • (c (I • f) * c g + c g * c (I • f))) := by
    simp only [fieldAnnihilation, fieldCreation, sub_mul, mul_sub, add_mul,
      mul_add, mul_smul_comm, smul_mul_assoc]
    module
  rw [e, h₁, h₂, h₃, h₄, I_mul_I]
  conv_rhs => rw [← re_add_im (inner ℂ f g)]
  module

/-- The square of an annihilation part is zero. `db: field-annihilation` -/
theorem fieldAnnihilation_mul_self (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f : h) :
    fieldAnnihilation c f * fieldAnnihilation c f = 0 := by
  have h₁ := fieldAnnihilation_anticomm hsq f f
  rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h₁

/-- The square of a creation part is zero. `db: field-creation` -/
theorem fieldCreation_mul_self (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f : h) :
    fieldCreation c f * fieldCreation c f = 0 := by
  have h₁ := fieldCreation_anticomm hsq f f
  rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h₁

end relations

/-! ### Adjoints and norms -/

section adjoint

variable [CompleteSpace F] {c : h →ₗ[ℝ] (F →L[ℂ] F)}

/-- The creation part of a field of self-adjoint operators is the adjoint of the annihilation part.
`db: field-creation` -/
theorem adjoint_fieldAnnihilation (hsa : ∀ f, IsSelfAdjoint (c f)) (f : h) :
    adjoint (fieldAnnihilation c f) = fieldCreation c f := by
  rw [← star_eq_adjoint, fieldAnnihilation, fieldCreation, star_smul, star_add, star_smul,
    (hsa _).star_eq, (hsa _).star_eq]
  simp [sub_eq_add_neg]

/-- The annihilation part of a field of self-adjoint operators is the adjoint of the creation part.
`db: field-annihilation` -/
theorem adjoint_fieldCreation (hsa : ∀ f, IsSelfAdjoint (c f)) (f : h) :
    adjoint (fieldCreation c f) = fieldAnnihilation c f := by
  rw [← adjoint_fieldAnnihilation hsa, adjoint_adjoint]

/-- A field operator scales norms by `‖f‖`. `db: fock-representation` -/
theorem norm_field_apply (hsa : ∀ f, IsSelfAdjoint (c f))
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f : h) (x : F) :
    ‖c f x‖ = ‖f‖ * ‖x‖ := by
  have h₁ : (inner ℂ (c f x) (c f x) : ℂ) = inner ℂ x ((c f * c f) x) := by
    rw [mul_apply_eq_comp, ← adjoint_inner_right, (hsa f).adjoint_eq]
  rw [hsq, smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h₁
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  exact ofReal_injective (by simpa [mul_pow] using h₁)

/-- A field operator has norm at most `‖f‖`. `db: fock-representation` -/
theorem norm_field_le (hsa : ∀ f, IsSelfAdjoint (c f))
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f : h) : ‖c f‖ ≤ ‖f‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun x ↦ (norm_field_apply hsa hsq f x).le

/-- The annihilation part at `f` has norm at most `‖f‖`. `db: field-annihilation` -/
theorem norm_fieldAnnihilation_le (hsa : ∀ f, IsSelfAdjoint (c f))
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f : h) :
    ‖fieldAnnihilation c f‖ ≤ ‖f‖ := by
  have h₁ := norm_field_le hsa hsq f
  have h₂ := norm_field_le hsa hsq (I • f)
  have h₃ := norm_add_le (c f) (I • c (I • f))
  rw [norm_smul, norm_I, one_mul] at h₂ h₃
  rw [fieldAnnihilation, norm_smul, norm_inv, RCLike.norm_ofNat]
  linarith

/-- The creation part at `f` has norm at most `‖f‖`. `db: field-creation` -/
theorem norm_fieldCreation_le (hsa : ∀ f, IsSelfAdjoint (c f))
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (f : h) : ‖fieldCreation c f‖ ≤ ‖f‖ := by
  rw [← adjoint_fieldAnnihilation hsa, LinearIsometryEquiv.norm_map]
  exact norm_fieldAnnihilation_le hsa hsq f

/-- A field is norm continuous. `db: fock-representation` -/
theorem continuous_field (hsa : ∀ f, IsSelfAdjoint (c f))
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) : Continuous c :=
  AddMonoidHomClass.continuous_of_bound c 1 fun f ↦ by simpa using norm_field_le hsa hsq f

/-- The annihilation part is norm continuous. `db: field-annihilation` -/
theorem continuous_fieldAnnihilation (hsa : ∀ f, IsSelfAdjoint (c f))
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) : Continuous (fieldAnnihilation c) :=
  AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (fieldAnnihilation c) (fieldAnnihilation_add c)) 1 fun f ↦ by
      simpa using norm_fieldAnnihilation_le hsa hsq f

/-- The creation part is norm continuous. `db: field-creation` -/
theorem continuous_fieldCreation (hsa : ∀ f, IsSelfAdjoint (c f))
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) : Continuous (fieldCreation c) :=
  AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (fieldCreation c) (fieldCreation_add c)) 1 fun f ↦ by
      simpa using norm_fieldCreation_le hsa hsq f

end adjoint

/-- The two hypotheses of the rules pass from a field `c` to `c ∘ₗ R` with a real-linear isometry
`R`. `db: field-annihilation` -/
theorem field_comp_isometry [CompleteSpace F] {h₂ : Type*} [NormedAddCommGroup h₂]
    [InnerProductSpace ℂ h₂] {c : h₂ →ₗ[ℝ] (F →L[ℂ] F)} (hsa : ∀ f, IsSelfAdjoint (c f))
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) (R : h →ₗᵢ[ℝ] h₂) :
    (∀ f, IsSelfAdjoint ((c ∘ₗ R.toLinearMap) f)) ∧
      ∀ f, (c ∘ₗ R.toLinearMap) f * (c ∘ₗ R.toLinearMap) f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1 :=
  ⟨fun f ↦ hsa (R f), fun f ↦ (hsq (R f)).trans (by rw [R.norm_map])⟩

/-! ### Intertwiners -/

section intertwiner

variable {h₂ F₂ : Type*} [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
  [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] {c : h →ₗ[ℝ] (F →L[ℂ] F)}
  {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {u : h →ₗ[ℂ] h₂} {V : F →L[ℂ] F₂}

/-- An operator that intertwines two fields along a complex-linear map intertwines the annihilation
parts. `db: field-annihilation` -/
theorem map_fieldAnnihilation (hV : ∀ f x, V (c f x) = c₂ (u f) (V x)) (f : h) (x : F) :
    V (fieldAnnihilation c f x) = fieldAnnihilation c₂ (u f) (V x) := by
  simp [fieldAnnihilation, hV]

/-- An operator that intertwines two fields along a complex-linear map intertwines the creation
parts. `db: field-creation` -/
theorem map_fieldCreation (hV : ∀ f x, V (c f x) = c₂ (u f) (V x)) (f : h) (x : F) :
    V (fieldCreation c f x) = fieldCreation c₂ (u f) (V x) := by
  simp [fieldCreation, hV]

/-- An operator that intertwines two fields along a complex-linear map `u` maps the word of a list
in the creation parts to the word of its image under `u`. `db: field-creation` -/
theorem map_fieldCreation_word (hV : ∀ f x, V (c f x) = c₂ (u f) (V x)) (l : List h) (x : F) :
    V ((l.map (fieldCreation c)).prod x) = ((l.map u).map (fieldCreation c₂)).prod (V x) := by
  induction l with
  | nil => simp
  | cons g l ih => simpa [map_fieldCreation hV] using congrArg _ ih

end intertwiner

end CftAnyons
