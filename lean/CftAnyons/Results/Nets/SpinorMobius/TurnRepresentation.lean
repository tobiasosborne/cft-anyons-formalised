/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CayleyDisc
public import CftAnyons.Defs.UltralocalNet
public import Mathlib.Analysis.Fourier.AddCircle
import CftAnyons.ForMathlib.FourierNonnegCoeff
import CftAnyons.ForMathlib.LpWeightedCompContinuity
import CftAnyons.ForMathlib.UnitDiscMobiusLift
import CftAnyons.ForMathlib.WeightedChangeOfVariables

/-!
# `SL(2, ℝ)` acts by unitaries on the functions of the turn, with weight one half

An antiperiodic function on the line is an odd function on the unit circle of `ℝ²`. Extended to
`ℝ² ∖ 0` with degree `-1` it is acted on by `SL(2, ℝ)`. On the periodic functions of the turn with
`z = exp (2 π i t)` this is `(U g f) z = (conj β z + conj α)⁻¹ f ((α z + β) / (conj β z + conj α))`,
where `α = (a + d + i (b - c)) / 2` and `β = (d - a + i (b + c)) / 2` for the entries `a, b, c, d`
of `g⁻¹`. This is a strongly continuous unitary representation. It preserves the functions `f` for
which `exp (π i t) * f t` is real, and the functions without negative frequencies, because
`|β| < |α|`.

In the proof `turnMap g` is the action of `g` on the turn and `denom g` is the denominator, both for
the matrix `g` itself. The pullback along `g` is the inverse of the unitary of `g`.
-/

@[expose] public section

open AddCircle MeasureTheory Matrix Topology
open scoped ComplexConjugate

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

/-! ### The action on the turn and its denominator -/

/-- The turns are homeomorphic to the points of the circle. -/
private noncomputable def turnHomeo : AddCircle (1 : ℝ) ≃ₜ OnePoint ℝ :=
  (homeomorphCircle one_ne_zero).trans netCayley.symm

private theorem lift_eq_turnHomeo (t : AddCircle (1 : ℝ)) :
    circleTurnPoint_periodic.lift t = turnHomeo t := by
  induction t using QuotientAddGroup.induction_on with | _ t
  change netCayley.symm (Circle.exp (2 * Real.pi * t)) = netCayley.symm (homeomorphCircle _ _)
  rw [homeomorphCircle_apply, toCircle_apply_mk, div_one]

private theorem netCayley_turnHomeo (t : AddCircle (1 : ℝ)) :
    (netCayley (turnHomeo t) : ℂ) = fourier 1 t := by
  rw [turnHomeo, Homeomorph.trans_apply, Homeomorph.apply_symm_apply, homeomorphCircle_apply,
    fourier_one]

/-- The action of `g` on the turn. -/
private noncomputable def turnMap (g : SL) (t : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  turnHomeo.symm ((g : PSL) • turnHomeo t)

private theorem turnHomeo_turnMap (g : SL) (t : AddCircle (1 : ℝ)) :
    turnHomeo (turnMap g t) = (g : PSL) • turnHomeo t :=
  turnHomeo.apply_symm_apply _

private theorem turnMap_one (t : AddCircle (1 : ℝ)) : turnMap 1 t = t := by
  apply turnHomeo.injective
  rw [turnHomeo_turnMap]
  exact one_smul PSL _

private theorem turnMap_mul (g h : SL) (t : AddCircle (1 : ℝ)) :
    turnMap (g * h) t = turnMap g (turnMap h t) := by
  apply turnHomeo.injective
  simp only [turnHomeo_turnMap]
  exact mul_smul (g : PSL) (h : PSL) _

private theorem continuous_turnMap :
    Continuous fun p : SL × AddCircle (1 : ℝ) ↦ turnMap p.1 p.2 :=
  turnHomeo.symm.continuous.comp
    ((QuotientGroup.continuous_mk.comp continuous_fst).smul
      (turnHomeo.continuous.comp continuous_snd))

/-- The denominator of the action of `g` on the turn. -/
private noncomputable def denom (g : SL) (t : AddCircle (1 : ℝ)) : ℂ :=
  conj (cayleyA g) + conj (cayleyB g) * fourier 1 t

private theorem fourier_turnMap_mul_denom (g : SL) (t : AddCircle (1 : ℝ)) :
    fourier 1 (turnMap g t) * denom g t = cayleyA g * fourier 1 t + cayleyB g := by
  rw [denom, ← netCayley_turnHomeo, ← netCayley_turnHomeo, turnHomeo_turnMap, netCayley_smul_mul]

private theorem denom_ne_zero (g : SL) (t : AddCircle (1 : ℝ)) : denom g t ≠ 0 := fun h ↦ by
  have h₁ := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_mul, RCLike.norm_conj, RCLike.norm_conj, fourier_one, Circle.norm_coe,
    mul_one] at h₁
  exact (norm_cayleyB_lt g).ne' h₁

private theorem denom_mul (g h : SL) (t : AddCircle (1 : ℝ)) :
    denom (g * h) t = denom g (turnMap h t) * denom h t := by
  rw [denom, denom, add_mul, mul_assoc (conj (cayleyB g)), fourier_turnMap_mul_denom, cayleyA_mul,
    cayleyB_mul, denom]
  simp only [map_add, map_mul, Complex.conj_conj]
  ring

private theorem denom_one (t : AddCircle (1 : ℝ)) : denom 1 t = 1 := by
  have h₁ : cayleyA 1 = 1 := by apply Complex.ext <;> simp [cayleyA]
  have h₂ : cayleyB 1 = 0 := by apply Complex.ext <;> simp [cayleyB]
  rw [denom, h₁, h₂, map_one, map_zero, zero_mul, add_zero]

private theorem cayleyA_neg_one : cayleyA (-1) = -1 := by
  apply Complex.ext <;> simp [cayleyA]

private theorem cayleyB_neg_one : cayleyB (-1) = 0 := by
  apply Complex.ext <;> simp [cayleyB]

private theorem denom_neg_one (t : AddCircle (1 : ℝ)) : denom (-1) t = -1 := by
  rw [denom, cayleyA_neg_one, cayleyB_neg_one, map_neg, map_one, map_zero, zero_mul, add_zero]

private theorem turnMap_neg_one (t : AddCircle (1 : ℝ)) : turnMap (-1) t = t := by
  refine injective_toCircle one_ne_zero (Circle.ext ?_)
  have h := fourier_turnMap_mul_denom (-1) t
  rw [denom_neg_one, cayleyA_neg_one, cayleyB_neg_one, neg_one_mul, mul_neg_one, add_zero,
    neg_inj] at h
  rwa [← fourier_one, ← fourier_one]

private theorem continuous_denom :
    Continuous fun p : SL × AddCircle (1 : ℝ) ↦ denom p.1 p.2 :=
  (Complex.continuous_conj.comp (continuous_cayleyA.comp continuous_fst)).add
    ((Complex.continuous_conj.comp (continuous_cayleyB.comp continuous_fst)).mul
      ((fourier 1).continuous.comp continuous_snd))

private theorem continuous_denom_inv :
    Continuous fun p : SL × AddCircle (1 : ℝ) ↦ (denom p.1 p.2)⁻¹ :=
  continuous_denom.inv₀ fun p ↦ denom_ne_zero p.1 p.2

/-- The action on the turn has a differentiable lift to the line. -/
private theorem exists_lift (g : SL) : ∃ φ : ℝ → ℝ, (∀ t, φ (t + 1) = φ t + 1) ∧
    (∀ t : ℝ, HasDerivAt φ (‖(denom g t)⁻¹‖ ^ 2) t) ∧ ∀ t : ℝ, turnMap g t = φ t := by
  obtain ⟨φ, h₁, h₂⟩ := Complex.exists_hasDerivAt_lift_mobius (norm_sq_cayleyA_sub g)
  have hz (t : ℝ) : fourier 1 (t : AddCircle (1 : ℝ)) = (Circle.exp (2 * Real.pi * t) : ℂ) := by
    rw [fourier_one, toCircle_apply_mk, div_one]
  refine ⟨φ, h₁, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [norm_inv, inv_pow, denom, add_comm, hz]
    exact (h₂ t).1
  · refine injective_toCircle one_ne_zero (Circle.ext ?_)
    rw [← fourier_one, ← fourier_one, hz (φ t)]
    refine mul_right_cancel₀ (denom_ne_zero g t) ?_
    rw [fourier_turnMap_mul_denom, denom, add_comm (conj _), hz, (h₂ t).2]

/-! ### The representation on the functions of the turn -/

private theorem quasiMeasurePreserving_turnMap (g : SL) : QuasiMeasurePreserving (turnMap g) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_lift g
  exact quasiMeasurePreserving_of_lift h₂ h₁
    (fun t ↦ pow_pos (norm_pos_iff.mpr (inv_ne_zero (denom_ne_zero g t))) 2) h₃

private theorem lintegral_denom (g : SL) (F : AddCircle (1 : ℝ) → ENNReal) :
    ∫⁻ t, ‖(denom g t)⁻¹‖ₑ ^ 2 * F (turnMap g t) = ∫⁻ t, F t := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_lift g
  refine lintegral_enorm_sq_mul_comp (strictMono_of_deriv_pos fun t ↦ ?_) h₂ h₁ h₃ (fun _ ↦ rfl) F
  rw [(h₂ t).deriv]
  exact pow_pos (norm_pos_iff.mpr (inv_ne_zero (denom_ne_zero g t))) 2

/-- The isometry `f ↦ (denom g)⁻¹ (f ∘ g)`, which is the inverse of the unitary of `g`. -/
private noncomputable def pullback (g : SL) : TurnL2 →ₗᵢ[ℂ] TurnL2 :=
  Lp.weightedComp (quasiMeasurePreserving_turnMap g)
    (continuous_denom_inv.comp (.prodMk_right g)).aestronglyMeasurable fun F _ ↦ lintegral_denom g F

private theorem coeFn_pullback (g : SL) (f : TurnL2) :
    pullback g f =ᵐ[volume] fun t ↦ (denom g t)⁻¹ * f (turnMap g t) :=
  Lp.coeFn_weightedComp _ _ _ f

private theorem pullback_one (f : TurnL2) : pullback 1 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_pullback 1 f] with t h
  rw [h, turnMap_one, denom_one, inv_one, one_mul]

private theorem pullback_neg_one (f : TurnL2) : pullback (-1) f = -f := by
  apply Lp.ext
  filter_upwards [coeFn_pullback (-1) f, Lp.coeFn_neg f] with t h₁ h₂
  rw [h₁, h₂, turnMap_neg_one, denom_neg_one, inv_neg_one, neg_one_mul, Pi.neg_apply]

private theorem pullback_mul (g h : SL) (f : TurnL2) :
    pullback (g * h) f = pullback h (pullback g f) := by
  apply Lp.ext
  filter_upwards [coeFn_pullback (g * h) f, coeFn_pullback h (pullback g f),
    (quasiMeasurePreserving_turnMap h).ae (coeFn_pullback g f)] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, denom_mul, turnMap_mul, mul_inv, mul_assoc, mul_left_comm]

/-- The representation of `SL(2, ℝ)` on the functions of the turn. -/
private noncomputable def turnRep : SL →* (TurnL2 ≃ₗᵢ[ℂ] TurnL2) where
  toFun g :=
    { pullback g⁻¹ with
      invFun := pullback g
      left_inv := fun f ↦ by
        change pullback g (pullback g⁻¹ f) = f
        rw [← pullback_mul, inv_mul_cancel, pullback_one]
      right_inv := fun f ↦ by
        change pullback g⁻¹ (pullback g f) = f
        rw [← pullback_mul, mul_inv_cancel, pullback_one] }
  map_one' := by
    ext1 f
    change pullback 1⁻¹ f = f
    rw [inv_one, pullback_one]
  map_mul' g h := by
    ext1 f
    change pullback (g * h)⁻¹ f = pullback g⁻¹ (pullback h⁻¹ f)
    rw [_root_.mul_inv_rev, pullback_mul]

private theorem turnRep_apply (g : SL) (f : TurnL2) : turnRep g f = pullback g⁻¹ f := rfl

private theorem continuous_turnRep (f : TurnL2) : Continuous fun g ↦ turnRep g f :=
  (Lp.continuous_weightedComp_apply quasiMeasurePreserving_turnMap _
    (fun g F _ ↦ lintegral_denom g F) continuous_turnMap continuous_denom_inv f).comp continuous_inv

/-! ### Reality and the functions without negative frequencies -/

/-- The pullback preserves the reality condition of the one-particle vectors. -/
private theorem conj_pullback (g : SL) {f : TurnL2}
    (hf : ∀ᵐ t, conj (f t) = fourier (1 : ℤ) t * f t) :
    ∀ᵐ t, conj (pullback g f t) = fourier (1 : ℤ) t * pullback g f t := by
  filter_upwards [coeFn_pullback g f, (quasiMeasurePreserving_turnMap g).ae hf] with t h₁ h₂
  have h₃ : fourier 1 (turnMap g t) * denom g t = fourier 1 t * conj (denom g t) := by
    rw [fourier_turnMap_mul_denom, denom, map_add, map_mul, Complex.conj_conj, Complex.conj_conj,
      mul_add, mul_left_comm, Complex.mul_conj', fourier_one, Circle.norm_coe]
    simp [mul_comm]
  have h₄ := denom_ne_zero g t
  have h₅ : conj (denom g t) ≠ 0 := (map_ne_zero _).mpr h₄
  rw [h₁, map_mul, map_inv₀, h₂]
  field_simp
  rw [mul_right_comm, h₃]
  ring

/-- The pullback preserves the functions without negative frequencies. -/
private theorem fourierCoeff_pullback_eq_zero (g : SL) {f : TurnL2}
    (hf : ∀ k < 0, fourierCoeff f k = 0) {k : ℤ} (hk : k < 0) :
    fourierCoeff (pullback g f) k = 0 := by
  refine fourierCoeff_clm_apply_eq_zero (pullback g).toContinuousLinearMap (fun n e he ↦ ?_) hf
  have h : pullback g e =ᵐ[volume] fun t ↦ (denom g t)⁻¹ * fourier 1 (turnMap g t) ^ n := by
    filter_upwards [coeFn_pullback g e, (quasiMeasurePreserving_turnMap g).ae he] with t h₁ h₂
    rw [h₁, h₂, fourier_apply, natCast_zsmul, toCircle_nsmul, Circle.coe_pow, fourier_one]
  refine (fourierCoeff_congr_volume_ae h k).trans ?_
  refine fourierCoeff_inv_add_mul_fourier_one_mul_pow (c := cayleyB g) (d := cayleyA g) ?_
    ((fourier 1).continuous.comp (continuous_turnMap.comp (.prodMk_right g))) (fun t ↦ ?_) n hk
  · simpa only [RCLike.norm_conj] using norm_cayleyB_lt g
  · exact (fourier_turnMap_mul_denom g t).trans (add_comm _ _)

/-! ### Localisation and rotations -/

/-- The unitary of `g` moves the supports as `g` moves the points of the circle. -/
private theorem pullback_inv_ae_eq_zero (g : SL) {S : Set (OnePoint ℝ)} {f : TurnL2}
    (hf : ∀ᵐ t, circleTurnPoint_periodic.lift t ∉ S → f t = 0) :
    ∀ᵐ t, circleTurnPoint_periodic.lift t ∉ (fun p ↦ (g : PSL) • p) '' S →
      pullback g⁻¹ f t = 0 := by
  simp only [lift_eq_turnHomeo] at hf ⊢
  filter_upwards [coeFn_pullback g⁻¹ f, (quasiMeasurePreserving_turnMap g⁻¹).ae hf] with t h₁ h₂ ht
  rw [h₁, h₂ fun hS ↦ ht ⟨_, hS, ?_⟩, mul_zero]
  change (g : PSL) • turnHomeo (turnMap g⁻¹ t) = _
  rw [turnHomeo_turnMap]
  exact smul_inv_smul (g : PSL) _

/-- The unitaries of the rotations multiply the Fourier coefficients by phases. -/
private theorem fourierCoeff_pullback_inv_rotation {θ : ℝ} {g : SL}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)])
    (f : TurnL2) (k : ℤ) :
    fourierCoeff (pullback g⁻¹ f) k =
      Complex.exp (-((k + 1 / 2) * θ * Complex.I)) * fourierCoeff f k := by
  have hA : cayleyA g⁻¹ = Complex.exp ((-(θ / 2) : ℝ) * Complex.I) := by
    apply Complex.ext <;> simp [cayleyA, adjugate_fin_two, hg, Complex.exp_re, Complex.exp_im]
    ring
  have hB : cayleyB g⁻¹ = 0 := by
    apply Complex.ext <;> simp [cayleyB, adjugate_fin_two, hg]
  have hd (t : AddCircle (1 : ℝ)) : denom g⁻¹ t = Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
    rw [denom, hA, hB, map_zero, zero_mul, add_zero, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul_neg]
  have hm (t : AddCircle (1 : ℝ)) :
      turnMap g⁻¹ t = ((-(θ / (2 * Real.pi)) : ℝ) : AddCircle (1 : ℝ)) + t := by
    refine injective_toCircle one_ne_zero (Circle.ext ?_)
    have h := fourier_turnMap_mul_denom g⁻¹ t
    rw [hd, hA, hB, add_zero, fourier_one, fourier_one] at h
    refine mul_right_cancel₀ (Complex.exp_ne_zero _) (h.trans ?_)
    rw [toCircle_add, toCircle_apply_mk, Circle.coe_mul, Circle.coe_exp, mul_right_comm,
      ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  have h := coeFn_pullback g⁻¹ f
  simp only [hd, hm] at h
  rw [fourierCoeff_congr_volume_ae h, fourierCoeff.const_mul, fourierCoeff_comp_add_left,
    ← mul_assoc, fourier_coe_apply, ← Complex.exp_neg, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- The unitary of `g` on the function `z ^ k` of the turn, with `z = exp (2 π i t)`. -/
private theorem pullback_inv_fourier_ae_eq (g : SL) {k : ℤ} {e : TurnL2}
    (he : ∀ᵐ t, e t = fourier k t) :
    ∀ᵐ t, pullback g⁻¹ e t = (conj (cayleyB g⁻¹) * fourier 1 t + conj (cayleyA g⁻¹))⁻¹ *
      ((cayleyA g⁻¹ * fourier 1 t + cayleyB g⁻¹) /
        (conj (cayleyB g⁻¹) * fourier 1 t + conj (cayleyA g⁻¹))) ^ k := by
  filter_upwards [coeFn_pullback g⁻¹ e, (quasiMeasurePreserving_turnMap g⁻¹).ae he] with t h₁ h₂
  rw [h₁, h₂, add_comm (conj _ * _), ← denom, ← fourier_turnMap_mul_denom,
    mul_div_cancel_right₀ _ (denom_ne_zero g⁻¹ t), fourier_apply, toCircle_zsmul, Circle.coe_zpow,
    fourier_one]

/-- `SL(2, ℝ)` acts by unitaries on the functions of the turn, with weight one half. The
representation is strongly continuous and `-1` acts by `-1`. It preserves the functions `f` for
which `exp (π i t) * f t` is real and the functions without negative frequencies. It moves the
supports as the group moves the points of the circle, and the rotations multiply the Fourier
coefficients by phases. The last clause is the action on the functions `exp (2 π i k t)`. This is
the first part of `module: spinor-mobius.exists` and of `module: spinor-mobius.unit_vectors`. -/
theorem exists_monoidHom_turnL2 : ∃ U : SL →* (TurnL2 ≃ₗᵢ[ℂ] TurnL2),
    (∀ f, U (-1) f = -f) ∧ (∀ f, Continuous fun g ↦ U g f) ∧
    (∀ (g : SL) (f : TurnL2), (∀ᵐ t, conj (f t) = fourier (1 : ℤ) t * f t) →
      ∀ᵐ t, conj (U g f t) = fourier (1 : ℤ) t * U g f t) ∧
    (∀ (g : SL) (f : TurnL2), (∀ k < 0, fourierCoeff f k = 0) →
      ∀ k < 0, fourierCoeff (U g f) k = 0) ∧
    (∀ (g : SL) (S : Set (OnePoint ℝ)) (f : TurnL2),
      (∀ᵐ t, circleTurnPoint_periodic.lift t ∉ S → f t = 0) →
        ∀ᵐ t, circleTurnPoint_periodic.lift t ∉ (fun p ↦ (g : PSL) • p) '' S → U g f t = 0) ∧
    (∀ (θ : ℝ) (g : SL), (g : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)] →
      ∀ (f : TurnL2) (k : ℤ), fourierCoeff (U g f) k =
        Complex.exp (-((k + 1 / 2) * θ * Complex.I)) * fourierCoeff f k) ∧
    ∀ (g : SL) (α β : ℂ), α = ⟨(g⁻¹ 0 0 + g⁻¹ 1 1) / 2, (g⁻¹ 0 1 - g⁻¹ 1 0) / 2⟩ →
      β = ⟨(g⁻¹ 1 1 - g⁻¹ 0 0) / 2, (g⁻¹ 0 1 + g⁻¹ 1 0) / 2⟩ → ∀ (k : ℤ) (e : TurnL2),
      (∀ᵐ t, e t = fourier k t) → ∀ᵐ t, U g e t = (conj β * fourier 1 t + conj α)⁻¹ *
        ((α * fourier 1 t + β) / (conj β * fourier 1 t + conj α)) ^ k := by
  refine ⟨turnRep, fun f ↦ ?_, continuous_turnRep, fun g _ ↦ conj_pullback g⁻¹,
    fun g _ hf _ ↦ fourierCoeff_pullback_eq_zero g⁻¹ hf, fun g _ _ ↦ pullback_inv_ae_eq_zero g,
    fun _ _ hg ↦ fourierCoeff_pullback_inv_rotation hg, ?_⟩
  swap
  · rintro g _ _ rfl rfl k e he
    exact pullback_inv_fourier_ae_eq g he
  rw [turnRep_apply, inv_neg_one, pullback_neg_one]

end CftAnyons
