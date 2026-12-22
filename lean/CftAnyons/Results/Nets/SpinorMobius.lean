/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace
import CftAnyons.ForMathlib.FourierNonnegCoeff
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.ForMathlib.LpWeightedCompContinuity
import CftAnyons.ForMathlib.UnitDiscMobiusLift
import CftAnyons.ForMathlib.UnitaryOfRealIsometry
import CftAnyons.ForMathlib.WeightedChangeOfVariables
import CftAnyons.Results.Nets.MajoranaOneParticle

/-!
# `SL(2, ℝ)` acts by unitaries on the one-particle space of the real fermion

A real antiperiodic function on the line is an odd function on the unit circle of `ℝ²`. Extended to
`ℝ² ∖ 0` with degree `-1` it is acted on by `SL(2, ℝ)`. On the periodic functions of the turn with
`z = exp (2 π i t)` this is `(S g f) z = (conj β z + conj α)⁻¹ f ((α z + β) / (conj β z + conj α))`,
where `α = (a + d + i (b - c)) / 2` and `β = (d - a + i (b + c)) / 2` for the entries `a, b, c, d` of
`g⁻¹`. This is a unitary representation. It preserves the reality condition of the one-particle
vectors, and it preserves the functions without negative frequencies, because `|β| < |α|`. So it is
a unitary representation on `ℓ²(ℕ)`.

In the proof `turnMap g` is the action of `g` on the turn and `denom g` is the denominator, both for
the matrix `g` itself. The pullback along `g` is the inverse of the unitary of `g`.
-/

@[expose] public section

open AddCircle MeasureTheory Matrix Topology
open scoped ComplexConjugate

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

/-! ### The matrices in the complex coordinate -/

/-- The coefficient of `w` in the action of `g` in the complex coordinate `w = v 1 + i v 0`. -/
private noncomputable def coeffA (g : SL) : ℂ := ⟨(g 0 0 + g 1 1) / 2, (g 0 1 - g 1 0) / 2⟩

/-- The coefficient of `conj w` in the action of `g` in the complex coordinate `w = v 1 + i v 0`. -/
private noncomputable def coeffB (g : SL) : ℂ := ⟨(g 1 1 - g 0 0) / 2, (g 0 1 + g 1 0) / 2⟩

private theorem norm_sq_coeffA_sub (g : SL) : ‖coeffA g‖ ^ 2 - ‖coeffB g‖ ^ 2 = 1 := by
  have h := g.det_coe
  rw [det_fin_two] at h
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [coeffA, coeffB]
  linarith

private theorem norm_coeffB_lt (g : SL) : ‖coeffB g‖ < ‖coeffA g‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  linarith [norm_sq_coeffA_sub g]

private theorem coeffA_mul (g h : SL) :
    coeffA (g * h) = coeffA g * coeffA h + coeffB g * conj (coeffB h) := by
  apply Complex.ext <;>
    simp [coeffA, coeffB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem coeffB_mul (g h : SL) :
    coeffB (g * h) = coeffA g * coeffB h + coeffB g * conj (coeffA h) := by
  apply Complex.ext <;>
    simp [coeffA, coeffB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem continuous_entry (i j : Fin 2) : Continuous fun g : SL ↦ g i j :=
  (continuous_apply j).comp (SpecialLinearGroup.continuous_apply _ continuous_id i)

private theorem continuous_coeffA : Continuous coeffA :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((((continuous_entry 0 0).add (continuous_entry 1 1)).div_const 2).prodMk
      (((continuous_entry 0 1).sub (continuous_entry 1 0)).div_const 2))

private theorem continuous_coeffB : Continuous coeffB :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((((continuous_entry 1 1).sub (continuous_entry 0 0)).div_const 2).prodMk
      (((continuous_entry 0 1).add (continuous_entry 1 0)).div_const 2))

/-- The Möbius action in the Cayley coordinate. -/
private theorem netCayley_smul_mul (g : SL) (p : OnePoint ℝ) :
    (netCayley ((g : PSL) • p) : ℂ) * (conj (coeffA g) + conj (coeffB g) * netCayley p) =
      coeffA g * netCayley p + coeffB g := by
  obtain ⟨v, hv, rfl⟩ : ∃ (v : Fin 2 → ℝ) (hv : v ≠ 0),
      (OnePoint.equivProjectivization ℝ).symm (Projectivization.mk ℝ v hv) = p :=
    ⟨_, (OnePoint.equivProjectivization ℝ p).rep_ne_zero, by
      rw [Projectivization.mk_rep, Equiv.symm_apply_apply]⟩
  have hgv : g • v ≠ 0 := (smul_ne_zero_iff_ne g).mpr hv
  have hne {u : Fin 2 → ℝ} (hu : u ≠ 0) : Complex.mk (u 1) (-u 0) ≠ 0 := by
    refine fun h ↦ hu (funext fun i ↦ ?_)
    fin_cases i
    · simpa using congrArg Complex.im h
    · simpa using congrArg Complex.re h
  have h₁ : Complex.mk ((g • v) 1) ((g • v) 0) =
      coeffA g * Complex.mk (v 1) (v 0) + coeffB g * Complex.mk (v 1) (-v 0) := by
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_fin_two]
    apply Complex.ext <;> simp [coeffA, coeffB] <;> ring
  have h₂ : Complex.mk ((g • v) 1) (-(g • v) 0) =
      conj (coeffA g) * Complex.mk (v 1) (-v 0) + conj (coeffB g) * Complex.mk (v 1) (v 0) := by
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_fin_two]
    apply Complex.ext <;> simp [coeffA, coeffB] <;> ring
  have h₃ := hne hgv
  have h₄ := hne hv
  rw [mobius_mk_smul, Equiv.apply_symm_apply, Projectivization.smul_mk, netCayley_projective_mk,
    netCayley_projective_mk, h₁]
  rw [h₂] at h₃ ⊢
  generalize Complex.mk (v 1) (v 0) = w, Complex.mk (v 1) (-v 0) = w' at h₃ h₄ ⊢
  have h₅ : conj (coeffA g) + conj (coeffB g) * (w / w') =
      (conj (coeffA g) * w' + conj (coeffB g) * w) / w' := by field_simp
  rw [h₅, div_mul_div_cancel₀ h₃, add_div, mul_div_assoc, mul_div_cancel_right₀ _ h₄]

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
  conj (coeffA g) + conj (coeffB g) * fourier 1 t

private theorem fourier_turnMap_mul_denom (g : SL) (t : AddCircle (1 : ℝ)) :
    fourier 1 (turnMap g t) * denom g t = coeffA g * fourier 1 t + coeffB g := by
  rw [denom, ← netCayley_turnHomeo, ← netCayley_turnHomeo, turnHomeo_turnMap, netCayley_smul_mul]

private theorem denom_ne_zero (g : SL) (t : AddCircle (1 : ℝ)) : denom g t ≠ 0 := fun h ↦ by
  have h₁ := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_mul, RCLike.norm_conj, RCLike.norm_conj, fourier_one, Circle.norm_coe,
    mul_one] at h₁
  exact (norm_coeffB_lt g).ne' h₁

private theorem denom_mul (g h : SL) (t : AddCircle (1 : ℝ)) :
    denom (g * h) t = denom g (turnMap h t) * denom h t := by
  rw [denom, denom, add_mul, mul_assoc (conj (coeffB g)), fourier_turnMap_mul_denom, coeffA_mul,
    coeffB_mul, denom]
  simp only [map_add, map_mul, Complex.conj_conj]
  ring

private theorem denom_one (t : AddCircle (1 : ℝ)) : denom 1 t = 1 := by
  have h₁ : coeffA 1 = 1 := by apply Complex.ext <;> simp [coeffA]
  have h₂ : coeffB 1 = 0 := by apply Complex.ext <;> simp [coeffB]
  rw [denom, h₁, h₂, map_one, map_zero, zero_mul, add_zero]

private theorem coeffA_neg_one : coeffA (-1) = -1 := by
  apply Complex.ext <;> simp [coeffA]

private theorem coeffB_neg_one : coeffB (-1) = 0 := by
  apply Complex.ext <;> simp [coeffB]

private theorem denom_neg_one (t : AddCircle (1 : ℝ)) : denom (-1) t = -1 := by
  rw [denom, coeffA_neg_one, coeffB_neg_one, map_neg, map_one, map_zero, zero_mul, add_zero]

private theorem turnMap_neg_one (t : AddCircle (1 : ℝ)) : turnMap (-1) t = t := by
  refine injective_toCircle one_ne_zero (Circle.ext ?_)
  have h := fourier_turnMap_mul_denom (-1) t
  rw [denom_neg_one, coeffA_neg_one, coeffB_neg_one, neg_one_mul, mul_neg_one, add_zero,
    neg_inj] at h
  rwa [← fourier_one, ← fourier_one]

private theorem continuous_denom :
    Continuous fun p : SL × AddCircle (1 : ℝ) ↦ denom p.1 p.2 :=
  (Complex.continuous_conj.comp (continuous_coeffA.comp continuous_fst)).add
    ((Complex.continuous_conj.comp (continuous_coeffB.comp continuous_fst)).mul
      ((fourier 1).continuous.comp continuous_snd))

private theorem continuous_denom_inv :
    Continuous fun p : SL × AddCircle (1 : ℝ) ↦ (denom p.1 p.2)⁻¹ :=
  continuous_denom.inv₀ fun p ↦ denom_ne_zero p.1 p.2

/-- The action on the turn has a differentiable lift to the line. -/
private theorem exists_lift (g : SL) : ∃ φ : ℝ → ℝ, (∀ t, φ (t + 1) = φ t + 1) ∧
    (∀ t : ℝ, HasDerivAt φ (‖(denom g t)⁻¹‖ ^ 2) t) ∧ ∀ t : ℝ, turnMap g t = φ t := by
  obtain ⟨φ, h₁, h₂⟩ := Complex.exists_hasDerivAt_lift_mobius (norm_sq_coeffA_sub g)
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
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_lift g
  exact quasiMeasurePreserving_of_lift h₂ h₁
    (fun t ↦ pow_pos (norm_pos_iff.mpr (inv_ne_zero (denom_ne_zero g t))) 2) h₃

private theorem lintegral_denom (g : SL) (F : AddCircle (1 : ℝ) → ENNReal) :
    ∫⁻ t, ‖(denom g t)⁻¹‖ₑ ^ 2 * F (turnMap g t) = ∫⁻ t, F t := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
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

/-- The pullbacks of the characters with nonnegative frequency have no negative frequencies. -/
private theorem fourierCoeff_pullback_fourier (g : SL) (n : ℕ) {k : ℤ} (hk : k < 0) :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    fourierCoeff (fun t ↦ (denom g t)⁻¹ * fourier (n : ℤ) (turnMap g t)) k = 0 := by
  intro _
  have hab : ‖conj (coeffB g)‖ < ‖conj (coeffA g)‖ := by
    simpa only [RCLike.norm_conj] using norm_coeffB_lt g
  have hint (n : ℕ) : Integrable (fun t ↦ (denom g t)⁻¹ * fourier (n : ℤ) (turnMap g t))
      haarAddCircle :=
    ((continuous_denom_inv.comp (.prodMk_right g)).mul ((fourier (n : ℤ)).continuous.comp
      (continuous_turnMap.comp (.prodMk_right g)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  induction n generalizing k with
  | zero =>
    refine fourierCoeff_eq_zero_of_add_mul_fourier_one_mul (hint 0) hab (fun m hm ↦ ?_) hk
    have h : (fun t ↦ (conj (coeffA g) + conj (coeffB g) * fourier 1 t) *
        ((denom g t)⁻¹ * fourier ((0 : ℕ) : ℤ) (turnMap g t))) = fourier (0 : ℤ) := by
      ext t
      rw [Nat.cast_zero, fourier_zero, fourier_zero, mul_one]
      exact mul_inv_cancel₀ (denom_ne_zero g t)
    rw [h, fourierCoeff_fourier, Pi.single_eq_of_ne hm.ne]
  | succ n ih =>
    refine fourierCoeff_eq_zero_of_add_mul_fourier_one_mul (hint (n + 1)) hab (fun m hm ↦ ?_) hk
    have h : (fun t ↦ (conj (coeffA g) + conj (coeffB g) * fourier 1 t) *
        ((denom g t)⁻¹ * fourier ((n + 1 : ℕ) : ℤ) (turnMap g t))) =
        fun t ↦ (coeffB g + coeffA g * fourier 1 t) *
          ((denom g t)⁻¹ * fourier (n : ℤ) (turnMap g t)) := by
      ext t
      have h₁ := fourier_turnMap_mul_denom g t
      have h₂ := denom_ne_zero g t
      change denom g t * _ = _
      rw [Nat.cast_succ, fourier_add, mul_inv_cancel_left₀ h₂, add_comm (coeffB g), ← h₁]
      field_simp
    rw [h, fourierCoeff_add_mul_fourier_one_mul (hint n), ih hm, ih (by omega), mul_zero, mul_zero,
      add_zero]

/-- The pullback preserves the functions without negative frequencies. -/
private theorem fourierCoeff_pullback_eq_zero (g : SL) {f : TurnL2}
    (hf : ∀ k < 0, fourierCoeff f k = 0) {k : ℤ} (hk : k < 0) :
    fourierCoeff (pullback g f) k = 0 := by
  refine fourierCoeff_clm_apply_eq_zero (pullback g).toContinuousLinearMap (fun n e he ↦ ?_) hf
  have h : pullback g e =ᵐ[volume] fun t ↦ (denom g t)⁻¹ * fourier (n : ℤ) (turnMap g t) := by
    filter_upwards [coeFn_pullback g e, (quasiMeasurePreserving_turnMap g).ae he] with t h₁ h₂
    rw [h₁, h₂]
  exact (fourierCoeff_congr_volume_ae h k).trans (fourierCoeff_pullback_fourier g n hk)

/-! ### The representation on the one-particle vectors -/

/-- An operator on the one-particle vectors commutes with the imaginary unit if it comes from an
operator on the functions of the turn that preserves the functions without negative frequencies. -/
private theorem apply_I_smul {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}
    (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f) (V : TurnL2 →ₗᵢ[ℂ] TurnL2)
    (hV : ∀ f : TurnL2, (∀ k < 0, fourierCoeff f k = 0) → ∀ k < 0, fourierCoeff (V f) k = 0)
    {T : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2} (hT : ∀ x, ι (T x) = V (ι x))
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : T (Complex.I • x) = Complex.I • T x := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_repr_eq_fourierCoeff
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hcoeff (y y' : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
      fourierCoeff (ι y + Complex.I • ι y' : TurnL2) (-n - 1 : ℤ) =
        (y n + Complex.I * y' n) / √2 := by
    have h (y) := ((hι _ y).mpr rfl).fourierCoeff_neg_sub_one n
    rw [← hb, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hb, hb, h, h]
    ring
  have h₀ := hV (ι x + Complex.I • ι (Complex.I • x)) fun k hk ↦ by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -n - 1 := ⟨(-k - 1).toNat, by omega⟩
    rw [hcoeff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
    simp
  ext n
  have h₁ := h₀ (-n - 1) (by omega)
  rw [map_add, map_smul, ← hT, ← hT, hcoeff, div_eq_zero_iff, or_iff_left h2] at h₁
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination (-Complex.I) * h₁ + (T (Complex.I • x) n) * Complex.I_mul_I

/-- The unitary of `g` moves the localisation of the one-particle vectors as `g` moves the points
of the circle. -/
private theorem mem_majoranaSpace_image {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}
    (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f) (g : SL) {S : Set (OnePoint ℝ)}
    {x y : lp (fun _ : ℕ ↦ ℂ) 2} (hy : ι y = pullback g⁻¹ (ι x)) (hx : x ∈ majoranaSpace S) :
    y ∈ majoranaSpace ((fun p ↦ (g : PSL) • p) '' S) := by
  rw [mem_majoranaSpace_iff_ae hι] at hx ⊢
  simp only [lift_eq_turnHomeo] at hx ⊢
  rw [hy]
  filter_upwards [coeFn_pullback g⁻¹ (ι x), (quasiMeasurePreserving_turnMap g⁻¹).ae hx]
    with t h₁ h₂ ht
  rw [h₁, h₂ fun hS ↦ ht ⟨_, hS, ?_⟩, mul_zero]
  change (g : PSL) • turnHomeo (turnMap g⁻¹ t) = _
  rw [turnHomeo_turnMap]
  exact smul_inv_smul (g : PSL) _

/-- The rotations act on the one-particle vectors by phases. -/
private theorem rotation_apply {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}
    (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f) {θ : ℝ} {g : SL}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)])
    {x y : lp (fun _ : ℕ ↦ ℂ) 2} (hy : ι y = pullback g⁻¹ (ι x)) (n : ℕ) :
    y n = Complex.exp ((n + 1 / 2) * θ * Complex.I) * x n := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hA : coeffA g⁻¹ = Complex.exp ((-(θ / 2) : ℝ) * Complex.I) := by
    apply Complex.ext <;>
      simp [coeffA, adjugate_fin_two, hg, Complex.exp_re,
        Complex.exp_im] <;> ring
  have hB : coeffB g⁻¹ = 0 := by
    apply Complex.ext <;> simp [coeffB, adjugate_fin_two, hg]
  have hd (t : AddCircle (1 : ℝ)) : denom g⁻¹ t = Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
    rw [denom, hA, hB, map_zero, zero_mul, add_zero, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg, neg_mul_neg]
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
  have hc : fourierCoeff (pullback g⁻¹ (ι x)) (-n - 1 : ℤ) =
      Complex.exp ((n + 1 / 2) * θ * Complex.I) * fourierCoeff (ι x) (-n - 1 : ℤ) := by
    have h := coeFn_pullback g⁻¹ (ι x)
    simp only [hd, hm] at h
    refine (fourierCoeff_congr_volume_ae h _).trans ?_
    rw [fourierCoeff.const_mul, fourierCoeff_comp_add_left, ← mul_assoc]
    congr 1
    rw [fourier_coe_apply, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  rw [← hy, ((hι _ y).mpr rfl).fourierCoeff_neg_sub_one,
    ((hι _ x).mpr rfl).fourierCoeff_neg_sub_one, ← mul_div_assoc] at hc
  exact (div_left_inj₀ h2).mp hc

/-- `SL(2, ℝ)` acts by unitaries on the one-particle space of the real fermion. The representation
is strongly continuous, `-1` acts by `-1`, the space of a set `S` of points of the circle is mapped
onto the space of `g S`, and the rotations have the eigenvalues `exp (i (n + 1/2) θ)`.
`module: spinor-mobius.exists` -/
theorem exists_spinor_mobius : ∃ u : Matrix.SpecialLinearGroup (Fin 2) ℝ →*
      unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
    (u (-1) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = -1 ∧
    (∀ x, Continuous fun g ↦ (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
      (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x ∈
        majoranaSpace ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) ↔
          x ∈ majoranaSpace S) ∧
    ∀ (θ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ), (g : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)] →
      ∀ n : ℕ, (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (lp.single 2 n 1) =
        Complex.exp ((n + 1 / 2) * θ * Complex.I) • lp.single 2 n 1 := by
  obtain ⟨ι, hι, hsurj⟩ := exists_isMajoranaVector_iff
  obtain ⟨R, hR⟩ := ι.exists_monoidHom_apply_eq turnRep fun g x ↦
    hsurj _ (conj_pullback g⁻¹ ((hι _ x).mpr rfl).1)
  obtain ⟨u, hu⟩ := exists_monoidHom_unitary_apply_eq R fun g ↦
    apply_I_smul hι (pullback g⁻¹) (fun f hf k ↦ fourierCoeff_pullback_eq_zero g⁻¹ hf) (hR g)
  have hιu (g : SL) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
      ι ((u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x) = pullback g⁻¹ (ι x) :=
    (congrArg ι (hu g x)).trans (hR g x)
  refine ⟨u, ?_, fun x ↦ ?_, fun g S x ↦ ⟨fun h ↦ ?_, mem_majoranaSpace_image hι g (hιu g x)⟩,
    fun θ g hg n ↦ ?_⟩
  · ext1 x
    apply ι.injective
    rw [hιu, inv_neg_one, pullback_neg_one]
    exact (map_neg ι x).symm
  · rw [ι.isometry.isEmbedding.continuous_iff]
    exact (continuous_turnRep (ι x)).congr fun g ↦ (hιu g x).symm
  · have h₁ := mem_majoranaSpace_image hι g⁻¹ (y := x) (by
      rw [hιu, ← pullback_mul, inv_inv, inv_mul_cancel, pullback_one]) h
    have h₂ (p : OnePoint ℝ) : ((g⁻¹ : SL) : PSL) • (g : PSL) • p = p := inv_smul_smul (g : PSL) p
    simpa only [Set.image_image, h₂, Set.image_id'] using h₁
  · ext m
    rw [rotation_apply hι hg (hιu g _) m, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hmn : m = n
    · rw [hmn]
    · rw [lp.single_apply_ne _ _ _ hmn, mul_zero, mul_zero]

end CftAnyons
