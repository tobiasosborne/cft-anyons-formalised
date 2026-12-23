/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RamondAction
import CftAnyons.Defs.CayleyDisc
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.ForMathlib.AddCircleIntervalAe
import CftAnyons.ForMathlib.FourierCorrelation
import CftAnyons.ForMathlib.FourierNonnegCoeff
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.ForMathlib.IsometryStrongContinuity
import CftAnyons.ForMathlib.LpWeightedCompContinuity
import CftAnyons.ForMathlib.UnitAddCircleDiffeoLift
import CftAnyons.ForMathlib.UnitDiscMobiusLift
import CftAnyons.Results.Nets.RamondOneParticle

/-!
# The covering group of the Möbius group acts on the periodic one-particle vectors

The lift `f` of an element of the covering group is differentiable, and its derivative is the
inverse square of the denominator on the circle. So `k ↦ √f' * (k ∘ f)` is an isometry of the square
integrable functions of the turn. It reverses products, and the inverse elements give a strongly
continuous unitary representation, which preserves the real functions. Together with the identity on
the vector `i δ₀` it gives the action on `ℓ²(ℕ)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate

namespace CftAnyons

namespace mobiusCover

/-! ### The lift and its derivative -/

/-- The denominator of the action of the matrix on the circle. -/
private noncomputable def denom (γ : mobiusCover) (x : AddCircle (1 : ℝ)) : ℂ :=
  conj (cayleyB γ.1.1) * fourier 1 x + conj (cayleyA γ.1.1)

private theorem fourier_one_coe (t : ℝ) :
    fourier 1 (t : AddCircle (1 : ℝ)) = (Circle.exp (2 * Real.pi * t) : ℂ) := by
  rw [fourier_one, AddCircle.toCircle_apply_mk, div_one]

private theorem denom_ne_zero (γ : mobiusCover) (x : AddCircle (1 : ℝ)) : denom γ x ≠ 0 :=
  discAct_denom_ne_zero _ (by rw [fourier_one, Circle.norm_coe])

private theorem continuous_lift (γ : mobiusCover) : Continuous γ.1.2 := by
  rw [← CircleDeg1Lift.coe_toOrderIso]
  exact (CircleDeg1Lift.toOrderIso γ.1.2).continuous

private theorem strictMono_lift (γ : mobiusCover) : StrictMono γ.1.2 := by
  rw [← CircleDeg1Lift.coe_toOrderIso]
  exact (CircleDeg1Lift.toOrderIso γ.1.2).strictMono

private theorem lift_add_one (γ : mobiusCover) (t : ℝ) : γ.1.2 (t + 1) = γ.1.2 t + 1 :=
  CircleDeg1Lift.map_add_one _ t

private theorem hasDerivAt_lift (γ : mobiusCover) (t : ℝ) :
    HasDerivAt γ.1.2 (‖(denom γ t)⁻¹‖ ^ 2) t := by
  obtain ⟨φ, -, h⟩ := Complex.exists_hasDerivAt_lift_mobius (norm_sq_cayleyA_sub γ.1.1)
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (h t).1.continuousAt
  obtain ⟨k, hk⟩ := exists_int_of_circleTurnPoint_comp_eq (continuous_lift γ) hφ fun t ↦ by
    rw [← toMobius_smul_circleTurnPoint]
    refine netCayley.injective (Circle.ext ?_)
    refine (netCayley_smul γ.1.1 _).trans ?_
    simp only [circleTurnPoint, Homeomorph.apply_symm_apply]
    rw [discAct, div_eq_iff (discAct_denom_ne_zero _ (Circle.norm_coe _).le), (h t).2]
  rw [norm_inv, inv_pow, denom, fourier_one_coe, funext hk]
  exact (h t).1.add_const _

private theorem continuous_pair : Continuous fun γ : mobiusCover ↦ (γ.1.1, γ.1.2 0) :=
  continuous_induced_dom

private theorem continuous_lift_uncurry :
    Continuous fun p : mobiusCover × ℝ ↦ p.1.1.2 p.2 := by
  have h₀ : Continuous fun γ : mobiusCover ↦ γ.1.2 0 := continuous_pair.snd
  refine (h₀.comp (continuous_fst.mul (continuous_rot.comp continuous_snd))).congr fun p ↦ ?_
  change p.1.1.2 (p.2 + 0) = _
  rw [add_zero]

/-- The map of the circle that the lift induces. -/
private noncomputable def turnMap (γ : mobiusCover) : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
  Function.Periodic.lift (f := fun t ↦ (γ.1.2 t : AddCircle (1 : ℝ))) (c := 1) fun t ↦
    (congrArg _ (lift_add_one γ t)).trans (AddCircle.coe_add_period 1 _)

private theorem turnMap_coe (γ : mobiusCover) (t : ℝ) : turnMap γ t = γ.1.2 t := rfl

/-- The weight in the action on functions. -/
private noncomputable def weight (γ : mobiusCover) (x : AddCircle (1 : ℝ)) : ℂ :=
  (‖(denom γ x)⁻¹‖ : ℝ)

private theorem weight_coe (γ : mobiusCover) (t : ℝ) :
    weight γ t = √(deriv (fun s ↦ γ.1.2 s) t) := by
  rw [(hasDerivAt_lift γ t).deriv, Real.sqrt_sq (norm_nonneg _), weight]

private theorem continuous_weight :
    Continuous fun p : mobiusCover × AddCircle (1 : ℝ) ↦ weight p.1 p.2 := by
  have h : Continuous fun γ : mobiusCover ↦ γ.1.1 := continuous_pair.fst
  have hd : Continuous fun p : mobiusCover × AddCircle (1 : ℝ) ↦ denom p.1 p.2 :=
    ((Complex.continuous_conj.comp (continuous_cayleyB.comp (h.comp continuous_fst))).mul
      ((fourier 1).continuous.comp continuous_snd)).add
        (Complex.continuous_conj.comp (continuous_cayleyA.comp (h.comp continuous_fst)))
  exact Complex.continuous_ofReal.comp (hd.inv₀ fun p ↦ denom_ne_zero p.1 p.2).norm

private theorem quasiMeasurePreserving_turnMap (γ : mobiusCover) :
    QuasiMeasurePreserving (turnMap γ) :=
  AddCircle.quasiMeasurePreserving_of_lift (hasDerivAt_lift γ) (lift_add_one γ)
    (fun t ↦ pow_pos (norm_pos_iff.mpr (inv_ne_zero (denom_ne_zero γ t))) 2) (turnMap_coe γ)

private theorem lintegral_weight (γ : mobiusCover) (F : AddCircle (1 : ℝ) → ENNReal) :
    ∫⁻ x, ‖weight γ x‖ₑ ^ 2 * F (turnMap γ x) = ∫⁻ x, F x :=
  AddCircle.lintegral_enorm_sq_mul_comp (strictMono_lift γ) (hasDerivAt_lift γ) (lift_add_one γ)
    (turnMap_coe γ) (fun t ↦ by rw [weight, Complex.norm_real, norm_norm]) F

/-! ### The action on functions -/

/-- The isometry `k ↦ √f' * (k ∘ f)`. -/
private noncomputable def pullback (γ : mobiusCover) : TurnL2 →ₗᵢ[ℂ] TurnL2 :=
  Lp.weightedComp (quasiMeasurePreserving_turnMap γ)
    (continuous_weight.comp (.prodMk_right γ)).aestronglyMeasurable fun F _ ↦ lintegral_weight γ F

private theorem coeFn_pullback (γ : mobiusCover) (k : TurnL2) :
    pullback γ k =ᵐ[volume] fun x ↦ weight γ x * k (turnMap γ x) :=
  Lp.coeFn_weightedComp _ _ _ k

private theorem weight_one (x : AddCircle (1 : ℝ)) : weight 1 x = 1 := by
  induction x using QuotientAddGroup.induction_on with | _ t
  refine (weight_coe 1 t).trans ?_
  have h : (fun s ↦ (1 : mobiusCover).1.2 s) = id := rfl
  rw [h, deriv_id]
  simp

private theorem weight_mul (γ δ : mobiusCover) (x : AddCircle (1 : ℝ)) :
    weight (γ * δ) x = weight δ x * weight γ (turnMap δ x) := by
  induction x using QuotientAddGroup.induction_on with | _ t
  refine (weight_coe _ t).trans (.trans ?_
    (congrArg₂ (· * ·) (weight_coe δ t) (weight_coe γ (δ.1.2 t))).symm)
  have h : deriv (fun s ↦ (γ * δ).1.2 s) t =
      deriv (fun s ↦ γ.1.2 s) (δ.1.2 t) * deriv (fun s ↦ δ.1.2 s) t := by
    rw [(hasDerivAt_lift γ _).deriv, (hasDerivAt_lift δ t).deriv]
    exact ((hasDerivAt_lift γ _).comp t (hasDerivAt_lift δ t)).deriv
  rw [h, Real.sqrt_mul' _ ((hasDerivAt_lift δ t).deriv ▸ sq_nonneg _), Complex.ofReal_mul, mul_comm]

private theorem turnMap_one (x : AddCircle (1 : ℝ)) : turnMap 1 x = x := by
  induction x using QuotientAddGroup.induction_on with | _ t
  rfl

private theorem turnMap_mul (γ δ : mobiusCover) (x : AddCircle (1 : ℝ)) :
    turnMap (γ * δ) x = turnMap γ (turnMap δ x) := by
  induction x using QuotientAddGroup.induction_on with | _ t
  rfl

private theorem pullback_one (k : TurnL2) : pullback 1 k = k := by
  apply Lp.ext
  filter_upwards [coeFn_pullback 1 k] with x h
  rw [h, turnMap_one, weight_one, one_mul]

private theorem pullback_mul (γ δ : mobiusCover) (k : TurnL2) :
    pullback (γ * δ) k = pullback δ (pullback γ k) := by
  apply Lp.ext
  filter_upwards [coeFn_pullback (γ * δ) k, coeFn_pullback δ (pullback γ k),
    (quasiMeasurePreserving_turnMap δ).ae (coeFn_pullback γ k)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, weight_mul, turnMap_mul, mul_assoc]

/-- The unitary representation of the covering group on the functions of the turn. -/
private noncomputable def turnRep : mobiusCover →* (TurnL2 ≃ₗᵢ[ℂ] TurnL2) where
  toFun γ :=
    { pullback γ⁻¹ with
      invFun := pullback γ
      left_inv := fun k ↦ by
        change pullback γ (pullback γ⁻¹ k) = k
        rw [← pullback_mul, inv_mul_cancel, pullback_one]
      right_inv := fun k ↦ by
        change pullback γ⁻¹ (pullback γ k) = k
        rw [← pullback_mul, mul_inv_cancel, pullback_one] }
  map_one' := by
    ext1 k
    change pullback 1⁻¹ k = k
    rw [inv_one, pullback_one]
  map_mul' γ δ := by
    ext1 k
    change pullback (γ * δ)⁻¹ k = pullback γ⁻¹ (pullback δ⁻¹ k)
    rw [mul_inv_rev, pullback_mul]

private theorem turnRep_symm_apply (γ : mobiusCover) (k : TurnL2) :
    (turnRep γ).symm k = pullback γ k := rfl

private theorem conj_turnRep (γ : mobiusCover) {k : TurnL2} (hk : ∀ᵐ x, conj (k x) = k x) :
    ∀ᵐ x, conj (turnRep γ k x) = turnRep γ k x := by
  filter_upwards [coeFn_pullback γ⁻¹ k, (quasiMeasurePreserving_turnMap γ⁻¹).ae hk] with x h₁ h₂
  change conj (pullback γ⁻¹ k x) = pullback γ⁻¹ k x
  rw [h₁, map_mul, h₂, weight, Complex.conj_ofReal]

/-- The relation of two functions in the definition of the action. -/
private theorem ae_iff_turnRep (γ : mobiusCover) (k k' : TurnL2) :
    (∀ᵐ t : ℝ, k t = √(deriv (fun s ↦ γ.1.2 s) t) * k' (γ.1.2 t : ℝ)) ↔ turnRep γ k = k' := by
  have h₁ : (∀ᵐ t : ℝ, k t = √(deriv (fun s ↦ γ.1.2 s) t) * k' (γ.1.2 t : ℝ)) ↔
      ∀ᵐ x, k x = weight γ x * k' (turnMap γ x) := by
    simp only [← weight_coe, ← turnMap_coe]
    refine ⟨fun h ↦ (AddCircle.ae_iff_ae_mem_Ioo 0).mpr (h.mono fun t ht _ ↦ ht), fun h ↦ ?_⟩
    have h' : ∀ n : ℤ, ∀ᵐ t : ℝ, t ∈ Ioo (n : ℝ) (n + 1) →
        k t = weight γ t * k' (turnMap γ t) := fun n ↦ (AddCircle.ae_iff_ae_mem_Ioo (n : ℝ)).mp h
    filter_upwards [ae_all_iff.mpr h',
      ae_all_iff.mpr fun n : ℤ ↦ Measure.ae_ne volume (n : ℝ)] with t h₁ h₂
    exact h₁ ⌊t⌋ ⟨(Int.floor_le t).lt_of_ne (h₂ _).symm, Int.lt_floor_add_one t⟩
  rw [h₁, ← LinearIsometryEquiv.eq_symm_apply, turnRep_symm_apply]
  refine ⟨fun h ↦ Lp.ext ?_, fun h ↦ h ▸ coeFn_pullback γ k'⟩
  filter_upwards [h, coeFn_pullback γ k'] with x h₂ h₃
  rw [h₂, h₃]

/-! ### The action on the vectors -/

/-- The vector `i δ₀`, which belongs to no function. -/
private noncomputable def zeroMode : lp (fun _ : ℕ ↦ ℂ) 2 := Complex.I • lp.single 2 0 1

private theorem zeroMode_apply_zero : zeroMode 0 = Complex.I := by
  simp [zeroMode]

private theorem isRamondVector_unique {k k' : TurnL2} {y : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector k y) (h' : IsRamondVector k' y) : k = k' := by
  have h₁ := (exists_isRamondVector.2.2.2 k k' y y h h').1 1 (-1)
  have h₂ := (exists_isRamondVector.2.2.2 _ _ _ _ h₁ h₁).2
  have h₃ : 0 = ‖k - k'‖ ^ 2 := by
    simpa [← sub_eq_add_neg, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h₂
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h₃.symm))

private theorem sub_smul_zeroMode_im (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ((y - (y 0).im • zeroMode) 0).im = 0 := by
  change (y 0 - (y 0).im • zeroMode 0).im = 0
  simp [zeroMode_apply_zero]

/-- The function of a vector without its component at `i δ₀`. -/
private noncomputable def turnFun (y : lp (fun _ : ℕ ↦ ℂ) 2) : TurnL2 :=
  (exists_isRamondVector.2.1 _ (sub_smul_zeroMode_im y)).choose

private theorem isRamondVector_turnFun (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    IsRamondVector (turnFun y) (y - (y 0).im • zeroMode) :=
  (exists_isRamondVector.2.1 _ (sub_smul_zeroMode_im y)).choose_spec

private theorem turnFun_eq {k : TurnL2} {y z : lp (fun _ : ℕ ↦ ℂ) 2} {s : ℝ}
    (h : IsRamondVector k z) (hy : y = z + s • zeroMode) : turnFun y = k ∧ (y 0).im = s := by
  have hs : (y 0).im = s := by
    rw [hy]
    change (z 0 + s • zeroMode 0).im = s
    simp [zeroMode_apply_zero, exists_isRamondVector.2.2.1 k z h]
  refine ⟨isRamondVector_unique (isRamondVector_turnFun y) ?_, hs⟩
  rwa [hs, hy, add_sub_cancel_right]

private theorem norm_sq_eq (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖y‖ ^ 2 = ‖turnFun y‖ ^ 2 + ‖(y 0).im‖ ^ 2 := by
  have h := isRamondVector_turnFun y
  have h₁ : ‖y - (y 0).im • zeroMode‖ ^ 2 = ‖turnFun y‖ ^ 2 := by
    have := (exists_isRamondVector.2.2.2 _ _ _ _ h h).2
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using this
  have h₂ : (inner ℂ (y - (y 0).im • zeroMode) zeroMode).re = 0 := by
    have : inner ℂ (y - (y 0).im • zeroMode) (lp.single 2 0 (1 : ℂ)) =
        conj ((y - (y 0).im • zeroMode) 0) := by
      simp [lp.inner_single_right]
    conv_lhs => rw [zeroMode.eq_1, inner_smul_right, ← zeroMode.eq_1]
    rw [this, Complex.I_mul_re, Complex.conj_im, neg_neg]
    exact sub_smul_zeroMode_im y
  have h₃ : ‖zeroMode‖ = 1 := by simp [zeroMode, norm_smul, lp.norm_single]
  have h₄ := norm_add_sq (𝕜 := ℂ) (y - (y 0).im • zeroMode) ((y 0).im • zeroMode)
  rw [sub_add_cancel, h₁, norm_smul, h₃, mul_one, inner_smul_right_eq_smul, RCLike.smul_re,
    RCLike.re_eq_complex_re, h₂, mul_zero, mul_zero, add_zero] at h₄
  exact h₄

/-- A vector consists of a function and the component at `i δ₀`. -/
private noncomputable def split :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] WithLp 2 (TurnL2 × ℝ) where
  toFun y := WithLp.toLp 2 (turnFun y, (y 0).im)
  map_add' y z := by
    have h := (exists_isRamondVector.2.2.2 _ _ _ _ (isRamondVector_turnFun y)
      (isRamondVector_turnFun z)).1 1 1
    obtain ⟨h₁, h₂⟩ := turnFun_eq (y := y + z) (s := (y 0).im + (z 0).im) h (by
      rw [one_smul, one_smul, add_smul]
      abel)
    rw [h₁, h₂]
    simp [← WithLp.toLp_add]
  map_smul' a y := by
    have h := (exists_isRamondVector.2.2.2 _ _ _ _ (isRamondVector_turnFun y)
      (isRamondVector_turnFun y)).1 a 0
    obtain ⟨h₁, h₂⟩ := turnFun_eq (y := a • y) (s := a * (y 0).im) h (by
      rw [zero_smul, add_zero, smul_sub, smul_smul, sub_add_cancel])
    rw [h₁, h₂]
    simp [← WithLp.toLp_smul, Complex.coe_smul]
    rfl
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    exact (WithLp.prod_norm_sq_eq_of_L2 _).trans (norm_sq_eq y).symm

private theorem split_eq {k : TurnL2} {z : lp (fun _ : ℕ ↦ ℂ) 2} (h : IsRamondVector k z) (s : ℝ) :
    split (z + s • zeroMode) = WithLp.toLp 2 (k, s) := by
  obtain ⟨h₁, h₂⟩ := turnFun_eq h rfl (s := s)
  exact congrArg _ (Prod.ext h₁ h₂)

private noncomputable def realTurnRep (γ : mobiusCover) : TurnL2 ≃ₗᵢ[ℝ] TurnL2 :=
  { (turnRep γ).toLinearEquiv.restrictScalars ℝ with norm_map' := (turnRep γ).norm_map }

private theorem realTurnRep_apply (γ : mobiusCover) (k : TurnL2) :
    realTurnRep γ k = turnRep γ k := rfl

/-- The representation on the functions, with the trivial one at `i δ₀`. -/
private noncomputable def splitRep :
    mobiusCover →* (WithLp 2 (TurnL2 × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (TurnL2 × ℝ)) where
  toFun γ := LinearIsometryEquiv.withLpProdCongr 2 (realTurnRep γ) (.refl ℝ ℝ)
  map_one' := by
    ext1 p
    simp [realTurnRep_apply]
    rfl
  map_mul' γ δ := by
    ext1 p
    simp [realTurnRep_apply]

private theorem splitRep_apply (γ : mobiusCover) (k : TurnL2) (s : ℝ) :
    splitRep γ (WithLp.toLp 2 (k, s)) = WithLp.toLp 2 (turnRep γ k, s) := rfl

private theorem exists_vectorRep :
    ∃ r : mobiusCover →* (lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
      ∀ γ y, split (r γ y) = splitRep γ (split y) := by
  refine split.exists_monoidHom_apply_eq splitRep fun γ y ↦ ?_
  obtain ⟨z, hz⟩ := exists_isRamondVector.1 _ (conj_turnRep γ (isRamondVector_turnFun y).1)
  exact ⟨z + (y 0).im • zeroMode, (split_eq hz _).trans (splitRep_apply γ _ _).symm⟩

/-- The representation on the one-particle vectors. -/
private noncomputable def vectorRep :
    mobiusCover →* (lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  exists_vectorRep.choose

private theorem split_vectorRep (γ : mobiusCover) (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    split (vectorRep γ y) = splitRep γ (split y) :=
  exists_vectorRep.choose_spec γ y

private theorem vectorRep_apply (γ : mobiusCover) {k : TurnL2} {y z : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector k y) (h' : IsRamondVector (turnRep γ k) z) (s : ℝ) :
    vectorRep γ (y + s • zeroMode) = z + s • zeroMode :=
  split.injective (by rw [split_vectorRep, split_eq h, split_eq h', splitRep_apply])

private theorem isRamondAction_iff (γ : mobiusCover)
    (s : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2) :
    IsRamondAction γ s ↔ ∀ y, s y = vectorRep γ y := by
  have h₀ : IsRamondVector 0 0 := by
    have h := isRamondVector_turnFun 0
    simpa using (exists_isRamondVector.2.2.2 _ _ _ _ h h).1 0 0
  have hz : vectorRep γ zeroMode = zeroMode := by
    simpa using vectorRep_apply γ h₀ (z := 0) (by rwa [map_zero]) 1
  refine ⟨fun h y ↦ ?_, fun h ↦ ⟨(h _).trans hz, fun k k' y y' hy hy' hk ↦ ?_⟩⟩
  · have hy := isRamondVector_turnFun y
    obtain ⟨z, hz'⟩ := exists_isRamondVector.1 _ (conj_turnRep γ hy.1)
    have h₁ := h.2 _ _ _ _ hy hz' ((ae_iff_turnRep γ _ _).mpr rfl)
    have h₂ := vectorRep_apply γ hy hz' (y 0).im
    rw [sub_add_cancel] at h₂
    rw [h₂, ← h₁, map_sub, map_smul, zeroMode, h.1, sub_add_cancel]
  · rw [ae_iff_turnRep] at hk
    subst hk
    simpa [h] using vectorRep_apply γ hy hy' 0

/-! ### The rotations -/

private theorem rot_inv (x : ℝ) : (rot x)⁻¹ = rot (-x) := by
  have h₀ : rot 0 = 1 := by simpa using rot_add 0 0
  exact inv_eq_of_mul_eq_one_right (by rw [← rot_add, add_neg_cancel, h₀])

private theorem fourierCoeff_turnRep_rot (x : ℝ) (k : TurnL2) (m : ℤ) :
    fourierCoeff (turnRep (rot x) k) m =
      Complex.exp (-(2 * Real.pi * m * x * Complex.I)) * fourierCoeff k m := by
  have hw (t : AddCircle (1 : ℝ)) : weight (rot (-x)) t = 1 := by
    induction t using QuotientAddGroup.induction_on with | _ t
    refine (weight_coe _ t).trans ?_
    have h : deriv (fun s ↦ (rot (-x)).1.2 s) t = 1 := ((hasDerivAt_id t).const_add (-x)).deriv
    rw [h, Real.sqrt_one, Complex.ofReal_one]
  have hm (t : AddCircle (1 : ℝ)) :
      turnMap (rot (-x)) t = ((-x : ℝ) : AddCircle (1 : ℝ)) + t := by
    induction t using QuotientAddGroup.induction_on with | _ t
    rfl
  have h := coeFn_pullback (rot x)⁻¹ k
  simp only [rot_inv, hw, hm, one_mul] at h
  change fourierCoeff (pullback (rot x)⁻¹ k) m = _
  rw [rot_inv, AddCircle.fourierCoeff_congr_volume_ae h, fourierCoeff_comp_add_left,
    fourier_coe_apply]
  congr 2
  push_cast
  ring

/-- The action of the rotation by `x` turns multiplies the coordinate at `n` by `exp (2πinx)`. In
particular it is complex linear. This is a part of
`module: ramond-mobius-representation.action`. -/
theorem isRamondAction_rot_apply {x : ℝ} {s : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hs : IsRamondAction (rot x) s) (y : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    s y n = Complex.exp (2 * Real.pi * n * x * Complex.I) * y n := by
  have hy := isRamondVector_turnFun y
  obtain ⟨z, hz⟩ := exists_isRamondVector.1 _ (conj_turnRep (rot x) hy.1)
  have h₁ := hs.2 _ _ _ _ hy hz ((ae_iff_turnRep _ _ _).mpr rfl)
  have h₂ : s y = z + (y 0).im • zeroMode := by
    rw [← h₁, map_sub, map_smul, zeroMode, hs.1, sub_add_cancel]
  have h₃ : y n = (y - (y 0).im • zeroMode) n + (y 0).im • zeroMode n := by
    change _ = (y n - (y 0).im • zeroMode n) + _
    rw [sub_add_cancel]
  rw [h₂, h₃]
  change z n + (y 0).im • zeroMode n = _
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · rw [hz.2.1, hy.2.1, fourierCoeff_turnRep_rot]
    simp
  · have h₀ : zeroMode n = 0 := by simp [zeroMode, lp.single_apply, hn.ne']
    rw [hz.2.2 n hn, hy.2.2 n hn, fourierCoeff_turnRep_rot, h₀, map_mul, ← Complex.exp_conj]
    simp only [smul_zero, add_zero, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat, Int.cast_natCast, map_natCast, mul_neg, neg_neg]
    ring

/-! ### The output -/

/-- The covering group acts on the periodic one-particle vectors by real-linear isometries: every
element has exactly one action. The action is strongly continuous, and the rotation by `x` turns
multiplies the vector `δ n` by `exp (2πinx)`. `module: ramond-mobius-representation.action` -/
theorem exists_isRamondAction :
    ∃ r : mobiusCover →* (lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ (g : mobiusCover) (s : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g s ↔ ∀ y, s y = r g y) ∧
      (∀ y, Continuous fun g ↦ r g y) ∧
      ∀ (x : ℝ) (n : ℕ), r (rot x) (lp.single 2 n 1) =
        Complex.exp (2 * Real.pi * n * x * Complex.I) • lp.single 2 n 1 := by
  refine ⟨vectorRep, isRamondAction_iff, fun y ↦ ?_, fun x n ↦ ?_⟩
  · refine LinearIsometryEquiv.continuous_apply_of_symm (U := fun γ ↦ vectorRep γ) (fun z ↦ ?_) y
    rw [← split.isometry.comp_continuous_iff]
    have h (γ : mobiusCover) : split ((vectorRep γ).symm z) =
        WithLp.toLp 2 (pullback γ (turnFun z), (z 0).im) := by
      rw [← inv_inv γ]
      change split ((vectorRep γ⁻¹⁻¹)⁻¹ z) = _
      rw [← map_inv, inv_inv, split_vectorRep]
      change WithLp.toLp 2 (pullback γ⁻¹⁻¹ (turnFun z), (z 0).im) = _
      rw [inv_inv]
    refine Continuous.congr ((WithLp.prod_continuous_toLp 2 _ _).comp
      (Continuous.prodMk ?_ continuous_const)) fun γ ↦ (h γ).symm
    refine Lp.continuous_weightedComp_apply quasiMeasurePreserving_turnMap _
      (fun γ F _ ↦ lintegral_weight γ F) ?_ continuous_weight _
    exact AddCircle.continuous_prod_iff.mpr
      ((AddCircle.continuous_mk' 1).comp continuous_lift_uncurry)
  · ext m
    have h := isRamondAction_rot_apply (s := ((vectorRep (rot x)).toContinuousLinearEquiv :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2)) ((isRamondAction_iff _ _).mpr fun _ ↦ rfl)
      (lp.single 2 n 1) m
    refine h.trans ?_
    change _ = Complex.exp _ * (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) m
    obtain rfl | hm := eq_or_ne m n
    · rfl
    · simp [lp.single_apply, hm]

end mobiusCover

end CftAnyons
