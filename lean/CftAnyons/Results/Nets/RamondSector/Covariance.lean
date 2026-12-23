/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RamondAction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CftAnyons.Defs.CayleyDisc
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.ForMathlib.AddCircleIntervalAe
import CftAnyons.ForMathlib.FourierNonnegCoeff
import CftAnyons.ForMathlib.HalfDensityUnitary
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.ForMathlib.UnitDiscMobiusLift
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.RamondOneParticle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Möbius maps move the cut of an antiperiodic function

An element `(g, f)` of the covering group acts on the antiperiodic functions and on the periodic
functions as densities of weight one half. On antiperiodic functions, in terms of the function
`u t = exp (-π i t) * F t` of the turn, the weight is `√f' * exp (π i (f t - t)) = 1 / D z`, where
`z = exp (2 π i t)` and `D z = conj β z + conj α` is the denominator of the Möbius map in the disc.
There is no sign. As `1 / D` is holomorphic on the closed disc, the action preserves the functions
without negative frequencies, so it is complex linear on the one-particle vectors. The two actions
agree on the function in `(a, a + 1)` and its image in `(f a, f a + 1)`.
-/

@[expose] public section

open MeasureTheory Set UnitAddCircle
open scoped ComplexConjugate ContDiff

namespace CftAnyons

namespace mobiusCover

/-! ### The lift as a diffeomorphism -/

/-- The denominator of the action of the matrix on the circle. -/
private noncomputable def denom (γ : mobiusCover) (x : UnitAddCircle) : ℂ :=
  conj (cayleyA γ.1.1) + conj (cayleyB γ.1.1) * fourier 1 x

private theorem denom_ne_zero (γ : mobiusCover) (x : UnitAddCircle) : denom γ x ≠ 0 := by
  rw [denom, add_comm]
  exact discAct_denom_ne_zero _ (by rw [fourier_one, Circle.norm_coe])

private theorem fourier_one_coe (t : ℝ) :
    fourier 1 (t : UnitAddCircle) = (Circle.exp (2 * Real.pi * t) : ℂ) := by
  rw [fourier_one, AddCircle.toCircle_apply_mk, div_one]

/-- The action on the rays of the plane in a complex coordinate. -/
private theorem exists_pos_denom_eq (γ : mobiusCover) (t : ℝ) : ∃ r : ℝ, 0 < r ∧
    denom γ t = r * Complex.exp (Real.pi * Complex.I * (t - γ.1.2 t)) ∧
      denom γ t * fourier 1 ((γ.1.2 t : ℝ) : UnitAddCircle) =
        cayleyB γ.1.1 + cayleyA γ.1.1 * fourier 1 (t : UnitAddCircle) := by
  obtain ⟨r, hr, h⟩ := γ.2 t
  let e (s : ℝ) : ℂ := ⟨Real.cos (Real.pi * s), Real.sin (Real.pi * s)⟩
  have he (s : ℝ) : e s = Complex.exp (Real.pi * Complex.I * s) := by
    rw [show (Real.pi * Complex.I * s : ℂ) = (Real.pi * s : ℝ) * Complex.I by push_cast; ring]
    exact Complex.ext (Complex.exp_ofReal_mul_I_re _).symm (Complex.exp_ofReal_mul_I_im _).symm
  have he' (s : ℝ) : fourier 1 (s : UnitAddCircle) = e s ^ 2 := by
    rw [he, fourier_coe_apply, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hc (s : ℝ) : e s * conj (e s) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h₀ h₁
  have key : cayleyA γ.1.1 * e t + cayleyB γ.1.1 * conj (e t) = r * e (γ.1.2 t) := by
    apply Complex.ext
    · simp [cayleyA, cayleyB, e]
      linarith
    · simp [cayleyA, cayleyB, e]
      linarith
  have key' := congrArg conj key
  simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal] at key'
  have hd : denom γ t = r * (e t * conj (e (γ.1.2 t))) := by
    rw [denom, he']
    linear_combination e t * key' - conj (cayleyA γ.1.1) * hc t
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hd, he, he, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    ring
  · rw [hd, he', he']
    linear_combination -e t * key + cayleyB γ.1.1 * hc t +
      r * e t * e (γ.1.2 t) * hc (γ.1.2 t)

private theorem continuous_lift (γ : mobiusCover) : Continuous γ.1.2 := by
  rw [← CircleDeg1Lift.coe_toOrderIso]
  exact (CircleDeg1Lift.toOrderIso γ.1.2).continuous

private theorem hasDerivAt_lift (γ : mobiusCover) (t : ℝ) :
    HasDerivAt γ.1.2 (‖denom γ t‖ ^ 2)⁻¹ t := by
  obtain ⟨φ, -, h⟩ := Complex.exists_hasDerivAt_lift_mobius (norm_sq_cayleyA_sub γ.1.1)
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (h t).1.continuousAt
  obtain ⟨k, hk⟩ := exists_int_of_circleTurnPoint_comp_eq (continuous_lift γ) hφ fun t ↦ by
    have h₁ (s : ℝ) : netCayley (circleTurnPoint s) = Circle.exp (2 * Real.pi * s) :=
      netCayley.apply_symm_apply _
    refine netCayley.injective (Circle.ext (mul_left_cancel₀ (denom_ne_zero γ t) ?_))
    obtain ⟨-, -, -, h₂⟩ := exists_pos_denom_eq γ t
    rw [h₁, h₁, ← fourier_one_coe (γ.1.2 t), h₂, denom, fourier_one_coe]
    linear_combination -(h t).2
  rw [denom, fourier_one_coe, funext hk, add_comm (conj _)]
  exact (h t).1.add_const _

private theorem contDiff_lift (γ : mobiusCover) : ContDiff ℝ ∞ γ.1.2 := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_lift γ t).differentiableAt, ?_⟩
  rw [show deriv γ.1.2 = _ from funext fun t ↦ (hasDerivAt_lift γ t).deriv]
  refine ContDiff.inv (ContDiff.norm_sq ℝ ?_) fun t ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (denom_ne_zero γ t))
  simp only [denom, fourier_one_coe, Circle.coe_exp]
  exact contDiff_const.add (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)

/-- The lift of an element of the covering group in the group of the lifts of diffeomorphisms. -/
private noncomputable def toLift (γ : mobiusCover) : DiffeoLift :=
  ⟨(CircleDeg1Lift.toOrderIso γ.1.2).toHomeomorph, (CircleDeg1Lift.toOrderIso γ.1.2).strictMono,
    contDiff_lift γ, contDiff_lift γ⁻¹, fun t ↦ CircleDeg1Lift.map_add_one _ t⟩

private theorem toLift_val (γ : mobiusCover) (t : ℝ) : (toLift γ).val t = γ.1.2 t := rfl

private theorem toLift_inv (γ : mobiusCover) : (toLift γ)⁻¹ = toLift γ⁻¹ := rfl

/-- The weight of the lift on antiperiodic functions is the inverse of the denominator. -/
private theorem spinWeight_toLift (γ : mobiusCover) (x : UnitAddCircle) :
    (toLift γ).spinWeight x = (denom γ x)⁻¹ := by
  induction x using QuotientAddGroup.induction_on with | _ t
  refine (DiffeoLift.spinWeight_coe _ t).trans ?_
  obtain ⟨r, hr, h, -⟩ := exists_pos_denom_eq γ t
  have hn : ‖denom γ t‖ = r := by
    rw [h, show (Real.pi * Complex.I * (t - γ.1.2 t) : ℂ) =
      (Real.pi * (t - γ.1.2 t) : ℝ) * Complex.I by push_cast; ring, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hd : deriv (toLift γ).val t = (r ^ 2)⁻¹ := hn ▸ (hasDerivAt_lift γ t).deriv
  change _ = (denom γ t)⁻¹
  rw [hd, Real.sqrt_inv, Real.sqrt_sq hr.le, h, mul_inv, ← Complex.exp_neg, Complex.ofReal_inv,
    toLift_val]
  congr 2
  ring

/-! ### Complex linearity -/

private theorem fourier_natCast (n : ℕ) (x : UnitAddCircle) :
    (fourier (n : ℤ) x : ℂ) = fourier 1 x ^ n := by
  rw [fourier_one, fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

/-- The pullback by a Möbius lift preserves the functions without negative frequencies. -/
private theorem fourierCoeff_spinPullback_eq_zero (γ : mobiusCover) {f : TurnL2}
    (hf : ∀ n < 0, fourierCoeff f n = 0) {k : ℤ} (hk : k < 0) :
    fourierCoeff ((toLift γ).spinPullback f) k = 0 := by
  refine AddCircle.fourierCoeff_clm_apply_eq_zero
    (toLift γ).spinPullback.toContinuousLinearMap (fun n e he ↦ ?_) hf
  have hcont : Continuous (toLift γ).toCircle :=
    ((AddCircle.continuous_mk' 1).comp (toLift γ).val.continuous).quotient_lift _
  have hw : Continuous fun x ↦ (fourier 1 ((toLift γ).toCircle x) : ℂ) :=
    (fourier 1).continuous.comp hcont
  have key := fourierCoeff_inv_add_mul_fourier_one_mul_pow (a := conj (cayleyA γ.1.1))
    (b := conj (cayleyB γ.1.1)) (c := cayleyB γ.1.1) (d := cayleyA γ.1.1)
    (by simpa only [RCLike.norm_conj] using norm_cayleyB_lt γ.1.1) hw (fun x ↦ by
      induction x using QuotientAddGroup.induction_on with | _ t
      obtain ⟨-, -, -, h⟩ := exists_pos_denom_eq γ t
      rw [mul_comm]
      exact h) n hk
  rw [← key]
  refine AddCircle.fourierCoeff_congr_volume_ae ?_ k
  filter_upwards [(toLift γ).coeFn_spinPullback e,
    (toLift γ).quasiMeasurePreserving_toCircle.ae he] with x h₁ h₂
  refine h₁.trans ?_
  rw [h₂, spinWeight_toLift, fourier_natCast]
  rfl

/-- The action on the one-particle vectors is complex linear, because `ι (i x) - i ι x` has no
negative frequencies. -/
private theorem map_I_smul {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}
    (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f) (γ : mobiusCover)
    {R : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2}
    (hR : ∀ x, ι (R x) = (toLift γ).spinPullback (ι x)) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    R (Complex.I • x) = Complex.I • R x := by
  obtain ⟨b, hb⟩ := AddCircle.exists_hilbertBasis_repr_eq_fourierCoeff
  have hsub (f g : TurnL2) (k : ℤ) : fourierCoeff (f - Complex.I • g : TurnL2) k =
      fourierCoeff f k - Complex.I * fourierCoeff g k := by
    simp only [← hb, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  have hvec (y : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
      fourierCoeff (ι y) (-n - 1 : ℤ) = y n / √2 :=
    ((hι _ y).mpr rfl).fourierCoeff_neg_sub_one n
  have h₀ : ∀ k < 0, fourierCoeff (ι (Complex.I • x) - Complex.I • ι x : TurnL2) k = 0 := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -n - 1 := ⟨(-k - 1).toNat, by omega⟩
    rw [hsub, hvec, hvec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  ext n
  have h₁ := fourierCoeff_spinPullback_eq_zero γ h₀ (k := -n - 1) (by omega)
  rw [map_sub, LinearIsometry.map_smul, ← hR, ← hR, hsub, hvec, hvec, ← mul_div_assoc, ← sub_div,
    div_eq_zero_iff, sub_eq_zero] at h₁
  exact h₁.resolve_right (by simp)

/-! ### The cut -/

/-- A lift pulls null sets of the line back to null sets. -/
private theorem ae_comp_lift (φ : DiffeoLift) {p : ℝ → Prop} (h : ∀ᵐ t, p t) :
    ∀ᵐ t, p (φ.val t) := by
  have h₁ : volume ((φ⁻¹).val '' {t | ¬ p t}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((φ⁻¹).contDiff.differentiable (by simp)).differentiableOn (ae_iff.mp h)
  have h₂ : {t | ¬ p (φ.val t)} ⊆ (φ⁻¹).val '' {t | ¬ p t} := fun t ht ↦
    ⟨φ.val t, ht, φ.val.symm_apply_apply t⟩
  exact ae_iff.mpr (measure_mono_null h₂ h₁)

/-- A property of almost all points of the circle holds at the classes of almost all numbers. -/
private theorem ae_coe {p : UnitAddCircle → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ t : ℝ, p t := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h' (n : ℤ) : ∀ᵐ t : ℝ, t ∈ Ioo (n : ℝ) (n + 1) → p t :=
    (AddCircle.ae_iff_ae_mem_Ioo (n : ℝ)).mp h
  filter_upwards [ae_all_iff.mpr h',
    ae_all_iff.mpr fun n : ℤ ↦ Measure.ae_ne volume (n : ℝ)] with t h₁ h₂
  exact h₁ ⌊t⌋ ⟨(Int.floor_le t).lt_of_ne (h₂ _).symm, Int.lt_floor_add_one t⟩

/-- The two actions agree on the functions in `(a, a + 1)` and their images. -/
private theorem isRamondCut_of_isRamondAction {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}
    (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f) (γ : mobiusCover) {x x' : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : ι x = (toLift γ).spinPullback (ι x'))
    {r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2} (hr : IsRamondAction γ r)
    {a : ℝ} {y : lp (fun _ : ℕ ↦ ℂ) 2} (h : IsRamondCut a x y) :
    IsRamondCut (γ.1.2 a) x' (r y) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨B, hB, -⟩ := exists_isRamondCut_iff (γ.1.2 a)
  have hcut : IsRamondCut (γ.1.2 a) x' (B x') := (hB _ _).mpr rfl
  obtain ⟨f, k, hf, hk, hfk⟩ := h
  obtain ⟨f', k', hf', hk', hfk'⟩ := id hcut
  obtain rfl := (hι _ _).mp hf
  obtain rfl := (hι _ _).mp hf'
  suffices r y = B x' by rwa [this]
  refine hr.2 k k' y _ hk hk' ?_
  have key : ∀ᵐ t, k t = ‖(toLift γ).spinWeight t‖ * k' ((toLift γ).toCircle t) := by
    refine (AddCircle.ae_iff_ae_mem_Ioo a).mpr ?_
    filter_upwards [hfk, ae_comp_lift (toLift γ) hfk',
      ae_coe ((toLift γ).coeFn_spinPullback (ι x'))] with t h₁ h₂ h₃ ht
    have ht' : (toLift γ).val t ∈ Ioo (γ.1.2 a) (γ.1.2 a + 1) :=
      ⟨(toLift γ).strictMono ht.1, by
        have := (toLift γ).strictMono ht.2
        rwa [(toLift γ).add_one] at this⟩
    have hw : ‖(toLift γ).spinWeight t‖ = √(deriv (toLift γ).val t) := by
      rw [← DiffeoLift.norm_spinWeight_sq, Real.sqrt_sq (norm_nonneg _)]
    have he : Complex.exp (Real.pi * t * Complex.I) *
        Complex.exp (Real.pi * Complex.I * ((toLift γ).val t - t)) =
          Complex.exp (Real.pi * (toLift γ).val t * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [h₁ ht, hx, h₃, hw, DiffeoLift.toCircle_coe, h₂ ht', DiffeoLift.spinWeight_coe]
    linear_combination (√(deriv (toLift γ).val t) * ι x' ((toLift γ).val t : ℝ) : ℂ) * he
  filter_upwards [ae_coe key] with t ht
  rw [ht, ← Real.sqrt_sq (norm_nonneg _), DiffeoLift.norm_spinWeight_sq]
  rfl

/-! ### The result -/

/-- The support of the pullback. -/
private theorem mem_majoranaSpace_of_mem {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}
    (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f) (γ : mobiusCover) {x x' : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : ι x = (toLift γ).spinPullback (ι x')) {S T : Set (OnePoint ℝ)}
    (hST : ∀ p, toMobius γ • p ∈ T → p ∈ S) (h : x' ∈ majoranaSpace T) : x ∈ majoranaSpace S := by
  rw [mem_majoranaSpace_iff_ae hι] at h ⊢
  filter_upwards [(toLift γ).coeFn_spinPullback (ι x'),
    (toLift γ).quasiMeasurePreserving_toCircle.ae h] with t h₁ h₂ ht
  rw [hx, h₁, h₂, mul_zero]
  refine fun hT ↦ ht (hST _ ?_)
  induction t using QuotientAddGroup.induction_on with | _ t
  exact (toMobius_smul_circleTurnPoint γ t).symm ▸ hT

/-- An element of the covering group acts on the one-particle vectors of antiperiodic functions by a
unitary, which moves the localisation of the vectors and takes the cut at `a` to the cut at `f a`.
Auxiliary to `module: ramond-sector.covariance`. -/
theorem exists_unitary_isRamondCut_covariance (γ : mobiusCover) :
    ∃ s : unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        s.1 x ∈ majoranaSpace ((fun p ↦ toMobius γ • p) '' S) ↔ x ∈ majoranaSpace S) ∧
      ∀ r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2, IsRamondAction γ r →
        ∀ (a : ℝ) (x y : lp (fun _ : ℕ ↦ ℂ) 2), IsRamondCut a x y →
          IsRamondCut (γ.1.2 a) (s.1 x) (r y) := by
  obtain ⟨ι, hι, hrange⟩ := exists_isMajoranaVector_iff
  obtain ⟨R, hR⟩ := ι.exists_monoidHom_apply_eq DiffeoLift.spinUnitary fun φ x ↦
    hrange _ (DiffeoLift.conj_spinPullback ((hι _ x).mpr rfl).1 φ⁻¹)
  have hback (x) : ι (R (toLift γ) x) = (toLift γ⁻¹).spinPullback (ι x) := hR _ x
  have hfwd (x) : ι x = (toLift γ).spinPullback (ι (R (toLift γ) x)) := by
    rw [hback, ← toLift_inv, ← DiffeoLift.spinPullback_mul, inv_mul_cancel,
      DiffeoLift.spinPullback_one]
  let s : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { R (toLift γ) with
      map_smul' := fun z x ↦ by
        have h (a : ℝ) (y : lp (fun _ : ℕ ↦ ℂ) 2) :
            R (toLift γ) ((a : ℂ) • y) = (a : ℂ) • R (toLift γ) y := by
          rw [Complex.coe_smul, Complex.coe_smul]
          exact (R (toLift γ)).map_smul a y
        change R (toLift γ) (z • x) = z • R (toLift γ) x
        conv_lhs => rw [← z.re_add_im, add_smul, mul_smul, map_add, h, h, map_I_smul hι γ⁻¹ hback]
        conv_rhs => rw [← z.re_add_im, add_smul, mul_smul] }
  refine ⟨Unitary.linearIsometryEquiv.symm s, fun S x ↦ ⟨?_, ?_⟩, fun r hr a x y h ↦ ?_⟩
  · refine mem_majoranaSpace_of_mem hι γ (hfwd x) ?_
    rintro p ⟨q, hq, hqp⟩
    exact MulAction.injective _ hqp ▸ hq
  · refine mem_majoranaSpace_of_mem hι γ⁻¹ (hback x) fun p hp ↦ ⟨_, hp, ?_⟩
    change toMobius γ • toMobius γ⁻¹ • p = p
    rw [map_inv, smul_inv_smul]
  · exact isRamondCut_of_isRamondAction hι γ (hfwd x) hr h

end mobiusCover

end CftAnyons
