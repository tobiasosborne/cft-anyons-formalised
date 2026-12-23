/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.RamondAction
public import Mathlib.Analysis.Fourier.AddCircle
import CftAnyons.ForMathlib.AddCircleAeLift
import CftAnyons.ForMathlib.FourierNonnegCoeff
import CftAnyons.Results.Nets.RamondOneParticle
import CftAnyons.Results.Nets.RamondVacuumOrbit.CircleAction
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The field of a complex function of the turn

The field of the periodic fermion is defined on the one-particle vectors of real functions. Its
complex-linear extension to the continuous complex functions of the turn maps the character of `n`
to `√2` times the mode of `n`: an annihilation operator for `n ≥ 1`, a creation operator for
`n ≤ -1`. If an element of the covering group moves the function `G` into `G'` with weight one half,
then the field moved by its action on the vectors is the field of `G'`. This is the part of
`module: ramond-vacuum-orbit.exists` on the field.
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace CftAnyons

local notation "𝕋" => AddCircle (1 : ℝ)
local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Vectors of continuous real functions -/

private theorem IsRamondVector.eq_of_same {k : TurnL2} {y y' : ℓ²} (h : IsRamondVector k y)
    (h' : IsRamondVector k y') : y = y' := by
  refine lp.ext (funext fun n ↦ ?_)
  rcases n with _ | n
  · rw [h.2.1, h'.2.1]
  · rw [h.2.2 _ (Nat.le_add_left 1 n), h'.2.2 _ (Nat.le_add_left 1 n)]

private theorem real_smul_eq (a : ℝ) (y : ℓ²) : a • y = (a : ℂ) • y :=
  lp.ext <| funext fun n ↦ by
    rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]

/-- A vector whose function has only one coefficient of natural frequency. -/
private theorem IsRamondVector.eq_smul_single {k : TurnL2} {y : ℓ²} (hy : IsRamondVector k y)
    {n : ℕ} (h : ∀ m : ℕ, m ≠ n → fourierCoeff k (m : ℤ) = 0) : y = y n • lp.single 2 n 1 := by
  refine lp.ext (funext fun m ↦ ?_)
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne m n with rfl | hm
  · rw [lp.single_apply_self, mul_one]
  · rw [lp.single_apply_ne _ _ _ hm, mul_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm₀
    · exact hy.2.1.trans (h 0 hm)
    · rw [hy.2.2 m hm₀, h m hm, map_zero, mul_zero]

/-- A real continuous function with complex values. -/
private def ofRealMap (k : C(𝕋, ℝ)) : C(𝕋, ℂ) := ⟨fun t ↦ (k t : ℂ), by fun_prop⟩

/-- The class of a real continuous function in the square integrable functions. -/
private noncomputable def realClass (k : C(𝕋, ℝ)) : TurnL2 :=
  ContinuousMap.toLp (E := ℂ) 2 volume ℂ (ofRealMap k)

private theorem realClass_ae (k : C(𝕋, ℝ)) : ∀ᵐ t, realClass k t = (k t : ℂ) :=
  ContinuousMap.coeFn_toLp _ _

/-- The vector of a real continuous function depends linearly and continuously on it. -/
private theorem exists_vector_clm :
    ∃ V : C(𝕋, ℝ) →L[ℝ] ℓ², ∀ k, IsRamondVector (realClass k) (V k) := by
  have hex (k : C(𝕋, ℝ)) : ∃ y, IsRamondVector (realClass k) y :=
    exists_isRamondVector.1 _ <| by
      filter_upwards [realClass_ae k] with t h
      rw [h, Complex.conj_ofReal]
  choose V hV using hex
  have hlin (a b : ℝ) (k k' : C(𝕋, ℝ)) : V (a • k + b • k') = a • V k + b • V k' := by
    refine (hV _).eq_of_same ?_
    have h₁ : realClass (a • k + b • k') = (a : ℂ) • realClass k + (b : ℂ) • realClass k' := by
      rw [realClass, realClass, realClass, ← map_smul, ← map_smul, ← map_add]
      congr 1
      ext t
      simp [ofRealMap]
    rw [h₁]
    exact (exists_isRamondVector.2.2.2 _ _ _ _ (hV k) (hV k')).1 a b
  have hnorm (k : C(𝕋, ℝ)) : ‖V k‖ ≤ ‖ContinuousMap.toLp (E := ℂ) (α := 𝕋) 2 volume ℂ‖ * ‖k‖ := by
    have h₁ : ‖V k‖ ^ 2 = ‖realClass k‖ ^ 2 := by
      have h := (exists_isRamondVector.2.2.2 _ _ _ _ (hV k) (hV k)).2
      rwa [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₁]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousMap.norm_le _ (norm_nonneg k)).mpr fun t ↦ ?_
    exact (Complex.norm_real _).trans_le (k.norm_coe_le_norm t)
  exact ⟨LinearMap.mkContinuous
    { toFun := V
      map_add' := fun k k' ↦ by simpa using hlin 1 1 k k'
      map_smul' := fun a k ↦ by simpa using hlin a 0 k 0 } _ hnorm, hV⟩

/-- The vector of the real function `a ζ ^ n + b ζ ^ (-n)`, `n ≥ 1`, is `√2 conj a` times the unit
vector at `n`. -/
private theorem IsRamondVector.eq_single {k : C(𝕋, ℝ)} {y : ℓ²}
    (hy : IsRamondVector (realClass k) y) {n : ℕ} (hn : 1 ≤ n) {a b : ℂ}
    (hk : ∀ t, (k t : ℂ) = a * fourier n t + b * fourier (-n) t) :
    y = (√2 * conj a : ℂ) • lp.single 2 n 1 := by
  have hcoeff (m : ℕ) : fourierCoeff (realClass k) (m : ℤ) = if m = n then a else 0 := by
    have hi (j : ℤ) : Integrable (fourier j : 𝕋 → ℂ) AddCircle.haarAddCircle :=
      (fourier j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [AddCircle.fourierCoeff_congr_volume_ae
      (Filter.EventuallyEq.trans (realClass_ae k) (.of_forall hk))]
    have h₁ := congrFun (fourierCoeff.add ((hi n).const_mul a) ((hi (-n)).const_mul b)) (m : ℤ)
    refine h₁.trans ?_
    rw [Pi.add_apply, fourierCoeff.const_mul, fourierCoeff.const_mul, fourierCoeff_fourier,
      fourierCoeff_fourier]
    have h₂ : (m : ℤ) ≠ -n := by omega
    rw [Pi.single_eq_of_ne h₂, mul_zero, add_zero]
    split_ifs with h
    · rw [h, Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne (by exact_mod_cast h), mul_zero]
  have h₁ := hy.eq_smul_single fun m hm ↦ (hcoeff m).trans (ite_eq_right hm)
  rwa [hy.2.2 n hn, hcoeff, ite_eq_left rfl] at h₁

/-! ### The action of the covering group -/

private theorem quasiMeasurePreserving_lift (g : mobiusCover) :
    QuasiMeasurePreserving fun s ↦ g.1.2 s := by
  have hc : Continuous fun s ↦ g.1.2 s :=
    continuous_iff_continuousAt.mpr fun t ↦ (mobiusCover.hasDerivAt_lift g t).continuousAt
  refine ⟨hc.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h₀ ↦ ?_⟩
  rw [Measure.map_apply hc.measurable hs]
  have h₁ : (fun s ↦ g.1.2 s) ⁻¹' s = (fun s ↦ (g⁻¹).1.2 s) '' s := by
    ext x
    refine ⟨fun hx ↦ ⟨g.1.2 x, hx, CircleDeg1Lift.units_inv_apply_apply g.1.2 x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    have h : g.1.2 ((g⁻¹).1.2 y) = y := CircleDeg1Lift.units_apply_inv_apply g.1.2 y
    change g.1.2 ((g⁻¹).1.2 y) ∈ s
    rwa [h]
  rw [h₁]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun x _ ↦ (mobiusCover.hasDerivAt_lift g⁻¹ x).differentiableAt.differentiableWithinAt) h₀

/-- The action on vectors of continuous functions, one of which is moved into the other. -/
private theorem IsRamondAction.apply_vector {g : mobiusCover} {r : ℓ² →L[ℝ] ℓ²}
    (hr : IsRamondAction g r) {V : C(𝕋, ℝ) →L[ℝ] ℓ²}
    (hV : ∀ k, IsRamondVector (realClass k) (V k)) {k k' : C(𝕋, ℝ)}
    (h : ∀ t : ℝ, k (t : 𝕋) = √(deriv (fun s ↦ g.1.2 s) t) * k' ((g.1.2 t : ℝ) : 𝕋)) :
    r (V k) = V k' := by
  refine hr.2 _ _ _ _ (hV k) (hV k') ?_
  filter_upwards [AddCircle.quasiMeasurePreserving_mk.ae (realClass_ae k),
    (AddCircle.quasiMeasurePreserving_mk.comp (quasiMeasurePreserving_lift g)).ae
      (realClass_ae k')] with t h₁ h₂
  rw [h₁, h t, Complex.ofReal_mul]
  exact congrArg _ h₂.symm

/-! ### The field -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {c : ℓ² →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- **The field of a complex function.** The field of a Fock representation of `ℓ²(ℕ)`, read as the
field of real periodic functions, extends to a complex-linear bounded map `C` on the continuous
complex functions of the turn. It maps the character of `0` to the field at the unit vector `δ₀`,
and for `n ≥ 1` the characters of `n` and `-n` to `√2` times the annihilation and the creation
operator at `δₙ`. If `g` moves the character of `n` into `G n` with weight one half, then `C (G n)`
is the field moved by the action of `g`. -/
theorem IsFockRep.exists_circleField (hc : IsFockRep c Ω) :
    ∃ C : C(𝕋, ℂ) →L[ℂ] (F →L[ℂ] F), C (fourier 0) = c (lp.single 2 0 1) ∧
      (∀ n : ℕ, 1 ≤ n → C (fourier n) = (√2 : ℂ) • fieldAnnihilation c (lp.single 2 n 1) ∧
        C (fourier (-n)) = (√2 : ℂ) • fieldCreation c (lp.single 2 n 1)) ∧
      ∀ (g : mobiusCover) (r : ℓ² →L[ℝ] ℓ²), IsRamondAction g r → ∀ G : ℕ → C(𝕋, ℂ),
        (∀ (n : ℕ) (t : ℝ), fourier (n : ℤ) (t : 𝕋) =
          √(deriv (fun s ↦ g.1.2 s) t) * G n ((g.1.2 t : ℝ) : 𝕋)) →
        c (r (lp.single 2 0 1)) = C (G 0) ∧ ∀ n : ℕ, 1 ≤ n →
          (√2 : ℂ) • C (G n) = c (r (lp.single 2 n 1)) +
            Complex.I • c (r (Complex.I • lp.single 2 n 1)) := by
  obtain ⟨V, hV⟩ := exists_vector_clm
  let reM (G : C(𝕋, ℂ)) : C(𝕋, ℝ) := ⟨fun t ↦ (G t).re, by fun_prop⟩
  let imM (G : C(𝕋, ℂ)) : C(𝕋, ℝ) := ⟨fun t ↦ (G t).im, by fun_prop⟩
  have hreM : Continuous reM := (Complex.reCLM.compLeftContinuous ℝ 𝕋).continuous
  have himM : Continuous imM := (Complex.imCLM.compLeftContinuous ℝ 𝕋).continuous
  have hcc : Continuous c := continuous_field hc.isSelfAdjoint hc.mul_self
  let C : C(𝕋, ℂ) →L[ℂ] (F →L[ℂ] F) :=
    { toFun := fun G ↦ c (V (reM G)) + Complex.I • c (V (imM G))
      map_add' := fun G G' ↦ by
        have h₁ : reM (G + G') = reM G + reM G' := by ext; simp [reM]
        have h₂ : imM (G + G') = imM G + imM G' := by ext; simp [imM]
        rw [h₁, h₂]
        simp only [map_add, smul_add]
        abel
      map_smul' := fun z G ↦ by
        have h₁ : reM (z • G) = z.re • reM G - z.im • imM G := by ext; simp [reM, imM]
        have h₂ : imM (z • G) = z.re • imM G + z.im • reM G := by ext; simp [reM, imM]
        rw [h₁, h₂, RingHom.id_apply]
        simp only [map_add, map_sub, map_smul]
        conv_rhs => rw [← Complex.re_add_im z]
        simp only [← Complex.coe_smul]
        match_scalars
        · ring
        · linear_combination -(z.im : ℂ) * Complex.I_mul_I
      cont := ((hcc.comp (V.continuous.comp hreM)).add
        ((hcc.comp (V.continuous.comp himM)).const_smul Complex.I)) }
  have hC (G) : C G = c (V (reM G)) + Complex.I • c (V (imM G)) := rfl
  -- The vectors of the real and the imaginary part of the characters.
  have hs : (√2 : ℂ) * √2 = 2 := by norm_cast; simp
  have hδ₀ : V (reM (fourier 0)) = lp.single 2 0 1 := by
    have h₁ (m : ℕ) : fourierCoeff (realClass (reM (fourier 0))) (m : ℤ) =
        Pi.single (M := fun _ ↦ ℂ) 0 1 (m : ℤ) := by
      rw [AddCircle.fourierCoeff_congr_volume_ae (g := fourier 0)
        (Filter.EventuallyEq.trans (realClass_ae _) (.of_forall fun t ↦ by simp [reM])),
        fourierCoeff_fourier]
    have h₂ := (hV (reM (fourier 0))).eq_smul_single (n := 0) fun m hm ↦ by
      rw [h₁, Pi.single_eq_of_ne (by exact_mod_cast hm)]
    have h₃ : fourierCoeff (realClass (reM (fourier 0))) 0 = 1 := by simpa using h₁ 0
    rwa [(hV (reM (fourier 0))).2.1, h₃, one_smul] at h₂
  have hδ₀' : V (imM (fourier 0)) = 0 := by
    have : imM (fourier 0) = 0 := by ext; simp [imM]
    rw [this, map_zero]
  have hre (n : ℕ) (hn : 1 ≤ n) : √2 • V (reM (fourier n)) = lp.single 2 n 1 := by
    rw [(hV _).eq_single hn (a := 1 / 2) (b := 1 / 2) fun t ↦ ?_]
    · rw [real_smul_eq, smul_smul]
      simp only [map_div₀, map_one, Complex.conj_ofNat]
      rw [← mul_assoc, hs]
      norm_num
    · change (((fourier n t : ℂ).re : ℝ) : ℂ) = _
      rw [Complex.re_eq_add_conj, fourier_neg]
      ring
  have him (n : ℕ) (hn : 1 ≤ n) : √2 • V (imM (fourier n)) = Complex.I • lp.single 2 n 1 := by
    rw [(hV _).eq_single hn (a := -Complex.I / 2) (b := Complex.I / 2) fun t ↦ ?_]
    · rw [real_smul_eq, smul_smul]
      simp only [map_div₀, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofNat]
      rw [← mul_assoc, hs]
      congr 1
      ring
    · change (((fourier n t : ℂ).im : ℝ) : ℂ) = _
      rw [Complex.im_eq_sub_conj, fourier_neg]
      field_simp
      linear_combination (fourier n t - conj (fourier n t : ℂ)) * Complex.I_mul_I
  refine ⟨C, ?_, fun n hn ↦ ⟨?_, ?_⟩, fun g r hr G hG ↦ ?_⟩
  · rw [hC, hδ₀, hδ₀', map_zero, smul_zero, add_zero]
  · change C _ = (√2 : ℂ) • (2⁻¹ : ℂ) • (c _ + Complex.I • c (Complex.I • _))
    rw [hC, ← him n hn, ← hre n hn, map_smul, map_smul, ← Complex.coe_smul, ← Complex.coe_smul]
    match_scalars
    · linear_combination -(1 / 2) * hs
    · linear_combination -(Complex.I / 2) * hs
  · have h₁ : reM (fourier (-n)) = reM (fourier n) := by
      ext t
      change (fourier (-n) t : ℂ).re = (fourier n t : ℂ).re
      rw [fourier_neg, Complex.conj_re]
    have h₂ : imM (fourier (-n)) = -imM (fourier n) := by
      ext t
      change (fourier (-n) t : ℂ).im = -(fourier n t : ℂ).im
      rw [fourier_neg, Complex.conj_im]
    change C _ = (√2 : ℂ) • (2⁻¹ : ℂ) • (c _ - Complex.I • c (Complex.I • _))
    rw [hC, h₁, h₂, ← him n hn, ← hre n hn, map_neg, map_neg, map_smul, map_smul,
      ← Complex.coe_smul, ← Complex.coe_smul]
    match_scalars
    · linear_combination -(1 / 2) * hs
    · linear_combination Complex.I / 2 * hs
  · have hact (n : ℕ) : r (V (reM (fourier n))) = V (reM (G n)) ∧
        r (V (imM (fourier n))) = V (imM (G n)) := by
      refine ⟨hr.apply_vector hV fun t ↦ ?_, hr.apply_vector hV fun t ↦ ?_⟩
      · exact (congrArg Complex.re (hG n t)).trans (Complex.re_ofReal_mul _ _)
      · exact (congrArg Complex.im (hG n t)).trans (Complex.im_ofReal_mul _ _)
    refine ⟨?_, fun n hn ↦ ?_⟩
    · rw [hC, ← (hact 0).1, ← (hact 0).2, Nat.cast_zero, hδ₀, hδ₀', map_zero, map_zero, smul_zero,
        add_zero]
    · rw [← him n hn, ← hre n hn, map_smul, map_smul, map_smul, map_smul, (hact n).1,
        (hact n).2, hC, ← Complex.coe_smul, ← Complex.coe_smul]
      module

end CftAnyons
