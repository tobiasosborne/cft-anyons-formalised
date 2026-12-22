/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.ForMathlib.Ell2Basis
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import CftAnyons.ForMathlib.FourierHilbertBasisVolume
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.OscillatoryFourier

/-!
# Multiplication of one-particle vectors by real functions of the turn

Multiplication by a continuous real function `m` of the turn keeps the functions `f` for which
`exp (π i t) * f t` is real. So it acts on the one-particle vectors of the real fermion, by a
bounded real-linear symmetric operator `M m`, and it does not enlarge the localisation.

* The operator `I • M c - M s` for the cosine `c` and the sine `s` of `2 π N t` shifts the
  coordinates by `N`, up to the factor `I`. So it tends to zero strongly for `N → ∞`.
* The antilinear part of `M m` has the matrix entries `∫ m t * exp (2 π i (n + j + 1) t)`. If `m` is
  twice continuously differentiable, they are `O ((n + j + 1)⁻²)` and square summable.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ClosedSubmodule ComplexConjugate

namespace CftAnyons

/-- The function of the turn with a given one-particle vector. -/
private noncomputable def turnFun : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2 :=
  exists_isMajoranaVector_iff.choose

private theorem isMajoranaVector_iff_turnFun (f : TurnL2) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    IsMajoranaVector f x ↔ turnFun x = f :=
  exists_isMajoranaVector_iff.choose_spec.1 f x

private theorem isMajoranaVector_turnFun (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    IsMajoranaVector (turnFun x) x :=
  (isMajoranaVector_iff_turnFun _ x).mpr rfl

private theorem eq_of_turnFun_ae_eq {x y : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : turnFun x =ᵐ[volume] turnFun y) : x = y :=
  turnFun.injective (Lp.ext h)

/-! ### The operators -/

private theorem exists_turnMul (m : C(AddCircle (1 : ℝ), ℝ)) :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2,
      ∀ x, turnFun (T x) =ᵐ[volume] fun t ↦ (m t : ℂ) * turnFun x t := by
  have hle (x : lp (fun _ : ℕ ↦ ℂ) 2) (t : AddCircle (1 : ℝ)) :
      ‖(m t : ℂ) * turnFun x t‖ ≤ ‖m‖ * ‖turnFun x t‖ := by
    rw [norm_mul, Complex.norm_real]
    gcongr
    exact m.norm_coe_le_norm t
  have hmem (x : lp (fun _ : ℕ ↦ ℂ) 2) :
      MemLp (fun t ↦ (m t : ℂ) * turnFun x t) 2 (volume : Measure (AddCircle (1 : ℝ))) :=
    (Lp.memLp (turnFun x)).of_le_mul (c := ‖m‖)
      ((Complex.continuous_ofReal.comp m.continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) (.of_forall (hle x))
  have hex (x : lp (fun _ : ℕ ↦ ℂ) 2) : ∃ y, turnFun y = (hmem x).toLp := by
    refine exists_isMajoranaVector_iff.choose_spec.2 _ ?_
    filter_upwards [(hmem x).coeFn_toLp, (isMajoranaVector_turnFun x).1] with t h₁ h₂
    rw [h₁, map_mul, h₂, Complex.conj_ofReal, mul_left_comm]
  choose T hT using hex
  have hT' (x) : turnFun (T x) =ᵐ[volume] fun t ↦ (m t : ℂ) * turnFun x t :=
    hT x ▸ (hmem x).coeFn_toLp
  refine ⟨LinearMap.mkContinuous ⟨⟨T, fun x y ↦ eq_of_turnFun_ae_eq ?_⟩,
    fun r x ↦ eq_of_turnFun_ae_eq ?_⟩ ‖m‖ fun x ↦ ?_, hT'⟩
  · rw [map_add]
    filter_upwards [hT' (x + y), hT' x, hT' y, Lp.coeFn_add (turnFun (T x)) (turnFun (T y)),
      Lp.coeFn_add (turnFun x) (turnFun y)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, map_add, h₅, Pi.add_apply, mul_add]
  · simp only [RingHom.id_apply, map_smul]
    filter_upwards [hT' (r • x), hT' x, Lp.coeFn_smul r (turnFun (T x)),
      Lp.coeFn_smul r (turnFun x)] with t h₁ h₂ h₃ h₄
    rw [h₁, h₃, Pi.smul_apply, h₂, map_smul, h₄, Pi.smul_apply, mul_smul_comm]
  · change ‖T x‖ ≤ _
    rw [← turnFun.norm_map (T x), ← turnFun.norm_map x]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hT' x] with t h
    exact h ▸ hle x t

/-- Multiplication by a continuous real function of the turn, on the one-particle vectors. -/
private noncomputable def turnMul (m : C(AddCircle (1 : ℝ), ℝ)) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (exists_turnMul m).choose

private theorem turnFun_turnMul (m : C(AddCircle (1 : ℝ), ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    turnFun (turnMul m x) =ᵐ[volume] fun t ↦ (m t : ℂ) * turnFun x t :=
  (exists_turnMul m).choose_spec x

private theorem turnMul_mul (m m' : C(AddCircle (1 : ℝ), ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    turnMul (m * m') x = turnMul m (turnMul m' x) := by
  refine eq_of_turnFun_ae_eq ?_
  filter_upwards [turnFun_turnMul (m * m') x, turnFun_turnMul m (turnMul m' x),
    turnFun_turnMul m' x] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, ContinuousMap.mul_apply, Complex.ofReal_mul, mul_assoc]

private theorem turnMul_add (m m' : C(AddCircle (1 : ℝ), ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    turnMul (m + m') x = turnMul m x + turnMul m' x := by
  refine eq_of_turnFun_ae_eq ?_
  rw [map_add]
  filter_upwards [turnFun_turnMul (m + m') x, turnFun_turnMul m x, turnFun_turnMul m' x,
    Lp.coeFn_add (turnFun (turnMul m x)) (turnFun (turnMul m' x))] with t h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.add_apply, h₂, h₃, ContinuousMap.add_apply, Complex.ofReal_add, add_mul]

private theorem turnMul_one (x : lp (fun _ : ℕ ↦ ℂ) 2) : turnMul 1 x = x := by
  refine eq_of_turnFun_ae_eq ?_
  filter_upwards [turnFun_turnMul 1 x] with t h
  rw [h, ContinuousMap.one_apply, Complex.ofReal_one, one_mul]

/-- A function that is constant on the localisation region acts by its value there. -/
private theorem turnMul_eq_smul {S : Set (OnePoint ℝ)} {m : C(AddCircle (1 : ℝ), ℝ)} {r : ℝ}
    (hm : ∀ t, circleTurnPoint_periodic.lift t ∈ S → m t = r) {x : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : x ∈ majoranaSpace S) : turnMul m x = r • x := by
  refine eq_of_turnFun_ae_eq ?_
  rw [map_smul]
  filter_upwards [turnFun_turnMul m x, Lp.coeFn_smul r (turnFun x),
    (mem_majoranaSpace_iff_ae isMajoranaVector_iff_turnFun).mp hx] with t h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, Complex.real_smul]
  by_cases ht : circleTurnPoint_periodic.lift t ∈ S
  · rw [hm t ht]
  · rw [h₃ ht, mul_zero, mul_zero]

private theorem turnMul_mem (m : C(AddCircle (1 : ℝ), ℝ)) {S : Set (OnePoint ℝ)}
    {x : lp (fun _ : ℕ ↦ ℂ) 2} (hx : x ∈ majoranaSpace S) : turnMul m x ∈ majoranaSpace S := by
  rw [mem_majoranaSpace_iff_ae isMajoranaVector_iff_turnFun] at hx ⊢
  filter_upwards [turnFun_turnMul m x, hx] with t h₁ h₂ ht
  rw [h₁, h₂ ht, mul_zero]

private theorem inner_turnMul (m : C(AddCircle (1 : ℝ), ℝ)) (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    inner ℝ (turnMul m x) y = inner ℝ x (turnMul m y) := by
  have h (u v : lp (fun _ : ℕ ↦ ℂ) 2) : inner ℝ u v = (inner ℂ (turnFun u) (turnFun v)).re :=
    (turnFun.inner_map_map u v).symm
  rw [h, h, L2.inner_def, L2.inner_def]
  refine congrArg Complex.re (integral_congr_ae ?_)
  filter_upwards [turnFun_turnMul m x, turnFun_turnMul m y] with t h₁ h₂
  rw [h₁, h₂]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-! ### Coordinates -/

private theorem norm_sq_eq_tsum (x : lp (fun _ : ℕ ↦ ℂ) 2) : ‖x‖ ^ 2 = ∑' j, ‖x j‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by simp) x

/-- The coordinates of a complex combination of one-particle vectors. -/
private theorem add_I_smul_apply (y z : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    (y + Complex.I • z) j =
      √2 * conj (fourierCoeff (turnFun y - Complex.I • turnFun z : TurnL2) (j : ℤ)) := by
  obtain ⟨b, hb, -⟩ := AddCircle.exists_hilbertBasis_ae_eq_fourier
  have hy := (isMajoranaVector_turnFun y).2 j
  have hz := (isMajoranaVector_turnFun z).2 j
  rw [← hb] at hy hz ⊢
  simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, hy, hz, smul_eq_mul, map_mul, Complex.conj_I]
  ring

private theorem fourierCoeff_congr_volume {f g : AddCircle (1 : ℝ) → ℂ} (h : f =ᵐ[volume] g)
    (n : ℤ) : fourierCoeff f n = fourierCoeff g n := by
  rw [AddCircle.volume_eq_haarAddCircle_one] at h
  rw [fourierCoeff_congr_ae h]

/-- The function of the turn of the antilinear part of the identity at a vector of the standard
basis is a character with a negative frequency. -/
private theorem turnFun_sub_I_smul (n : ℕ) :
    (turnFun (ell2Basis ℕ n) - Complex.I • turnFun (Complex.I • ell2Basis ℕ n) : TurnL2)
      =ᵐ[volume] fun t ↦ (√2 : ℂ) * fourier (-n - 1 : ℤ) t := by
  classical
  obtain ⟨b, hb, hb'⟩ := AddCircle.exists_hilbertBasis_ae_eq_fourier
  have h₁ := isMajoranaVector_turnFun (ell2Basis ℕ n)
  have h₂ := isMajoranaVector_turnFun (Complex.I • ell2Basis ℕ n)
  have h : turnFun (ell2Basis ℕ n) - Complex.I • turnFun (Complex.I • ell2Basis ℕ n) =
      (√2 : ℂ) • b (-n - 1) := by
    apply b.repr.injective
    ext k
    simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, hb,
      smul_eq_mul, b.repr_self]
    obtain ⟨j, rfl | rfl⟩ : ∃ j : ℕ, k = j ∨ k = -j - 1 := by
      obtain j | j := k
      · exact ⟨j, .inl rfl⟩
      · exact ⟨j, .inr (by rw [Int.negSucc_eq]; ring)⟩
    · rw [h₁.fourierCoeff_natCast, h₂.fourierCoeff_natCast, lp.single_apply_ne _ _ _ (by omega)]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
      linear_combination (conj ((ell2Basis ℕ n) j) / √2) * Complex.I_mul_I
    · rw [h₁.fourierCoeff_neg_sub_one, h₂.fourierCoeff_neg_sub_one]
      have h2 : (√2 : ℂ) * √2 = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
      have h2' : (√2 : ℂ) ≠ 0 := fun h ↦ by simp [h] at h2
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne j n with rfl | hj
      · rw [ell2Basis_apply, lp.single_apply_self, lp.single_apply_self]
        field_simp
        linear_combination -h2 - Complex.I_mul_I
      · rw [ell2Basis_apply, lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ (by omega)]
        simp
  rw [h]
  filter_upwards [Lp.coeFn_smul (√2 : ℂ) (b (-n - 1)), hb' (-n - 1)] with t h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]

/-- The cosine of `2 π N t` and the sine of `2 π N t`, as the real and the imaginary part of the
character. -/
private theorem exists_cos_sin (N : ℕ) : ∃ c s : C(AddCircle (1 : ℝ), ℝ), c * c + s * s = 1 ∧
    ∀ t, (c t - Complex.I * s t : ℂ) = fourier (-N : ℤ) t := by
  refine ⟨⟨fun t ↦ (fourier (N : ℤ) t).re, by fun_prop⟩, ⟨fun t ↦ (fourier (N : ℤ) t).im,
    by fun_prop⟩, ContinuousMap.ext fun t ↦ ?_, fun t ↦ ?_⟩
  · have h : Complex.normSq (fourier (N : ℤ) t) = 1 := by
      rw [Complex.normSq_eq_norm_sq, fourier_apply, Circle.norm_coe, one_pow]
    exact h
  · rw [fourier_neg]
    refine Complex.ext ?_ ?_ <;> simp

/-- The operator `I • M c - M s` is a shift of the coordinates by `N`. -/
private theorem I_smul_turnMul_sub_apply {N : ℕ} {c s : C(AddCircle (1 : ℝ), ℝ)}
    (h : ∀ t, (c t - Complex.I * s t : ℂ) = fourier (-N : ℤ) t) (x : lp (fun _ : ℕ ↦ ℂ) 2)
    (j : ℕ) : (Complex.I • turnMul c x - turnMul s x) j = Complex.I * x (j + N) := by
  have h₀ : (turnFun (-turnMul s x) - Complex.I • turnFun (turnMul c x) : TurnL2) =ᵐ[volume]
      fun t ↦ -Complex.I * (fourier (-N : ℤ) t * turnFun x t) := by
    rw [map_neg]
    filter_upwards [turnFun_turnMul s x, turnFun_turnMul c x,
      Lp.coeFn_sub (-turnFun (turnMul s x)) (Complex.I • turnFun (turnMul c x)),
      Lp.coeFn_neg (turnFun (turnMul s x)), Lp.coeFn_smul Complex.I (turnFun (turnMul c x))]
      with t h₁ h₂ h₃ h₄ h₅
    rw [h₃, Pi.sub_apply, h₄, Pi.neg_apply, h₅, Pi.smul_apply, h₁, h₂, ← h, smul_eq_mul]
    linear_combination (-(s t : ℂ) * turnFun x t) * Complex.I_mul_I
  rw [sub_eq_neg_add, add_I_smul_apply, fourierCoeff_congr_volume h₀, fourierCoeff.const_mul,
    fourierCoeff_fourier_mul, sub_neg_eq_add, map_mul, map_neg, Complex.conj_I, neg_neg,
    mul_left_comm, ← Nat.cast_add, ← (isMajoranaVector_turnFun x).2]

private theorem tendsto_norm_I_smul_turnMul_sub {c s : ℕ → C(AddCircle (1 : ℝ), ℝ)}
    (h : ∀ N t, (c N t - Complex.I * s N t : ℂ) = fourier (-N : ℤ) t)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun N ↦ ‖Complex.I • turnMul (c N) x - turnMul (s N) x‖) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun N ↦ ‖Complex.I • turnMul (c N) x - turnMul (s N) x‖ ^ 2) atTop (𝓝 0) := by
    simp only [norm_sq_eq_tsum, I_smul_turnMul_sub_apply (h _), norm_mul, Complex.norm_I, one_mul]
    exact tendsto_sum_nat_add fun j ↦ ‖x j‖ ^ 2
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h₁

/-! ### The antilinear part -/

/-- The Fourier coefficients of a real function that is twice continuously differentiable. -/
private theorem exists_norm_fourierCoeff_le {m : C(AddCircle (1 : ℝ), ℝ)}
    (hm : ContDiff ℝ 2 fun t : ℝ ↦ m t) : ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      ‖fourierCoeff (fun t ↦ (m t : ℂ)) (N : ℤ)‖ ≤ C / N ^ 2 := by
  let a (t : ℝ) : ℂ := m t
  have ha : ContDiff ℝ 2 a := Complex.ofRealCLM.contDiff.comp hm
  have ha₁ : ContDiff ℝ 1 (deriv a) := ha.deriv' (n := 1)
  have hper : Function.Periodic a 1 := fun t ↦ by simp only [a, AddCircle.coe_add_period]
  have hder {f : ℝ → ℂ} (hf : Function.Periodic f 1) : Function.Periodic (deriv f) 1 := fun t ↦ by
    rw [← deriv_comp_add_const, funext hf]
  have hbdd {f : ℝ → ℂ} (hf : Function.Periodic f 1) (hc : Continuous f) :
      ∃ A, ∀ t, ‖f t‖ ≤ A := by
    obtain ⟨A, hA⟩ := (hf.isBounded_of_continuous one_ne_zero hc).exists_norm_le
    exact ⟨A, fun t ↦ hA _ ⟨t, rfl⟩⟩
  obtain ⟨A₀, h₀⟩ := hbdd hper ha.continuous
  obtain ⟨A₁, h₁⟩ := hbdd (hder hper) ha₁.continuous
  obtain ⟨A₂, h₂⟩ := hbdd (hder (hder hper)) (ha₁.continuous_deriv le_rfl)
  obtain ⟨C, hC⟩ := exists_norm_integral_mul_exp_le one_pos (max A₀ (max A₁ A₂)) 0
  refine ⟨C, fun N hN ↦ ?_⟩
  have h := hC a id ha contDiff_id hper (fun _ ↦ rfl)
    (fun t ↦ ⟨(h₀ t).trans (le_max_left _ _),
      (h₁ t).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h₂ t).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
    (fun t ↦ by simp) N 0 N N.cast_nonneg le_rfl hN (add_zero _)
  refine le_of_eq_of_le ?_ h
  have hreal : (fun t : AddCircle (1 : ℝ) ↦ conj (m t : ℂ)) = fun t ↦ (m t : ℂ) :=
    funext fun t ↦ Complex.conj_ofReal _
  rw [← hreal, fourierCoeff_conj, RCLike.norm_conj, fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [neg_neg, div_one, one_smul, zero_add, smul_eq_mul]
  refine congrArg _ (intervalIntegral.integral_congr fun t _ ↦ ?_)
  simp only [fourier_coe_apply, a]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private theorem summable_turnMul_antilinear {m : C(AddCircle (1 : ℝ), ℝ)}
    (hm : ContDiff ℝ 2 fun t : ℝ ↦ m t) :
    Summable fun n ↦ ‖turnMul m (ell2Basis ℕ n) +
      Complex.I • turnMul m (Complex.I • ell2Basis ℕ n)‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_norm_fourierCoeff_le hm
  have hcoord (n j : ℕ) : (turnMul m (ell2Basis ℕ n) +
      Complex.I • turnMul m (Complex.I • ell2Basis ℕ n)) j =
        2 * conj (fourierCoeff (fun t ↦ (m t : ℂ)) ((n + j + 1 : ℕ) : ℤ)) := by
    have h : (turnFun (turnMul m (ell2Basis ℕ n)) -
        Complex.I • turnFun (turnMul m (Complex.I • ell2Basis ℕ n)) : TurnL2) =ᵐ[volume]
          fun t ↦ (√2 : ℂ) * (fourier (-n - 1 : ℤ) t * m t) := by
      filter_upwards [turnFun_sub_I_smul n, turnFun_turnMul m (ell2Basis ℕ n),
        turnFun_turnMul m (Complex.I • ell2Basis ℕ n),
        Lp.coeFn_sub (turnFun (turnMul m (ell2Basis ℕ n)))
          (Complex.I • turnFun (turnMul m (Complex.I • ell2Basis ℕ n))),
        Lp.coeFn_smul Complex.I (turnFun (turnMul m (Complex.I • ell2Basis ℕ n))),
        Lp.coeFn_sub (turnFun (ell2Basis ℕ n)) (Complex.I • turnFun (Complex.I • ell2Basis ℕ n)),
        Lp.coeFn_smul Complex.I (turnFun (Complex.I • ell2Basis ℕ n))]
        with t h₁ h₂ h₃ h₄ h₅ h₆ h₇
      rw [h₆, Pi.sub_apply, h₇, Pi.smul_apply, smul_eq_mul] at h₁
      rw [h₄, Pi.sub_apply, h₅, Pi.smul_apply, smul_eq_mul, h₂, h₃]
      linear_combination (m t : ℂ) * h₁
    rw [add_I_smul_apply, fourierCoeff_congr_volume h, fourierCoeff.const_mul,
      fourierCoeff_fourier_mul, map_mul, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    congr 3
    push_cast
    ring
  have hsum : Summable fun p : ℕ × ℕ ↦ ‖(turnMul m (ell2Basis ℕ p.1) +
      Complex.I • turnMul m (Complex.I • ell2Basis ℕ p.1)) p.2‖ ^ 2 := by
    refine (summable_one_div_add_add_one_pow_four.mul_left (4 * C ^ 2)).of_nonneg_of_le
      (fun p ↦ sq_nonneg _) fun p ↦ ?_
    rw [hcoord, norm_mul, RCLike.norm_conj, Complex.norm_ofNat, mul_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hC _ (Nat.succ_pos _)) 2) (by norm_num)).trans_eq ?_
    rw [div_pow, ← pow_mul]
    ring
  simp only [norm_sq_eq_tsum]
  exact hsum.prod

/-! ### The rules -/

/-- The continuous real functions `m` of the turn act on the one-particle vectors of the real
fermion by symmetric bounded real-linear operators `M m`, multiplicatively and additively.

* `M m` does not enlarge the localisation, and it is multiplication by `r` on the vectors localised
  in a set on which `m` is `r`.
* For the cosine and the sine of `2 π N t` the operators are, for large `N`, nearly related by the
  imaginary unit.
* If `m` is twice continuously differentiable, the antilinear part of `M m` is Hilbert–Schmidt.

`module: split-rotation.exists` -/
theorem exists_turnMultiplication :
    ∃ M : C(AddCircle (1 : ℝ), ℝ) → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ x, M 1 x = x) ∧ (∀ m m' x, M (m * m') x = M m (M m' x)) ∧
      (∀ m m' x, M (m + m') x = M m x + M m' x) ∧
      (∀ m x y, inner ℝ (M m x) y = inner ℝ x (M m y)) ∧
      (∀ m S, ∀ x ∈ majoranaSpace S, M m x ∈ majoranaSpace S) ∧
      (∀ m S r, (∀ t, circleTurnPoint_periodic.lift t ∈ S → m t = r) →
        ∀ x ∈ majoranaSpace S, M m x = r • x) ∧
      (∃ c s : ℕ → C(AddCircle (1 : ℝ), ℝ), (∀ N, c N * c N + s N * s N = 1) ∧
        ∀ x, Tendsto (fun N ↦ ‖Complex.I • M (c N) x - M (s N) x‖) atTop (𝓝 0)) ∧
      ∀ m : C(AddCircle (1 : ℝ), ℝ), ContDiff ℝ 2 (fun t : ℝ ↦ m t) → Summable fun n ↦
        ‖M m (ell2Basis ℕ n) + Complex.I • M m (Complex.I • ell2Basis ℕ n)‖ ^ 2 := by
  choose c s h₁ h₂ using exists_cos_sin
  exact ⟨turnMul, turnMul_one, turnMul_mul, turnMul_add, inner_turnMul,
    fun m S x hx ↦ turnMul_mem m hx, fun m S r hm x hx ↦ turnMul_eq_smul hm hx,
    ⟨c, s, h₁, tendsto_norm_I_smul_turnMul_sub h₂⟩, fun m hm ↦ summable_turnMul_antilinear hm⟩

end CftAnyons
