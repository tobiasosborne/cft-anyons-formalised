/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CayleyDisc
public import CftAnyons.Defs.MobiusCover
public import Mathlib.Analysis.Fourier.AddCircle
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.ForMathlib.OneSubCpowSeries
import CftAnyons.ForMathlib.UnitDiscMobiusLift

/-!
# The covering group of the Möbius group on the characters of the circle

An element of the covering group with the lift `f` moves a function of the turn as a density of
weight one half. With `ζ = exp (2 π i t)` and `w = g · 0` the image of the character of a natural
number `n` is a product of `(1 - w / ζ) ^ (-1 / 2)`, the power `(ζ - w) ^ n` and a function that
extends to an analytic function on a neighbourhood of the closed disc. This is the part of
`module: ramond-vacuum-orbit.exists` on functions.
-/

public section

open Matrix
open scoped ComplexConjugate

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ

namespace mobiusCover

private theorem netCayley_circleTurnPoint (t : ℝ) :
    (netCayley (circleTurnPoint t) : ℂ) = Circle.exp (2 * Real.pi * t) :=
  congrArg _ (netCayley.apply_symm_apply _)

private theorem continuous_lift (g : mobiusCover) : Continuous fun s ↦ g.1.2 s := by
  simpa using (CircleDeg1Lift.toOrderIso g.1.2).continuous

/-- The lift `f` of an element of the covering group acts on `exp (2 π i t)` as the matrix acts on
the circle. `db: mobius-cover` -/
theorem exp_lift_mul (g : mobiusCover) (t : ℝ) :
    (Circle.exp (2 * Real.pi * g.1.2 t) : ℂ) *
        (conj (cayleyB g.1.1) * Circle.exp (2 * Real.pi * t) + conj (cayleyA g.1.1)) =
      cayleyA g.1.1 * Circle.exp (2 * Real.pi * t) + cayleyB g.1.1 := by
  have h := netCayley_smul_mul g.1.1 (circleTurnPoint t)
  have h' : ((g.1.1 : SL) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • circleTurnPoint t =
      circleTurnPoint (g.1.2 t) := toMobius_smul_circleTurnPoint g t
  rwa [h', netCayley_circleTurnPoint, netCayley_circleTurnPoint, add_comm (conj _)] at h

/-- The lift `f` of an element of the covering group is differentiable, and its derivative is
`|conj β z + conj α|⁻²` at `z = exp (2 π i t)`. `db: mobius-cover` -/
theorem hasDerivAt_lift (g : mobiusCover) (t : ℝ) :
    HasDerivAt (fun s ↦ g.1.2 s) (‖conj (cayleyB g.1.1) * Circle.exp (2 * Real.pi * t) +
      conj (cayleyA g.1.1)‖ ^ 2)⁻¹ t := by
  obtain ⟨φ, -, hφ⟩ := Complex.exists_hasDerivAt_lift_mobius (norm_sq_cayleyA_sub g.1.1)
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (hφ t).1.continuousAt
  obtain ⟨k, hk⟩ := exists_int_of_circleTurnPoint_comp_eq (continuous_lift g) hφc fun t ↦ by
    refine netCayley.injective (Circle.ext ?_)
    rw [netCayley_circleTurnPoint, netCayley_circleTurnPoint]
    refine mul_right_cancel₀ (discAct_denom_ne_zero g.1.1
      (Circle.norm_coe (Circle.exp (2 * Real.pi * t))).le) ?_
    rw [exp_lift_mul, (hφ t).2]
  rw [funext hk]
  exact (hφ t).1.add_const _

end mobiusCover

/-! ### The functions -/

local notation "𝕋" => AddCircle (1 : ℝ)

/-- The identity behind the transport of the characters, for the numbers `z = exp (2 π i t)` and
`ζ = exp (2 π i f t)`. -/
private theorem transport_identity {A B z ζ w κ : ℂ} (hAB : ‖A‖ ^ 2 - ‖B‖ ^ 2 = 1)
    (h : ζ * (conj B * z + conj A) = A * z + B) (hζ : ‖ζ‖ = 1) (hw : w = B / conj A)
    (hw₁ : ‖w‖ < 1) (hκ : κ = (1 - conj w * ζ) ^ (-1 / 2 : ℂ)) (n : ℕ) :
    z ^ n = (√((‖conj B * z + conj A‖ ^ 2)⁻¹) : ℝ) *
      (((‖A‖ : ℂ)⁻¹ * (conj A / A) ^ n) *
        ((1 - w * conj ζ) ^ (-1 / 2 : ℂ) * κ * (ζ - w) ^ n * κ ^ (2 * n))) := by
  have hAB' : A * conj A - B * conj B = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast hAB
  have hA : A ≠ 0 := by
    rintro rfl
    nlinarith [norm_zero (E := ℂ), sq_nonneg ‖B‖]
  have hA' : conj A ≠ 0 := (map_ne_zero _).mpr hA
  set D := conj B * z + conj A with hD
  have h₁ : (A - conj B * ζ) * D = 1 := by linear_combination -conj B * h + hAB' + A * hD
  have hD₀ : D ≠ 0 := right_ne_zero_of_mul_eq_one h₁
  have hw' : conj w * A = conj B := by
    rw [hw, map_div₀, Complex.conj_conj, div_mul_cancel₀ _ hA]
  have h₂ : (1 - conj w * ζ) * (A * D) = 1 := by
    linear_combination h₁ - ζ * D * hw'
  have hre : 0 < (1 - conj w * ζ).re := by
    have := (Complex.re_le_norm (conj w * ζ)).trans_lt
      (by rwa [norm_mul, hζ, mul_one, RCLike.norm_conj] : ‖conj w * ζ‖ < 1)
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hκ₂ : κ ^ 2 = A * D := by
    rw [hκ, ← Complex.cpow_nat_mul]
    norm_num
    rw [Complex.cpow_neg_one]
    exact inv_eq_of_mul_eq_one_right h₂
  have hκ' : (1 - w * conj ζ) ^ (-1 / 2 : ℂ) = conj κ := by
    have harg : (1 - conj w * ζ).arg ≠ Real.pi := fun h ↦ by
      rw [Complex.arg_eq_pi_iff] at h
      exact hre.not_gt h.1
    have := Complex.conj_cpow _ (-1 / 2 : ℂ) harg
    rwa [map_sub, map_one, map_mul, Complex.conj_conj, map_div₀, map_neg, map_one,
      Complex.conj_ofNat, ← hκ] at this
  have h₃ : (1 - w * conj ζ) ^ (-1 / 2 : ℂ) * κ = ‖A‖ * ‖D‖ := by
    rw [hκ', mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← norm_pow, hκ₂, norm_mul,
      Complex.ofReal_mul]
  have h₄ : conj A / A * (ζ - w) * κ ^ 2 = z := by
    rw [hκ₂, hw]
    field_simp
    linear_combination conj A * h - B * hD + z * hAB'
  have hn : (‖A‖ : ℂ) ≠ 0 := by simpa using hA
  have hn' : (‖D‖ : ℂ) ≠ 0 := by simpa using hD₀
  rw [h₃, Real.sqrt_inv, Real.sqrt_sq (norm_nonneg D), ← h₄, mul_pow, mul_pow, ← pow_mul,
    Complex.ofReal_inv]
  field_simp

/-- A closed subspace that contains `e (ζ - w) ^ (j + 1)` for all `j` contains `e (ζ - w) q` for
every uniform limit `q` of polynomials in `ζ - w`. -/
private theorem mul_mem_of_mem_topologicalClosure {Z : Submodule ℂ C(𝕋, ℂ)}
    (hZ : IsClosed (Z : Set C(𝕋, ℂ))) {e x q : C(𝕋, ℂ)} (he : ∀ j : ℕ, e * x ^ (j + 1) ∈ Z)
    (hq : q ∈ (Algebra.adjoin ℂ {x}).topologicalClosure) : e * x * q ∈ Z := by
  have hcl : IsClosed {q : C(𝕋, ℂ) | e * x * q ∈ Z} :=
    hZ.preimage (continuous_const.mul continuous_id)
  refine closure_minimal (fun q hq ↦ ?_) hcl hq
  rw [SetLike.mem_coe, Algebra.adjoin_singleton_eq_range_aeval] at hq
  obtain ⟨p, rfl⟩ := hq
  change e * x * Polynomial.aeval x p ∈ Z
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Z.sum_mem fun i _ ↦ ?_
  rw [mul_smul_comm, mul_assoc, ← pow_succ']
  exact Z.smul_mem _ (he i)

/-- **The characters moved by the covering group.** Let `w = g · 0` and
`e₀ = (1 - w / ζ) ^ (-1 / 2)`, and let `Z` be a closed subspace of the continuous functions of the
turn that contains `e₀ (ζ - w) ^ (j + 1)` for all `j`. The function `G n`, into which `g` moves the
character of `n` with weight one half, lies in `Z` for `n ≥ 1`, and `G 0 - e₀` lies in `Z`. -/
theorem exists_fourier_eq_sqrt_deriv_mul (g : mobiusCover) {Z : Submodule ℂ C(𝕋, ℂ)}
    (hZ : IsClosed (Z : Set C(𝕋, ℂ))) {e₀ : C(𝕋, ℂ)}
    (he₀ : ∀ t, e₀ t = (1 - discAct g.1.1 0 * fourier (-1) t) ^ (-1 / 2 : ℂ))
    (he : ∀ j : ℕ, e₀ * (fourier 1 - .const _ (discAct g.1.1 0)) ^ (j + 1) ∈ Z) :
    ∃ G : ℕ → C(𝕋, ℂ), (∀ (n : ℕ) (t : ℝ), fourier (n : ℤ) (t : 𝕋) =
        √(deriv (fun s ↦ g.1.2 s) t) * G n ((g.1.2 t : ℝ) : 𝕋)) ∧
      G 0 - e₀ ∈ Z ∧ ∀ n, G (n + 1) ∈ Z := by
  have hAB := norm_sq_cayleyA_sub g.1.1
  have hexp := mobiusCover.exp_lift_mul g
  have hder := mobiusCover.hasDerivAt_lift g
  have hw₁ : ‖discAct g.1.1 0‖ < 1 := norm_discAct_lt_one g.1.1 (by simp)
  have hw : discAct g.1.1 0 = cayleyB g.1.1 / conj (cayleyA g.1.1) := by simp [discAct]
  generalize discAct g.1.1 0 = w at *
  generalize cayleyA g.1.1 = A at *
  generalize cayleyB g.1.1 = B at *
  set x : C(𝕋, ℂ) := fourier 1 - .const _ w with hx
  set P := (Algebra.adjoin ℂ {x}).topologicalClosure with hP
  have hmem {q} (hq : q ∈ P) : e₀ * x * q ∈ Z := mul_mem_of_mem_topologicalClosure hZ he hq
  have hPcl : IsClosed (P : Set C(𝕋, ℂ)) := Subalgebra.isClosed_topologicalClosure _
  have hxP : x ∈ P := Subalgebra.le_topologicalClosure _ (Algebra.self_mem_adjoin_singleton ℂ x)
  have hone : (ContinuousMap.const _ w : C(𝕋, ℂ)) = w • 1 := by ext; simp
  have hζP : (fourier 1 : C(𝕋, ℂ)) ∈ P := by
    rw [← sub_add_cancel (fourier 1 : C(𝕋, ℂ)) (.const _ w), hone]
    exact P.add_mem (hone ▸ hxP) (P.smul_mem P.one_mem w)
  -- The function `(1 - conj w ζ) ^ (-1 / 2)` as a uniform limit of polynomials.
  obtain ⟨c, hc₀, hc⟩ := Complex.exists_coeff_one_sub_cpow (-1 / 2)
  obtain ⟨κ, hκ, hκt⟩ := ContinuousMap.exists_hasSum_one_sub_cpow hc₀ hc
    (x := conj w • (fourier 1 : C(𝕋, ℂ)))
    (by rwa [norm_smul, RCLike.norm_conj, fourier_norm, mul_one])
  have hκP : κ ∈ P := hPcl.mem_of_tendsto hκ <| .of_forall fun s ↦
    P.sum_mem fun k _ ↦ P.smul_mem (P.pow_mem (P.smul_mem hζP _) k) _
  have hκw : HasSum (fun k ↦ c k * (conj w * w) ^ k) (‖A‖ : ℂ) := by
    have hA₀ : 0 < ‖A‖ := by nlinarith [norm_nonneg A, sq_nonneg ‖B‖]
    have h₁ : (1 : ℂ) - conj w * w = (((‖A‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.conj_mul', hw, norm_div, RCLike.norm_conj]
      norm_cast
      field_simp
      linarith
    have h₂ : ((1 : ℂ) - conj w * w) ^ (-1 / 2 : ℂ) = ‖A‖ := by
      rw [h₁, show (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), Real.rpow_neg (by positivity),
        Real.inv_rpow (by positivity), inv_inv, ← Real.sqrt_eq_rpow, Real.sqrt_sq hA₀.le]
    rw [← h₂]
    refine Complex.hasSum_one_sub_cpow hc₀ hc ?_
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg w]
  have hpow (k : ℕ) : e₀ * (fourier 1 ^ k - w ^ k • 1) ∈ Z := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ : e₀ * (fourier 1 ^ (k + 1) - w ^ (k + 1) • 1) =
          e₀ * x * fourier 1 ^ k + w • (e₀ * (fourier 1 ^ k - w ^ k • 1)) := by
        ext t
        simp [hx]
        ring
      rw [h₁]
      exact Z.add_mem (hmem (P.pow_mem hζP k)) (Z.smul_mem w ih)
  have hκZ : e₀ * (κ - (‖A‖ : ℂ) • 1) ∈ Z := by
    refine hZ.mem_of_tendsto ((hκ.sub (hκw.smul_const (1 : C(𝕋, ℂ)))).mul_left e₀)
      (.of_forall fun s ↦ Z.sum_mem fun k _ ↦ ?_)
    have h₁ : e₀ * (c k • (conj w • fourier 1) ^ k - (c k * (conj w * w) ^ k) • 1) =
        (c k * conj w ^ k) • (e₀ * (fourier 1 ^ k - w ^ k • 1)) := by
      ext t
      simp
      ring
    rw [h₁]
    exact Z.smul_mem _ (hpow k)
  have hnA : (‖A‖ : ℂ) ≠ 0 := by
    norm_cast
    nlinarith [norm_nonneg A, sq_nonneg ‖B‖]
  refine ⟨fun n ↦ ((‖A‖ : ℂ)⁻¹ * (conj A / A) ^ n) • (e₀ * κ * x ^ n * κ ^ (2 * n)),
    fun n t ↦ ?_, ?_, fun n ↦ ?_⟩
  · have hz (s : ℝ) : (fourier 1 (s : 𝕋) : ℂ) = Circle.exp (2 * Real.pi * s) := by
      rw [fourier_one, AddCircle.toCircle_apply_mk, div_one]
    have hzn : (fourier (n : ℤ) (t : 𝕋) : ℂ) = fourier 1 (t : 𝕋) ^ n := by
      rw [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow, fourier_one]
    rw [hzn, (hder t).deriv]
    have h₁ := transport_identity hAB (hexp t) (Circle.norm_coe _) hw hw₁ rfl n
    simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply, hx,
      ContinuousMap.sub_apply, ContinuousMap.const_apply, he₀, hκt, fourier_neg, smul_eq_mul, hz]
    exact h₁
  · have h₁ : ((‖A‖ : ℂ)⁻¹ * (conj A / A) ^ 0) • (e₀ * κ * x ^ 0 * κ ^ (2 * 0)) - e₀ =
        (‖A‖ : ℂ)⁻¹ • (e₀ * (κ - (‖A‖ : ℂ) • 1)) := by
      ext t
      simp
      field_simp
    rw [h₁]
    exact Z.smul_mem _ hκZ
  · have h₁ : e₀ * κ * x ^ (n + 1) * κ ^ (2 * (n + 1)) =
        e₀ * x * (κ * x ^ n * κ ^ (2 * (n + 1))) := by ring
    change ((‖A‖ : ℂ)⁻¹ * (conj A / A) ^ (n + 1)) •
      (e₀ * κ * x ^ (n + 1) * κ ^ (2 * (n + 1))) ∈ Z
    rw [h₁]
    exact Z.smul_mem _ (hmem (P.mul_mem (P.mul_mem hκP (P.pow_mem hxP n)) (P.pow_mem hκP _)))

end CftAnyons
