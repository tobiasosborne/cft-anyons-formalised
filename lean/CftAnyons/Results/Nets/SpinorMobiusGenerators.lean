/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.MobiusAction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CftAnyons.ForMathlib.FourierHilbertBasisVolume
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SpinorMobius
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.ContinuousMap.Units

/-!
# The generators of the one-particle representation of the real fermion

The representation of `SL(2, ℝ)` on the one-particle space `ℓ²(ℕ)` that moves the localised
subspaces is differentiable at the unit vectors. The derivatives are those of the operators
`L 0`, `L 1`, `L (-1)` on the one-particle vectors.
-/

@[expose] public section

open AddCircle MeasureTheory
open scoped ComplexConjugate

namespace CftAnyons

section algebra

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- The derivative of the inverse in a commutative Banach algebra. -/
private theorem hasDerivAt_ringInverse {G : ℝ → B} {G' y : B} {x : ℝ} (hG : HasDerivAt G G' x)
    (hy : G x * y = 1) : HasDerivAt (fun t ↦ Ring.inverse (G t)) (-(y ^ 2 * G')) x := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ)
    (Units.mkOfMulEqOne (G x) y hy)).comp_hasDerivAt x hG
  refine h.congr_deriv ?_
  change -(y * G' * y) = _
  ring

/-- The derivative of `N ^ n * M ^ (-n - 1) + M ^ n * N ^ (-n - 1)` at a point where `M = 1` and
`N` has the inverse `y`. -/
private theorem hasDerivAt_pow_mul_ringInverse {M N : ℝ → B} {M' N' y : B} {x : ℝ}
    (hM : HasDerivAt M M' x) (hN : HasDerivAt N N' x) (hM₁ : M x = 1) (hy : N x * y = 1) (n : ℕ) :
    HasDerivAt
      (fun t ↦ N t ^ n * Ring.inverse (M t) ^ (n + 1) + M t ^ n * Ring.inverse (N t) ^ (n + 1))
      (n * N x ^ (n - 1) * N' - (n + 1) * N x ^ n * M' +
        n * y ^ (n + 1) * M' - (n + 1) * y ^ (n + 2) * N') x := by
  have hNy : Ring.inverse (N x) = y :=
    Ring.inverse_unit (Units.mkOfMulEqOne (N x) y hy)
  have hMi := hasDerivAt_ringInverse hM (y := 1) (by rw [hM₁, mul_one])
  have h := ((hN.fun_pow n).fun_mul (hMi.fun_pow (n + 1))).fun_add
    ((hM.fun_pow n).fun_mul ((hasDerivAt_ringInverse hN hy).fun_pow (n + 1)))
  refine h.congr_deriv ?_
  rw [hNy, hM₁, Ring.inverse_one]
  simp only [one_pow, mul_one, one_mul, Nat.add_sub_cancel]
  push_cast
  ring

end algebra

/-- The class of a continuous function in the functions of the turn. -/
private noncomputable def cls : C(AddCircle (1 : ℝ), ℂ) →L[ℝ] TurnL2 :=
  ContinuousMap.toLp 2 volume ℝ

private theorem coeFn_cls (G : C(AddCircle (1 : ℝ), ℂ)) : ∀ᵐ t, cls G t = G t :=
  ContinuousMap.coeFn_toLp volume G

/-- The function of a multiple of the unit vector at `n`. -/
private theorem apply_smul_single {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}
    (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f) (n : ℕ) (ρ : ℂ) :
    ι (ρ • lp.single 2 n 1) =
      cls ((√2 : ℂ)⁻¹ • (conj ρ • fourier (n : ℤ) + ρ • fourier (-n - 1 : ℤ))) := by
  obtain ⟨b, hb, hbe⟩ := exists_hilbertBasis_ae_eq_fourier
  have hcls : cls ((√2 : ℂ)⁻¹ • (conj ρ • fourier (n : ℤ) + ρ • fourier (-n - 1 : ℤ))) =
      (√2 : ℂ)⁻¹ • (conj ρ • b n + ρ • b (-n - 1)) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cls ((√2 : ℂ)⁻¹ • (conj ρ • fourier (n : ℤ) + ρ • fourier (-n - 1 : ℤ))),
      hbe n, hbe (-n - 1), Lp.coeFn_smul (√2 : ℂ)⁻¹ (conj ρ • b n + ρ • b (-n - 1)),
      Lp.coeFn_add (conj ρ • b n) (ρ • b (-n - 1)), Lp.coeFn_smul (conj ρ) (b n),
      Lp.coeFn_smul ρ (b (-n - 1))] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁, h₄, Pi.smul_apply, h₅, Pi.add_apply, h₆, h₇, Pi.smul_apply, Pi.smul_apply, h₂, h₃]
    rfl
  rw [hcls]
  refine b.repr.injective ?_
  have h := (hι _ (ρ • lp.single 2 n 1)).mpr rfl
  have hs (m : ℕ) : (ρ • lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℂ) 2) m = if m = n then ρ else 0 := by
    rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  ext k
  rw [hb, map_smul b.repr, map_add b.repr, map_smul b.repr, map_smul b.repr, b.repr_self,
    b.repr_self, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
    lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, lp.single_apply, lp.single_apply, Pi.single_apply,
    Pi.single_apply]
  simp only [smul_eq_mul]
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, k = m ∨ k = -m - 1 := by
    obtain hk | hk := le_or_gt 0 k
    · exact ⟨k.toNat, .inl (by omega)⟩
    · exact ⟨(-k - 1).toNat, .inr (by omega)⟩
  · rw [h.fourierCoeff_natCast, hs, ite_eq_right (show ¬(m : ℤ) = -n - 1 by omega)]
    by_cases hm : m = n <;> simp [hm, div_eq_inv_mul]
  · rw [h.fourierCoeff_neg_sub_one, hs, ite_eq_right (show ¬(-m - 1 : ℤ) = n by omega)]
    by_cases hm : m = n <;> simp [hm, div_eq_inv_mul]

/-- A real-linear isometry of `ℓ²(ℕ)` reflects derivatives. -/
private theorem hasDerivAt_of_isometry {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}
    {y : ℝ → lp (fun _ : ℕ ↦ ℂ) 2} {Y : lp (fun _ : ℕ ↦ ℂ) 2} {x : ℝ}
    (h : HasDerivAt (fun t ↦ ι (y t)) (ι Y) x) : HasDerivAt y Y x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  rw [ι.isometry.isEmbedding.tendsto_nhds_iff]
  refine h.congr fun t ↦ ?_
  rw [Function.comp_apply, map_smul, map_sub]

section coefficients

variable {g : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ} {p q r : ℝ}

/-- The coefficient `α` of the inverse of a matrix. -/
private noncomputable def coeffA (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  ⟨(g⁻¹ 0 0 + g⁻¹ 1 1) / 2, (g⁻¹ 0 1 - g⁻¹ 1 0) / 2⟩

/-- The coefficient `β` of the inverse of a matrix. -/
private noncomputable def coeffB (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  ⟨(g⁻¹ 1 1 - g⁻¹ 0 0) / 2, (g⁻¹ 0 1 + g⁻¹ 1 0) / 2⟩

private theorem coeffA_eq (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    coeffA g = (((g 1 1 + g 0 0) / 2 : ℝ) : ℂ) + (((g 1 0 - g 0 1) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [coeffA, Matrix.SpecialLinearGroup.SL2_inv_expl, ← Complex.mk_eq_add_mul_I]
  congr 1
  change (-g 0 1 - -g 1 0) / 2 = _
  ring

private theorem coeffB_eq (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    coeffB g = (((g 0 0 - g 1 1) / 2 : ℝ) : ℂ) + ((-(g 0 1 + g 1 0) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [coeffB, Matrix.SpecialLinearGroup.SL2_inv_expl, ← Complex.mk_eq_add_mul_I]
  congr 1
  change (-g 0 1 + -g 1 0) / 2 = _
  ring

private theorem norm_coeffB_lt (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ‖coeffB g‖ < ‖coeffA g‖ := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, coeffA_eq, coeffB_eq, Complex.normSq_add_mul_I,
    Complex.normSq_add_mul_I]
  nlinarith

private theorem hasDerivAt_coeffA (h₀ : HasDerivAt (fun t ↦ g t 0 0) p 0)
    (h₁ : HasDerivAt (fun t ↦ g t 0 1) q 0) (h₂ : HasDerivAt (fun t ↦ g t 1 0) r 0)
    (h₃ : HasDerivAt (fun t ↦ g t 1 1) (-p) 0) :
    HasDerivAt (fun t ↦ coeffA (g t)) ((-(q - r) / 2 : ℝ) * Complex.I) 0 := by
  simp only [coeffA_eq]
  refine (((h₃.fun_add h₀).div_const 2).ofReal_comp.fun_add
    (((h₂.fun_sub h₁).div_const 2).ofReal_comp.mul_const Complex.I)).congr_deriv ?_
  push_cast
  ring

private theorem hasDerivAt_coeffB (h₀ : HasDerivAt (fun t ↦ g t 0 0) p 0)
    (h₁ : HasDerivAt (fun t ↦ g t 0 1) q 0) (h₂ : HasDerivAt (fun t ↦ g t 1 0) r 0)
    (h₃ : HasDerivAt (fun t ↦ g t 1 1) (-p) 0) :
    HasDerivAt (fun t ↦ coeffB (g t)) (p - ((q + r) / 2 : ℝ) * Complex.I) 0 := by
  simp only [coeffB_eq]
  refine (((h₀.fun_sub h₃).div_const 2).ofReal_comp.fun_add
    (((h₁.fun_add h₂).fun_neg.div_const 2).ofReal_comp.mul_const Complex.I)).congr_deriv ?_
  push_cast
  ring

end coefficients

/-- The function `a z + b` of the turn, with `z = exp (2 π i t)`. -/
private noncomputable def lin (a b : ℂ) : C(AddCircle (1 : ℝ), ℂ) := a • fourier 1 + b • 1

private theorem lin_apply (a b : ℂ) (t : AddCircle (1 : ℝ)) : lin a b t = a * fourier 1 t + b := by
  simp [lin]

private theorem lin_ne_zero {a b : ℂ} (h : ‖a‖ ≠ ‖b‖) (t : AddCircle (1 : ℝ)) : lin a b t ≠ 0 := by
  rw [lin_apply]
  intro h₀
  apply h
  rw [← norm_neg b, ← eq_neg_of_add_eq_zero_left h₀, norm_mul, fourier_apply, Circle.norm_coe,
    mul_one]

private theorem hasDerivAt_lin {a b : ℝ → ℂ} {a' b' : ℂ} {x : ℝ} (ha : HasDerivAt a a' x)
    (hb : HasDerivAt b b' x) : HasDerivAt (fun t ↦ lin (a t) (b t)) (lin a' b') x :=
  (ha.smul_const _).fun_add (hb.smul_const _)

private theorem ringInverse_apply {G : C(AddCircle (1 : ℝ), ℂ)} (h : ∀ t, G t ≠ 0)
    (t : AddCircle (1 : ℝ)) : Ring.inverse G t = (G t)⁻¹ := by
  have h₁ := Ring.mul_inverse_cancel G ((ContinuousMap.isUnit_iff_forall_ne_zero G).mpr h)
  exact eq_inv_of_mul_eq_one_right (congrArg (fun F : C(AddCircle (1 : ℝ), ℂ) ↦ F t) h₁)

/-- The formula of `exists_spinor_mobius_single` in terms of inverses in the algebra of continuous
functions. -/
private theorem formula_eq {a b : ℂ} (h : ‖b‖ < ‖a‖) (n : ℕ) (t : AddCircle (1 : ℝ)) :
    (√2 * (conj b * fourier 1 t + conj a))⁻¹ *
        (((a * fourier 1 t + b) / (conj b * fourier 1 t + conj a)) ^ n +
          (((a * fourier 1 t + b) / (conj b * fourier 1 t + conj a)) ^ (n + 1))⁻¹) =
      ((√2 : ℂ)⁻¹ • (lin a b ^ n * Ring.inverse (lin (conj b) (conj a)) ^ (n + 1) +
        lin (conj b) (conj a) ^ n * Ring.inverse (lin a b) ^ (n + 1))) t := by
  have hN := lin_ne_zero h.ne'
  have hM := lin_ne_zero (a := conj b) (b := conj a) (by simpa using h.ne)
  simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, ringInverse_apply hN, ringInverse_apply hM, smul_eq_mul,
    ← lin_apply]
  have hN := hN t
  have hM := hM t
  generalize lin a b t = N at *
  generalize lin (conj b) (conj a) t = M at *
  rw [div_pow, div_pow, inv_div, mul_inv, mul_assoc, inv_pow, inv_pow]
  congr 1
  field_simp
  ring

private theorem fourier_eq_pow (n : ℕ) (t : AddCircle (1 : ℝ)) :
    fourier (n : ℤ) t = (fourier 1 t : ℂ) ^ n := by
  simp only [fourier_apply, natCast_zsmul, one_smul, toCircle_nsmul, Circle.coe_pow]

private theorem fourier_eq_pow_neg (n : ℕ) (t : AddCircle (1 : ℝ)) :
    fourier (-n - 1 : ℤ) t = (fourier (-1) t : ℂ) ^ (n + 1) := by
  rw [show (-n - 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, fourier_neg, fourier_eq_pow,
    fourier_neg, map_pow]

/-- The derivative of the function of the image of the unit vector is the function of the vector in
`exists_spinor_mobius_hasDerivAt`. -/
private theorem deriv_eq (p s d : ℝ) (n : ℕ) :
    ((√2 : ℂ)⁻¹ • (conj (Complex.I * ((d : ℂ) * (n + 1 / 2))) • fourier (n : ℤ) +
        (Complex.I * ((d : ℂ) * (n + 1 / 2))) • fourier (-n - 1 : ℤ)) +
      (√2 : ℂ)⁻¹ • (conj (Complex.I * (((s : ℂ) - p * Complex.I) * n)) • fourier ((n - 1 : ℕ) : ℤ) +
        (Complex.I * (((s : ℂ) - p * Complex.I) * n)) • fourier (-(n - 1 : ℕ) - 1 : ℤ)) +
      (√2 : ℂ)⁻¹ • (conj (Complex.I * (((s : ℂ) + p * Complex.I) * (n + 1))) •
          fourier ((n + 1 : ℕ) : ℤ) +
        (Complex.I * (((s : ℂ) + p * Complex.I) * (n + 1))) • fourier (-(n + 1 : ℕ) - 1 : ℤ)) :
        C(AddCircle (1 : ℝ), ℂ)) =
    (√2 : ℂ)⁻¹ • ((n : C(AddCircle (1 : ℝ), ℂ)) * fourier 1 ^ (n - 1) *
          lin ((-d / 2 : ℝ) * Complex.I) (p - (s : ℝ) * Complex.I) -
        ((n : C(AddCircle (1 : ℝ), ℂ)) + 1) * fourier 1 ^ n *
          lin (conj (p - (s : ℝ) * Complex.I)) (conj ((-d / 2 : ℝ) * Complex.I)) +
        (n : C(AddCircle (1 : ℝ), ℂ)) * fourier (-1) ^ (n + 1) *
          lin (conj (p - (s : ℝ) * Complex.I)) (conj ((-d / 2 : ℝ) * Complex.I)) -
        ((n : C(AddCircle (1 : ℝ), ℂ)) + 1) * fourier (-1) ^ (n + 2) *
          lin ((-d / 2 : ℝ) * Complex.I) (p - (s : ℝ) * Complex.I)) := by
  ext t
  have hz : (fourier 1 t : ℂ) * fourier (-1) t = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.natCast_apply,
    ContinuousMap.one_apply, lin_apply, fourier_eq_pow, fourier_eq_pow_neg, smul_eq_mul, map_mul,
    map_add, map_sub, map_natCast, map_one, map_div₀, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal]
  generalize (fourier 1 t : ℂ) = z at hz ⊢
  generalize (fourier (-1) t : ℂ) = y at hz ⊢
  have hy (k : ℕ) : y ^ (k + 1) * z = y ^ k := by
    rw [pow_succ, mul_assoc, mul_comm y, hz, mul_one]
  have hI := Complex.I_sq
  push_cast
  obtain _ | n := n
  · simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, zero_mul, mul_zero]
    linear_combination (√2 : ℂ)⁻¹ * p * (z + y ^ 2) * hI +
      (√2 : ℂ)⁻¹ * (-d / 2 * Complex.I) * hy 1
  · simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination (√2 : ℂ)⁻¹ * p * ((n + 2) * (z ^ (n + 2) + y ^ (n + 3)) -
        (n + 1) * (z ^ n + y ^ (n + 1))) * hI -
      (√2 : ℂ)⁻¹ * (n + 1) * (p + s * Complex.I) * hy (n + 1) +
      (√2 : ℂ)⁻¹ * (n + 2) * (-d / 2 * Complex.I) * hy (n + 2)

/-- There is a strongly continuous homomorphism `u` of `SL(2, ℝ)` into the unitary group of `ℓ²(ℕ)`
that maps `-1` to `-1` and moves the localised one-particle subspaces as the Möbius group moves the
points of the circle, with the following derivatives. If a curve `g` in `SL(2, ℝ)` with `g 0 = 1`
has the derivative with the rows `(p, q)` and `(r, -p)` at `0`, then the derivative of
`t ↦ u (g t) δₙ` at `0` is
`i ((q - r) (n + 1 / 2) δₙ + ((q + r) / 2 - i p) n δₙ₋₁ + ((q + r) / 2 + i p) (n + 1) δₙ₊₁)`.
`module: spinor-generators.main` -/
theorem exists_spinor_mobius_hasDerivAt : ∃ u : Matrix.SpecialLinearGroup (Fin 2) ℝ →*
      unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
    (u (-1) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = -1 ∧
    (∀ x, Continuous fun g ↦ (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
      (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x ∈
        majoranaSpace ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) ↔
          x ∈ majoranaSpace S) ∧
    ∀ (g : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ) (p q r : ℝ), g 0 = 1 →
      HasDerivAt (fun t ↦ g t 0 0) p 0 → HasDerivAt (fun t ↦ g t 0 1) q 0 →
      HasDerivAt (fun t ↦ g t 1 0) r 0 → HasDerivAt (fun t ↦ g t 1 1) (-p) 0 → ∀ n : ℕ,
      HasDerivAt (fun t ↦ (u (g t) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
          (lp.single 2 n 1))
        (Complex.I • ((((q - r : ℝ) : ℂ) * (n + 1 / 2)) • lp.single 2 n 1 +
          ((((q + r) / 2 : ℝ) - p * Complex.I) * n) • lp.single 2 (n - 1) 1 +
          ((((q + r) / 2 : ℝ) + p * Complex.I) * (n + 1)) • lp.single 2 (n + 1) 1)) 0 := by
  obtain ⟨u, hneg, hcont, hloc, hsingle⟩ := exists_spinor_mobius_single
  obtain ⟨ι, hι, -⟩ := exists_isMajoranaVector_iff
  refine ⟨u, hneg, hcont, hloc, fun g p q r hg h₀ h₁ h₂ h₃ n ↦ hasDerivAt_of_isometry (ι := ι) ?_⟩
  have hA := hasDerivAt_coeffA h₀ h₁ h₂ h₃
  have hB := hasDerivAt_coeffB h₀ h₁ h₂ h₃
  have hA' : HasDerivAt (fun t ↦ conj (coeffA (g t))) _ 0 := hA.star
  have hB' : HasDerivAt (fun t ↦ conj (coeffB (g t))) _ 0 := hB.star
  have hA₀ : coeffA (g 0) = 1 := by simp [coeffA_eq, hg]
  have hB₀ : coeffB (g 0) = 0 := by simp [coeffB_eq, hg]
  have hM₀ : lin (conj (coeffB (g 0))) (conj (coeffA (g 0))) = 1 := by simp [lin, hA₀, hB₀]
  have hN₀ : lin (coeffA (g 0)) (coeffB (g 0)) = fourier 1 := by simp [lin, hA₀, hB₀]
  have h := (hasDerivAt_pow_mul_ringInverse (hasDerivAt_lin hB' hA') (hasDerivAt_lin hA hB)
    hM₀ (y := fourier (-1)) (by
      rw [hN₀]
      ext t
      rw [ContinuousMap.mul_apply, ← fourier_add, add_neg_cancel, fourier_zero,
        ContinuousMap.one_apply]) n).fun_const_smul (√2 : ℂ)⁻¹
  have h' := cls.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  refine (h'.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · refine Lp.ext ?_
    filter_upwards [hsingle (g t) _ _ rfl rfl n _ ((hι _ _).mpr rfl), coeFn_cls
      ((√2 : ℂ)⁻¹ • (lin (coeffA (g t)) (coeffB (g t)) ^ n *
          Ring.inverse (lin (conj (coeffB (g t))) (conj (coeffA (g t)))) ^ (n + 1) +
        lin (conj (coeffB (g t))) (conj (coeffA (g t))) ^ n *
          Ring.inverse (lin (coeffA (g t)) (coeffB (g t))) ^ (n + 1)))] with s hs₁ hs₂
    exact hs₁.trans ((formula_eq (norm_coeffB_lt (g t)) n s).trans hs₂.symm)
  · rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, map_add, map_add,
      apply_smul_single hι, apply_smul_single hι, apply_smul_single hι, ← map_add, ← map_add,
      deriv_eq, hN₀]
    rfl

end CftAnyons
