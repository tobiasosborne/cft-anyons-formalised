/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FourierCorrelation
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Fourier coefficients of functions with an antiperiodic real form

A square integrable function `f` on the circle satisfies `conj (f t) = fourier 1 t * f t` almost
everywhere, that is, `exp (π i t / T) * f t` is real, if and only if its Fourier coefficients
satisfy `c (-n - 1) = conj (c n)`. Such a family of coefficients is determined by its values at the
natural numbers, which gives a real-linear isometry of `ℓ²(ℕ)` into `ℓ²(ℤ)`.
-/

@[expose] public section

open AddCircle MeasureTheory
open scoped ComplexConjugate

section coefficients

variable {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℂ}

/-- The Fourier coefficients of the complex conjugate of a function. -/
theorem fourierCoeff_conj (f : AddCircle T → ℂ) (n : ℤ) :
    fourierCoeff (fun t ↦ conj (f t)) n = conj (fourierCoeff f (-n)) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  simp

/-- Multiplication by a character shifts the Fourier coefficients. -/
theorem fourierCoeff_fourier_mul (m : ℤ) (f : AddCircle T → ℂ) (n : ℤ) :
    fourierCoeff (fun t ↦ fourier m t * f t) n = fourierCoeff f (n - m) := by
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← fourier_add, neg_sub, neg_add_eq_sub]

/-- Two square integrable functions with the same Fourier coefficients agree almost everywhere. -/
theorem MeasureTheory.MemLp.ae_eq_of_fourierCoeff_eq (hf : MemLp f 2 AddCircle.haarAddCircle)
    (hg : MemLp g 2 AddCircle.haarAddCircle) (h : ∀ n, fourierCoeff f n = fourierCoeff g n) :
    f =ᵐ[AddCircle.haarAddCircle] g := by
  rw [← MemLp.toLp_eq_toLp_iff hf hg]
  apply fourierBasis.repr.injective
  ext n
  rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_congr_ae hf.coeFn_toLp,
    fourierCoeff_congr_ae hg.coeFn_toLp, h]

/-- The product of `exp (π i t / T)` and a square integrable function `f` is real almost everywhere
if and only if the Fourier coefficients of `f` satisfy `c (-n - 1) = conj (c n)`. -/
theorem MeasureTheory.MemLp.conj_ae_eq_fourier_one_mul_iff
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    (∀ᵐ t ∂AddCircle.haarAddCircle, conj (f t) = fourier (1 : ℤ) t * f t) ↔
      ∀ n : ℤ, fourierCoeff f (-n - 1) = conj (fourierCoeff f n) := by
  have hcoeff : (∀ n : ℤ, fourierCoeff f (-n - 1) = conj (fourierCoeff f n)) ↔ ∀ n : ℤ,
      fourierCoeff (fun t ↦ conj (f t)) n = fourierCoeff (fun t ↦ fourier (1 : ℤ) t * f t) n := by
    simp only [fourierCoeff_conj, fourierCoeff_fourier_mul]
    exact ⟨fun h n ↦ by rw [← h, neg_neg], fun h n ↦ by simpa using (h (-n)).symm⟩
  rw [hcoeff]
  refine ⟨fun h ↦ congrFun (fourierCoeff_congr_ae h),
    fun h ↦ MemLp.ae_eq_of_fourierCoeff_eq ?_ ?_ h⟩
  · exact hf.star
  · refine hf.of_le ((fourier (1 : ℤ)).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    simp [fourier_apply]

end coefficients

/-- On the circle of length one the volume is the Haar measure of total mass one. -/
theorem AddCircle.volume_eq_haarAddCircle_one :
    (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
  rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- On the circle of length one the Fourier coefficients are the coordinates of a Hilbert basis of
the space of square integrable functions for the volume. -/
theorem AddCircle.exists_hilbertBasis_repr_eq_fourierCoeff :
    ∃ b : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))),
      ∀ f n, b.repr f n = fourierCoeff f n := by
  rw [volume_eq_haarAddCircle_one]
  exact ⟨fourierBasis, fourierBasis_repr⟩

private theorem hasSum_norm_sq_div {ι : Type*} (x : lp (fun _ : ι ↦ ℂ) 2) :
    HasSum (fun n ↦ (‖x n‖ / √2) ^ 2) (‖x‖ ^ 2 / 2) := by
  have h := lp.hasSum_norm (p := 2) (by simp) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
  simpa only [div_pow, Real.sq_sqrt zero_le_two] using h.div_const 2

/-- The real-linear isometry of `ℓ²(ℕ)` into `ℓ²(ℤ)` whose values `c` satisfy
`c (-n - 1) = conj (c n)`. -/
theorem lp.exists_linearIsometry_nat_int :
    ∃ c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℂ) 2,
      ∀ x (n : ℕ), c x n = conj (x n) / √2 ∧ c x (-n - 1) = x n / √2 := by
  let v (x : lp (fun _ : ℕ ↦ ℂ) 2) : ℤ → ℂ
    | .ofNat n => conj (x n) / √2
    | .negSucc n => x n / √2
  have hv₁ (x) (n : ℕ) : v x n = conj (x n) / √2 := rfl
  have hv₂ (x) (n : ℕ) : v x (-n - 1) = x n / √2 := by
    rw [show (-n - 1 : ℤ) = Int.negSucc n by rw [Int.negSucc_eq]; ring]
  have hsum (x) : HasSum (fun k ↦ ‖v x k‖ ^ 2) (‖x‖ ^ 2) := by
    rw [← add_halves (‖x‖ ^ 2)]
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · simpa [hv₁, abs_of_nonneg] using hasSum_norm_sq_div x
    · simpa only [neg_add', hv₂, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hasSum_norm_sq_div x
  have hmem (x) : Memℓp (v x) 2 := memℓp_gen (by simpa using (hsum x).summable)
  refine ⟨{ toFun x := ⟨v x, hmem x⟩, map_add' x y := ?_, map_smul' r x := ?_, norm_map' x := ?_ },
    fun x n ↦ ⟨hv₁ x n, hv₂ x n⟩⟩
  · ext k
    change v (x + y) k = v x k + v y k
    obtain n | n := k <;> simp [v, add_div]
  · ext k
    change v (r • x) k = r • v x k
    obtain n | n := k <;> simp [v, mul_div_assoc]
  · have h := lp.hasSum_norm (p := 2) (by simp) (⟨v x, hmem x⟩ : lp (fun _ : ℤ ↦ ℂ) 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.unique (hsum x))
