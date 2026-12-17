/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PlaneWave
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Field.GeomSum
import Mathlib.GroupTheory.Perm.Fin

/-! # The plane-wave basis and the spectrum of the twisted shift -/

@[expose] public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Real
open Complex Matrix

namespace CftAnyons.Modes

local notation "phase" => fun x : ℝ ↦ Complex.exp ((x : ℂ) * I)

variable (n : ℕ) [NeZero n]

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [ofReal_add, add_mul, exp_add]

private theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp only [← exp_conj, ofReal_neg, map_mul, conj_ofReal, conj_I, neg_mul, mul_neg]

private theorem phase_int (k : ℤ) : phase (2 * Real.pi * k) = 1 := by
  push_cast
  rw [show (2 : ℂ) * Real.pi * k * I = k * (2 * Real.pi * I) by ring]
  exact exp_int_mul_two_pi_mul_I k

private theorem phase_nat_mul (m : ℕ) (x : ℝ) : phase (m * x) = phase x ^ m := by
  push_cast
  rw [mul_assoc, exp_nat_mul]

/-- The spatial quasi-period and the label period of a twisted plane wave.
`module: plane-waves.quasi_periodic` -/
theorem planeWave_add_period (j : ℝ) (y : ℤ) :
    planeWave n j (y + n) = Complex.exp (2 * π * I * j) * planeWave n j y ∧
      planeWave n (j + n) y = planeWave n j y := by
  rw [show (2 * π * I * j : ℂ) = (2 * π * j : ℝ) * I by push_cast; ring]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold planeWave
  simp only [Int.cast_add, Int.cast_natCast]
  constructor
  · rw [show 2 * Real.pi * j * ((y : ℝ) + n) / n =
        2 * Real.pi * j + 2 * Real.pi * j * y / n by field_simp; ring]
    simp only [phase_add]
    ring
  · rw [show 2 * Real.pi * (j + n) * y / n =
        2 * Real.pi * (y : ℝ) + 2 * Real.pi * j * y / n by field_simp; ring]
    simp only [phase_add, phase_int, one_mul]

omit [NeZero n] in
private theorem inner_planeWaveVec (j : ℝ) (m : ℤ) :
    ⟪planeWaveVec n j, planeWaveVec n (j + m)⟫_ℂ =
      (n : ℂ)⁻¹ * ∑ y : Fin n, phase (2 * Real.pi * m / n) ^ (y : ℕ) := by
  have hs : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [RCLike.inner_apply, planeWaveVec_apply, planeWave, map_mul, ← phase_neg,
    ← phase_nat_mul, ofReal_inv, Int.cast_natCast, map_inv₀, conj_ofReal]
  rw [show ((↑(√(n : ℝ)) : ℂ)⁻¹ * phase (2 * Real.pi * (j + m) * y / n)) *
      ((↑(√(n : ℝ)) : ℂ)⁻¹ * phase (-(2 * Real.pi * j * y / n))) =
      (↑(√(n : ℝ)) : ℂ)⁻¹ ^ 2 *
        (phase (2 * Real.pi * (j + m) * y / n) * phase (-(2 * Real.pi * j * y / n))) by ring,
    inv_pow, ← ofReal_pow, hs, ofReal_natCast]
  simp only [← phase_add]
  rw [show 2 * Real.pi * (j + (m : ℝ)) * (y : ℕ) / n +
      -(2 * Real.pi * j * (y : ℕ) / n) = (y : ℕ) * (2 * Real.pi * m / n) by ring]

private theorem phase_eq_one_dvd (m : ℤ) (h : phase (2 * Real.pi * m / n) = 1) :
    (n : ℤ) ∣ m := by
  obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hpi := Real.pi_ne_zero
  have hi : 2 * Real.pi * (m : ℝ) / n = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hk
  refine ⟨k, ?_⟩
  have he : (m : ℝ) = (n : ℝ) * (k : ℝ) := by
    field_simp at hi
    exact hi
  exact_mod_cast he

private theorem orthonormal_planeWaveVec (j : ℝ) (m : Fin n → ℤ)
    (hm : Pairwise fun i k ↦ ¬ (m i ≡ m k [ZMOD n])) :
    Orthonormal ℂ (fun i ↦ planeWaveVec n (j + m i)) := by
  rw [orthonormal_iff_ite]
  intro i k
  by_cases hik : i = k
  · subst k
    rw [ite_eq_left rfl]
    simpa [NeZero.ne n] using inner_planeWaveVec n (j + m i) 0
  · rw [ite_eq_right hik, show j + (m k : ℝ) = (j + m i) + ((m k - m i : ℤ) : ℝ) by push_cast; ring,
      inner_planeWaveVec, Fin.sum_univ_eq_sum_range, geom_sum_eq]
    · rw [← phase_nat_mul, show (n : ℝ) * (2 * Real.pi * (m k - m i : ℤ) / n) =
          2 * Real.pi * (m k - m i : ℤ) by
          have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
          field_simp,
        phase_int]
      simp
    · exact fun h ↦ hm hik (Int.modEq_iff_dvd.mpr (phase_eq_one_dvd n _ h))

private theorem exists_wave_basis (j : ℝ) (m : Fin n → ℤ)
    (hm : Pairwise fun i k ↦ ¬ (m i ≡ m k [ZMOD n])) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      ∀ i, b i = planeWaveVec n (j + m i) := by
  have h := orthonormal_planeWaveVec n j m hm
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ planeWaveVec n (j + m i)
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (v := v) (s := Set.univ) (by simp) (h.comp Subtype.val Subtype.val_injective)
  exact ⟨b, fun i ↦ hb i (Set.mem_univ _)⟩

/-- The standard labels, and any complete family of incongruent labels in the same integer
coset, give orthonormal bases. `module: plane-waves.onb` -/
theorem orthonormal_planeWave (j : ℝ) :
    (∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      ∀ i, b i = planeWaveVec n (j + (i : ℕ))) ∧
    ∀ (m : Fin n → ℤ), (Pairwise fun i k ↦ ¬ (m i ≡ m k [ZMOD n])) →
      ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        ∀ i, b i = planeWaveVec n (j + m i) := by
  refine ⟨?_, exists_wave_basis n j⟩
  simpa only [Int.cast_natCast] using exists_wave_basis n j (fun i ↦ (i : ℕ)) (by
    intro i k hik hm
    apply hik
    apply Fin.ext
    have hi : ((i : ℕ) : ℤ) % n = (i : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)
    have hk : ((k : ℕ) : ℤ) % n = (k : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.isLt)
    change ((i : ℕ) : ℤ) % n = ((k : ℕ) : ℤ) % n at hm
    rw [hi, hk] at hm
    exact_mod_cast hm)

omit [NeZero n] in
private theorem planeWave_step (j : ℝ) (y : ℤ) :
    planeWave n j y = Complex.exp (-2 * π * I * j / n) * planeWave n j (y + 1) := by
  unfold planeWave
  rw [mul_left_comm, ← exp_add]
  congr 2
  push_cast
  ring

/-- Each plane wave is an eigenvector of the shift whose seam matches its label.
`module: plane-waves.shift_eigen` -/
theorem twistedShift_mulVec_planeWave (j : ℝ) :
    twistedShift n (Complex.exp (-2 * π * I * j)) *ᵥ planeWaveVec n j =
      Complex.exp (-2 * π * I * j / n) • planeWaveVec n j := by
  ext x
  obtain ⟨y, rfl⟩ := (finRotate n).surjective x
  rw [twistedShift_mulVec_rotate]
  simp only [Pi.smul_apply, smul_eq_mul, planeWaveVec_apply]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hlast : (-1 : Fin (k + 1)) = Fin.last k := by rw [← Fin.neg_last k, neg_neg]
  by_cases hy : y = Fin.last k
  · subst y
    rw [hlast, ite_eq_left rfl, finRotate_last]
    have h := (planeWave_add_period (k + 1) j (-1)).1
    have hsite : (-1 : ℤ) + (↑(k + 1) : ℤ) = ↑k := by omega
    rw [hsite] at h
    simp only [Fin.val_last, Fin.val_zero, Int.natCast_zero]
    rw [h, ← mul_assoc, ← exp_add, show (-2 * π * I * j + 2 * π * I * j : ℂ) = 0 by ring]
    simpa only [exp_zero, one_mul, neg_add_cancel] using
      planeWave_step (k + 1) j (-1)
  · rw [hlast, ite_eq_right hy, one_mul]
    simpa only [coe_finRotate_of_ne_last hy, Int.natCast_add, Nat.cast_one] using
      planeWave_step (k + 1) j (y : ℕ)

/-- The shift eigen-equation in Euclidean coordinates. `module: plane-waves.shift_eigen` -/
theorem twistedShift_toEuclideanLin_planeWave (j : ℝ) :
    (twistedShift n (Complex.exp (-2 * π * I * j))).toEuclideanLin (planeWaveVec n j) =
      Complex.exp (-2 * π * I * j / n) • planeWaveVec n j :=
  congrArg (WithLp.toLp 2) (twistedShift_mulVec_planeWave n j)

private theorem twistedShift_mem_unitaryGroup (γ : ℂ) (hγ : ‖γ‖ = 1) :
    twistedShift n γ ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff']
  change (twistedShift n γ)ᴴ * twistedShift n γ = 1
  let σ := finRotate n
  let d : Fin n → ℂ := fun y ↦ if y = -1 then γ else 1
  change (σ⁻¹.permMatrix ℂ * diagonal d)ᴴ * (σ⁻¹.permMatrix ℂ * diagonal d) = 1
  rw [conjTranspose_mul, conjTranspose_permMatrix, inv_inv, mul_assoc,
    ← mul_assoc (σ.permMatrix ℂ), ← permMatrix_mul, inv_mul_cancel, permMatrix_one, one_mul,
    diagonal_conjTranspose, diagonal_mul_diagonal]
  change diagonal (fun i ↦ star (d i) * d i) = 1
  have hd : (fun i ↦ star (d i) * d i) = fun _ ↦ (1 : ℂ) := by
    funext i
    by_cases hi : i = -1
    · simp [d, hi, Complex.conj_mul', hγ]
    · simp [d, hi]
  rw [hd, diagonal_one]

/-- The determinant is the cyclic permutation sign times the seam weight. A seam of unit
modulus gives a unitary shift. `module: plane-waves.shift_unitary_det` -/
theorem twistedShift_det (γ : ℂ) :
    (‖γ‖ = 1 → twistedShift n γ ∈ unitaryGroup (Fin n) ℂ) ∧
      (twistedShift n γ).det = (-1) ^ (n - 1) * γ := by
  refine ⟨twistedShift_mem_unitaryGroup n γ, ?_⟩
  rw [twistedShift, det_mul, det_permutation, Equiv.Perm.sign_inv, sign_finRotate,
    det_diagonal, Fintype.prod_ite_eq']
  simp

/-- The rescaled twisted lattice Laplacian has the sine-squared eigenvalue.
`module: plane-waves.laplacian_eigen` -/
theorem laplacian_mulVec_planeWave (j : ℝ) :
    ((n : ℂ) ^ 2 • (2 • (1 : Matrix (Fin n) (Fin n) ℂ) -
        twistedShift n (Complex.exp (-2 * π * I * j)) -
        (twistedShift n (Complex.exp (-2 * π * I * j)))ᴴ)) *ᵥ planeWaveVec n j =
      ((4 * n ^ 2 * Real.sin (π * j / n) ^ 2 : ℝ) : ℂ) • ⇑(planeWaveVec n j) := by
  have hexp := twistedShift_mulVec_planeWave n j
  rw [show (-2 * π * I * j : ℂ) = (-2 * π * j : ℝ) * I by push_cast; ring,
    show (-2 * π * j : ℝ) * I / n = (-2 * π * j / n : ℝ) * I by push_cast; ring] at hexp
  rw [show (-2 * π * I * j : ℂ) = (-2 * π * j : ℝ) * I by push_cast; ring]
  let A := twistedShift n (phase (-2 * Real.pi * j))
  let μ := phase (-2 * Real.pi * j / n)
  let v : Fin n → ℂ := planeWaveVec n j
  have hA : Aᴴ * A = 1 := mem_unitaryGroup_iff'.mp (twistedShift_mem_unitaryGroup n _ (by
    rw [norm_exp_ofReal_mul_I]))
  have hAv : A *ᵥ v = μ • v := hexp
  have hμ : conj μ * μ = 1 := by
    rw [Complex.conj_mul', show ‖μ‖ = 1 from norm_exp_ofReal_mul_I _]
    simp
  have hAdj : Aᴴ *ᵥ v = conj μ • v := by
    have h := congrArg (Aᴴ *ᵥ ·) hAv
    rw [mulVec_mulVec, hA, one_mulVec, mulVec_smul] at h
    simpa only [smul_smul, hμ, one_smul] using (congrArg (conj μ • ·) h).symm
  have hTrig : 2 - μ - conj μ = ((4 * Real.sin (Real.pi * j / n) ^ 2 : ℝ) : ℂ) := by
    let x := Real.pi * j / n
    have hx : -2 * Real.pi * j / n = -(2 * x) := by dsimp [x]; ring
    change 2 - phase (-2 * Real.pi * j / n) - conj (phase (-2 * Real.pi * j / n)) =
      ((4 * Real.sin x ^ 2 : ℝ) : ℂ)
    rw [hx, ← phase_neg, neg_neg]
    simp only [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_two_mul_eq_one_sub]
    push_cast
    ring
  change ((n : ℂ) ^ 2 • (2 • 1 - A - Aᴴ)) *ᵥ v = _
  rw [smul_mulVec, sub_mulVec, sub_mulVec, two_smul, add_mulVec, one_mulVec, hAv, hAdj,
    ← two_smul ℂ v, ← sub_smul, ← sub_smul, hTrig, smul_smul]
  push_cast
  congr 1
  ring

end CftAnyons.Modes
