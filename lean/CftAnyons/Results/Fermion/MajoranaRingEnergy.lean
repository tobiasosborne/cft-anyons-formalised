/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaRing
import CftAnyons.ForMathlib.AntiperiodicRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Hamiltonian of the critical Majorana ring in modes

In a Fock representation of the modes the Hamiltonian of the ring with `4 r` sites is its lowest
energy plus the sum of the number operators of the modes, with the energies
`2 sin (2 π (m + 1/2) / (4 r))`. After multiplication by `r / π` the energy of a mode is close to
`m + 1/2`.
-/

public section

open Complex Finset
open scoped ComplexConjugate

namespace CftAnyons

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {r : ℕ} {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)}

private theorem majoranaSite_apply (r x : ℕ) (p : Fin 2 × Fin r) :
    majoranaSite r x p = (√(2 / (4 * r)) : ℂ) * antiperiodicRoot r p ^ x := by
  rw [antiperiodicRoot_pow_eq, majoranaSite]

/-- The field of a site as a sum over the modes. -/
private theorem field_majoranaSite (x : ℕ) : c (majoranaSite r x) =
    ∑ p, ((√(2 / (4 * r)) : ℂ) * antiperiodicRoot r p ^ x) •
        fieldCreation c (EuclideanSpace.single p 1) +
      ∑ p, ((√(2 / (4 * r)) : ℂ) * conj (antiperiodicRoot r p) ^ x) •
        fieldAnnihilation c (EuclideanSpace.single p 1) := by
  have h : majoranaSite r x =
      ∑ p, majoranaSite r x p • (EuclideanSpace.single p 1 : MajoranaRingModes r) := by
    simpa using ((EuclideanSpace.basisFun (Fin 2 × Fin r) ℂ).sum_repr (majoranaSite r x)).symm
  conv_lhs => rw [h, map_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← fieldAnnihilation_add_fieldCreation, fieldAnnihilation_smul, fieldCreation_smul,
    majoranaSite_apply, add_comm]
  simp

private theorem sum_mul_sum {ι R : Type*} [Fintype ι] [Ring R] [Algebra ℂ R] (s : ℂ) (n : ℕ)
    (f g : ι → ℕ → ℂ) (P Q : ι → R) :
    ∑ x ∈ range n, (∑ p, (s * f p x) • P p) * ∑ q, (s * g q x) • Q q =
      ∑ p, ∑ q, (s ^ 2 * ∑ x ∈ range n, f p x * g q x) • (P p * Q q) := by
  simp_rw [Finset.sum_mul_sum, smul_mul_smul_comm, mul_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun x _ ↦ ?_
  congr 1
  ring

/-- The sum of the products of neighbours is diagonal in the modes. -/
private theorem sum_field_mul_field (hr : 0 < r) :
    ∑ x ∈ range (4 * r), c (majoranaSite r x) * c (majoranaSite r (x + 1)) =
      ∑ p, ((2 * conj (antiperiodicRoot r p)) •
          (fieldCreation c (EuclideanSpace.single p 1) *
            fieldAnnihilation c (EuclideanSpace.single p 1)) +
        (2 * antiperiodicRoot r p) • (fieldAnnihilation c (EuclideanSpace.single p 1) *
          fieldCreation c (EuclideanSpace.single p 1))) := by
  have hs : (√(2 / (4 * r)) : ℂ) ^ 2 * 4 * r = 2 := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field
  have h₁ (p q : Fin 2 × Fin r) : ∑ x ∈ range (4 * r),
      antiperiodicRoot r p ^ x * antiperiodicRoot r q ^ (x + 1) = 0 := by
    simp_rw [pow_succ, ← mul_assoc, ← sum_mul, sum_antiperiodicRoot_pow_mul, zero_mul]
  have h₂ (p q : Fin 2 × Fin r) : ∑ x ∈ range (4 * r),
      conj (antiperiodicRoot r p) ^ x * conj (antiperiodicRoot r q) ^ (x + 1) = 0 := by
    simpa using congrArg conj (h₁ p q)
  have h₃ (p q : Fin 2 × Fin r) : ∑ x ∈ range (4 * r),
      antiperiodicRoot r p ^ x * conj (antiperiodicRoot r q) ^ (x + 1) =
        if p = q then 4 * r * conj (antiperiodicRoot r p) else 0 := by
    simp_rw [pow_succ, ← mul_assoc, ← sum_mul, sum_antiperiodicRoot_pow_mul_conj]
    split_ifs with h <;> simp [h]
  have h₄ (p q : Fin 2 × Fin r) : ∑ x ∈ range (4 * r),
      conj (antiperiodicRoot r p) ^ x * antiperiodicRoot r q ^ (x + 1) =
        if p = q then 4 * r * antiperiodicRoot r p else 0 := by
    have h := congrArg conj (h₃ p q)
    rw [apply_ite conj] at h
    simpa [map_ofNat] using h
  simp_rw [field_majoranaSite, add_mul, mul_add, sum_add_distrib, sum_mul_sum, h₁, h₂, h₃, h₄,
    mul_ite, ite_smul, mul_zero, zero_smul, sum_const_zero, sum_ite_eq, mem_univ, ite_true,
    ← mul_assoc, hs, zero_add, add_zero]

/-- The sine sum of the ground energy. -/
private theorem two_mul_sum_sin (hr : 0 < r) :
    2 * ∑ m : Fin r, Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r)) =
      1 / Real.sin (Real.pi / (4 * r)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set α : ℝ := Real.pi / (4 * r) with hα
  have h₀ : 0 < Real.sin α := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [hα, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have h (m : ℕ) : 2 * Real.sin α * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r)) =
      Real.cos (2 * m * α) - Real.cos (2 * (m + 1 : ℕ) * α) := by
    rw [Real.cos_sub_cos, show (2 * m * α + 2 * (m + 1 : ℕ) * α) / 2 =
      2 * Real.pi * (m + 1 / 2) / (4 * r) by rw [hα]; push_cast; ring,
      show (2 * m * α - 2 * (m + 1 : ℕ) * α) / 2 = -α by push_cast; ring, Real.sin_neg]
    ring
  rw [Fin.sum_univ_eq_sum_range fun m : ℕ ↦ Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r)),
    eq_div_iff h₀.ne', mul_right_comm, mul_sum]
  simp_rw [h]
  rw [sum_range_sub', show 2 * (r : ℝ) * α = Real.pi / 2 by rw [hα]; field]
  simp

end

/-- In a Fock representation of its modes the Hamiltonian of the ring with `4 r` sites is its lowest
energy plus the sum of the number operators of the modes, times the energies
`2 sin (2 π (m + 1/2) / (4 r))`. `module: majorana-ring-energy.hamiltonian` -/
theorem majoranaRingHamiltonian_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {r : ℕ} {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hr : 0 < r)
    (hc : IsFockRep c Ω) :
    majoranaRingHamiltonian (4 * r) (fun x ↦ c (majoranaSite r x)) =
      (majoranaRingGroundEnergy (4 * r) : ℂ) • 1 +
        ∑ p : Fin 2 × Fin r, (2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) : ℂ) •
          (fieldCreation c (EuclideanSpace.single p 1) *
            fieldAnnihilation c (EuclideanSpace.single p 1)) := by
  have hcar (p : Fin 2 × Fin r) : fieldAnnihilation c (EuclideanSpace.single p 1) *
      fieldCreation c (EuclideanSpace.single p 1) = 1 -
        fieldCreation c (EuclideanSpace.single p 1) *
          fieldAnnihilation c (EuclideanSpace.single p 1) := by
    refine eq_sub_of_add_eq ((fieldAnnihilation_mul_fieldCreation_add hc.mul_self _ _).trans ?_)
    simp
  have hI (p : Fin 2 × Fin r) : conj (antiperiodicRoot r p) - antiperiodicRoot r p =
      2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) * I := by
    rw [← neg_sub, sub_conj, antiperiodicRoot_im]
    push_cast
    ring
  have hsum : ∑ p, antiperiodicRoot r p = -(1 / Real.sin (Real.pi / (4 * r)) : ℝ) * I := by
    rw [← two_mul_sum_sin hr, Fintype.sum_prod_type_right]
    push_cast
    rw [mul_sum, ← sum_neg_distrib, sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    have h := hI (0, m)
    rw [Fin.sum_univ_two, antiperiodicRoot_one]
    push_cast at h
    linear_combination -h
  have h : ∑ x ∈ range (4 * r), c (majoranaSite r x) * c (majoranaSite r (x + 1)) =
      (2 * ∑ p, antiperiodicRoot r p) • 1 +
        (2 * I) • ∑ p : Fin 2 × Fin r,
          (2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) : ℂ) •
          (fieldCreation c (EuclideanSpace.single p 1) *
            fieldAnnihilation c (EuclideanSpace.single p 1)) := by
    rw [sum_field_mul_field hr, mul_sum, sum_smul, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [hcar, smul_smul, mul_right_comm 2 I, mul_assoc 2 _ I, ← hI]
    module
  simp only [majoranaRingHamiltonian, sum_add_distrib, ← smul_sum, h, hsum,
    majoranaRingGroundEnergy, sum_const, card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  match_scalars
  · linear_combination ((Complex.sin (Real.pi / (4 * r)))⁻¹) * I_mul_I
  · linear_combination -I_mul_I

/-- The rescaled energy `r / π * 2 sin (2 π (m + 1/2) / (4 r))` of a mode lies between
`2 / π * (m + 1/2)` and `m + 1/2`, and it converges to `m + 1/2` with an error of order `r ^ (-2)`.
`module: majorana-ring-energy.bounds` -/
theorem majoranaRingEnergy_bounds {r m : ℕ} (hm : m < r) :
    2 / Real.pi * (m + 1 / 2) ≤
        r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r))) ∧
      r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r))) ≤ m + 1 / 2 ∧
      (m + 1 / 2 : ℝ) - r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r))) ≤
        Real.pi ^ 2 * (m + 1 / 2) ^ 3 / (24 * r ^ 2) := by
  have hm' : (m : ℝ) + 1 ≤ r := by exact_mod_cast hm
  have hr : (0 : ℝ) < r := by exact_mod_cast hm.pos
  have hπ := Real.pi_pos
  set y : ℝ := 2 * Real.pi * (m + 1 / 2) / (4 * r) with hy
  have hy₀ : 0 ≤ y := by positivity
  have hy₁ : y ≤ Real.pi / 2 := by
    rw [hy, div_le_iff₀ (by positivity)]
    nlinarith
  have hM : (m : ℝ) + 1 / 2 = r / Real.pi * (2 * y) := by
    rw [hy]
    field
  have hk : 0 ≤ r / Real.pi := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc 2 / Real.pi * ((m : ℝ) + 1 / 2) = r / Real.pi * (2 * (2 / Real.pi * y)) := by rw [hM]; ring
      _ ≤ _ := by gcongr; exact Real.mul_le_sin hy₀ hy₁
  · rw [hM]
    gcongr
    exact Real.sin_le hy₀
  · calc (m + 1 / 2 : ℝ) - r / Real.pi * (2 * Real.sin y)
        = r / Real.pi * (2 * (y - Real.sin y)) := by rw [hM]; ring
      _ ≤ r / Real.pi * (2 * (y ^ 3 / 6)) := by
        gcongr
        linarith [Real.sin_ge_sub_cube hy₀]
      _ = _ := by
        rw [hy]
        field

end CftAnyons
