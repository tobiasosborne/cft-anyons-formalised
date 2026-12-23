/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.MajoranaRing

/-!
# The Hamiltonian of a ring of fields in modes

The operators of a ring are the fields `c (v x)` of vectors `v x` of `ℂ ^ ι`. If the coordinates of
neighbours satisfy the two orthogonality relations of a real Fourier transform, the Hamiltonian of
the ring is a scalar plus a sum of number operators of the coordinates. The rings with and without a
seam are two cases.
-/

public section

open Complex Finset
open scoped ComplexConjugate

namespace CftAnyons

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι] [DecidableEq ι]
  {c : EuclideanSpace ℂ ι →ₗ[ℝ] (F →L[ℂ] F)}

/-- The field of a vector as a sum over the coordinates. -/
private theorem field_eq_sum (f : EuclideanSpace ℂ ι) : c f =
    ∑ p, f p • fieldCreation c (EuclideanSpace.single p 1) +
      ∑ p, conj (f p) • fieldAnnihilation c (EuclideanSpace.single p 1) := by
  have h : f = ∑ p, f p • (EuclideanSpace.single p 1 : EuclideanSpace ℂ ι) := by
    simpa using ((EuclideanSpace.basisFun ι ℂ).sum_repr f).symm
  conv_lhs => rw [h, map_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← fieldAnnihilation_add_fieldCreation, fieldAnnihilation_smul, fieldCreation_smul, add_comm]

omit [DecidableEq ι] in
private theorem sum_mul_sum {R : Type*} [Ring R] [Algebra ℂ R] (n : ℕ) (f g : ℕ → ι → ℂ)
    (P Q : ι → R) : ∑ x ∈ range n, (∑ p, f x p • P p) * ∑ q, g x q • Q q =
      ∑ p, ∑ q, (∑ x ∈ range n, f x p * g x q) • (P p * Q q) := by
  simp_rw [Finset.sum_mul_sum, smul_mul_smul_comm, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ ↦ sum_comm

/-- Let `∑ x, v x p * v (x + 1) q = 0` for `p ≠ q` and
`∑ x, v x p * conj (v (x + 1) q) = d p` for `p = q` and `0` otherwise. Then the Hamiltonian of the
ring of the fields `c (v x)` is a scalar plus the sum of the number operators of the coordinates
with the energies `im (d p)`. `db: majorana-ring-hamiltonian` -/
theorem majoranaRingHamiltonian_eq_of_modes (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1)
    {v : ℕ → EuclideanSpace ℂ ι} {n : ℕ} {d : ι → ℂ}
    (h₁ : ∀ p q, p ≠ q → ∑ x ∈ range n, v x p * v (x + 1) q = 0)
    (h₂ : ∀ p q, ∑ x ∈ range n, v x p * conj (v (x + 1) q : ℂ) = if p = q then d p else 0) :
    majoranaRingHamiltonian n (fun x ↦ c (v x)) =
      (-(n / 2) - I / 2 * conj (∑ p, d p)) • 1 + ∑ p, ((d p).im : ℂ) •
        (fieldCreation c (EuclideanSpace.single p 1) *
          fieldAnnihilation c (EuclideanSpace.single p 1)) := by
  have hcar (p : ι) : fieldAnnihilation c (EuclideanSpace.single p 1) *
      fieldCreation c (EuclideanSpace.single p 1) = 1 -
        fieldCreation c (EuclideanSpace.single p 1) *
          fieldAnnihilation c (EuclideanSpace.single p 1) := by
    refine eq_sub_of_add_eq ((fieldAnnihilation_mul_fieldCreation_add hsq _ _).trans ?_)
    simp
  have h₃ (p q : ι) : ∑ x ∈ range n, conj (v x p : ℂ) * v (x + 1) q =
      if p = q then conj (d p) else 0 := by
    have h := congrArg conj (h₂ p q)
    rw [apply_ite conj] at h
    simpa using h
  have h₄ (p q : ι) (hpq : p ≠ q) :
      ∑ x ∈ range n, conj (v x p : ℂ) * conj (v (x + 1) q : ℂ) = 0 := by
    simpa using congrArg conj (h₁ p q hpq)
  have hzero {P : ι → F →L[ℂ] F} {s : ι → ι → ℂ} (hP : ∀ p, P p * P p = 0)
      (hs : ∀ p q, p ≠ q → s p q = 0) : ∑ p, ∑ q, s p q • (P p * P q) = 0 :=
    sum_eq_zero fun p _ ↦ sum_eq_zero fun q _ ↦ by
      obtain rfl | hpq := eq_or_ne p q
      · rw [hP, smul_zero]
      · rw [hs p q hpq, zero_smul]
  have h : ∑ x ∈ range n, c (v x) * c (v (x + 1)) = conj (∑ p, d p) • 1 + (2 * I) •
      ∑ p, ((d p).im : ℂ) • (fieldCreation c (EuclideanSpace.single p 1) *
        fieldAnnihilation c (EuclideanSpace.single p 1)) := by
    simp_rw [field_eq_sum (c := c), add_mul, mul_add, sum_add_distrib, sum_mul_sum]
    rw [hzero (fun p ↦ fieldCreation_mul_self hsq _) h₁,
      hzero (fun p ↦ fieldAnnihilation_mul_self hsq _) h₄]
    simp_rw [h₂, h₃, ite_smul, zero_smul, sum_ite_eq, mem_univ, ite_true, zero_add, add_zero, hcar]
    rw [map_sum, sum_smul, smul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    have hd : d p = conj (d p) + 2 * I * (d p).im := by
      have h := sub_conj (d p)
      push_cast at h
      linear_combination h
    nth_rw 1 [hd]
    module
  simp only [majoranaRingHamiltonian, sum_add_distrib, ← smul_sum, h, sum_const, card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  match_scalars
  · ring
  · linear_combination -I_mul_I

end CftAnyons
