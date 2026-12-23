/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.PeriodicMajoranaRing
import CftAnyons.Defs.FockRepresentationOfBasis

/-!
# The Majorana ring without a seam and its modes

The one-particle vectors of the `4 r` sites of the ring without a seam are periodic, and they are a
real orthonormal basis of the space of the modes. So every irreducible family of `4 r` self-adjoint
anticommuting unitaries is the family of the fields of the sites in a Fock representation of the
modes.
-/

public section

open Complex Finset
open scoped ComplexConjugate InnerProductSpace

namespace CftAnyons

/-- The one-particle vectors of the sites have the period `4 r`.
`module: periodic-majorana-ring.period` -/
theorem majoranaPeriodicSite_add (r x : ℕ) :
    majoranaPeriodicSite r (x + 4 * r) = majoranaPeriodicSite r x := by
  ext p
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast p.2.pos.ne'
  have hs : (-1 : ℂ) ^ (x + 4 * r) = (-1) ^ x := by
    rw [pow_add, (show Even (4 * r) from ⟨2 * r, by ring⟩).neg_one_pow, mul_one]
  have h₁ (m : ℕ) : exp (-(2 * Real.pi * m * (x + 4 * r : ℕ) / (4 * r)) * I) =
      exp (-(2 * Real.pi * m * x / (4 * r)) * I) :=
    exp_eq_exp_iff_exists_int.mpr ⟨-m, by push_cast; field⟩
  have h₂ (m : ℕ) : exp (2 * Real.pi * (m + 1) * (x + 4 * r : ℕ) / (4 * r) * I) =
      exp (2 * Real.pi * (m + 1) * x / (4 * r) * I) :=
    exp_eq_exp_iff_exists_int.mpr ⟨m + 1, by push_cast; field⟩
  simp only [majoranaPeriodicSite, hs, h₁, h₂]

private theorem two_mul_sin_mul_sum_cos (r : ℕ) (φ : ℝ) :
    2 * Real.sin φ * ∑ m ∈ range r, Real.cos (2 * m * φ) =
      Real.sin (2 * r * φ - φ) + Real.sin φ := by
  have h (m : ℕ) : 2 * Real.sin φ * Real.cos (2 * m * φ) =
      Real.sin (2 * (m + 1 : ℕ) * φ - φ) - Real.sin (2 * m * φ - φ) := by
    rw [show 2 * ((m + 1 : ℕ) : ℝ) * φ - φ = 2 * m * φ + φ by push_cast; ring, Real.sin_add,
      Real.sin_sub]
    ring
  simp_rw [mul_sum, h, sum_range_sub fun m : ℕ ↦ Real.sin (2 * m * φ - φ)]
  simp

/-- The cosine sum over all modes. The first summand is the correction at the mode `(0, 0)`. -/
private theorem sum_cos_eq_zero {r : ℕ} {φ : ℝ} (h₀ : Real.sin φ ≠ 0)
    (h : Real.sin (2 * (2 * r * φ)) = 0) :
    (Real.cos (2 * (2 * r * φ)) - 1) + 2 * ∑ m ∈ range r, Real.cos (2 * m * φ) +
      2 * Real.cos (2 * (2 * r * φ)) * ∑ m ∈ range r, Real.cos (2 * (m + 1 : ℕ) * φ) = 0 := by
  have h₁ := two_mul_sin_mul_sum_cos r φ
  have h₂ : ∑ m ∈ range r, Real.cos (2 * (m + 1 : ℕ) * φ) =
      ∑ m ∈ range r, Real.cos (2 * m * φ) + Real.cos (2 * r * φ) - 1 := by
    have := (sum_range_succ' (fun m : ℕ ↦ Real.cos (2 * m * φ)) r).symm.trans
      (sum_range_succ (fun m : ℕ ↦ Real.cos (2 * m * φ)) r)
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero] at this
    linarith
  rw [h₂]
  refine (mul_eq_zero.mp ?_).resolve_left h₀
  rw [Real.sin_two_mul] at h
  rw [Real.sin_sub] at h₁
  rw [Real.cos_two_mul]
  linear_combination (2 * Real.cos (2 * r * φ) ^ 2) * h₁ +
    (Real.cos (2 * r * φ) * Real.cos φ - Real.sin φ * Real.sin (2 * r * φ)) * h +
    2 * Real.cos (2 * r * φ) * Real.sin φ * Real.sin_sq_add_cos_sq (2 * r * φ)

private theorem re_exp_mul_conj_exp (a b : ℝ) :
    (exp (b * I) * conj (exp (a * I))).re = Real.cos (a - b) := by
  rw [mul_re, conj_re, conj_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    exp_ofReal_mul_I_im, Real.cos_sub]
  ring

private theorem re_mul_conj_mul {s : ℝ} (hs : 0 ≤ s) (z w : ℂ) :
    ((√s : ℂ) * w * conj ((√s : ℂ) * z)).re = s * (w * conj z).re := by
  rw [map_mul, mul_mul_mul_comm, conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt hs, re_ofReal_mul]

/-- The one-particle vectors of the sites are orthonormal for the real part of the inner product.
`module: periodic-majorana-ring.orthonormal` -/
theorem re_inner_majoranaPeriodicSite {r x y : ℕ} (hx : x < 4 * r) (hy : y < 4 * r) :
    (⟪majoranaPeriodicSite r x, majoranaPeriodicSite r y⟫_ℂ).re = if x = y then 1 else 0 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set φ : ℝ := Real.pi * (x - y) / (4 * r) with hφ
  have hφ₂ : 2 * (2 * r * φ) = x * Real.pi - y * Real.pi := by rw [hφ]; field
  have hs : Real.cos (2 * (2 * r * φ)) = (-1) ^ x * (-1) ^ y := by
    rw [hφ₂, Real.cos_sub, Real.cos_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    ring
  have h₀ (m : Fin r) : (⟪majoranaPeriodicSite r x (0, m), majoranaPeriodicSite r y (0, m)⟫_ℂ).re =
      (4 * r : ℝ)⁻¹ * (2 * Real.cos (2 * (m : ℕ) * φ) +
        if (m : ℕ) = 0 then Real.cos (2 * (2 * r * φ)) - 1 else 0) := by
    rw [RCLike.inner_apply]
    simp only [majoranaPeriodicSite, ite_true]
    split_ifs with hm
    · rw [re_mul_conj_mul (by positivity), hs, hm]
      have e (x : ℕ) : (-1 : ℂ) ^ x = ((-1) ^ x : ℝ) := by push_cast; rfl
      rw [e, e, map_sub, map_mul, map_one, conj_ofReal, conj_I]
      simp only [mul_re, mul_im, sub_re, sub_im, one_re, one_im, neg_re, neg_im, ofReal_re,
        ofReal_im, I_re, I_im, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero]
      ring
    · have e (x : ℕ) : exp (-(2 * Real.pi * (m : ℕ) * x / (4 * r)) * I) =
          exp ((-(2 * Real.pi * (m : ℕ) * x / (4 * r)) : ℝ) * I) := by push_cast; rfl
      rw [re_mul_conj_mul (by positivity), e, e, re_exp_mul_conj_exp, ← Real.cos_neg, hφ]
      ring_nf
  have h₁ (m : Fin r) : (⟪majoranaPeriodicSite r x (1, m), majoranaPeriodicSite r y (1, m)⟫_ℂ).re =
      (4 * r : ℝ)⁻¹ *
        (2 * (Real.cos (2 * (2 * r * φ)) * Real.cos (2 * ((m : ℕ) + 1 : ℕ) * φ))) := by
    have e (x : ℕ) : (-1) ^ x * exp (2 * Real.pi * ((m : ℕ) + 1) * x / (4 * r) * I) =
        ((-1) ^ x : ℝ) * exp ((2 * Real.pi * ((m : ℕ) + 1) * x / (4 * r) : ℝ) * I) := by
      push_cast; rfl
    rw [RCLike.inner_apply]
    simp only [majoranaPeriodicSite, one_ne_zero, ite_false]
    rw [re_mul_conj_mul (by positivity), e, e, map_mul, mul_mul_mul_comm, conj_ofReal, ← ofReal_mul,
      re_ofReal_mul, re_exp_mul_conj_exp, hs, hφ]
    push_cast
    ring_nf
  have hsum : (⟪majoranaPeriodicSite r x, majoranaPeriodicSite r y⟫_ℂ).re = (4 * r : ℝ)⁻¹ *
      ((Real.cos (2 * (2 * r * φ)) - 1) + 2 * ∑ m ∈ range r, Real.cos (2 * m * φ) +
        2 * Real.cos (2 * (2 * r * φ)) * ∑ m ∈ range r, Real.cos (2 * (m + 1 : ℕ) * φ)) := by
    rw [PiLp.inner_apply, re_sum, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [h₀, h₁, ← mul_sum, sum_add_distrib, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range fun m : ℕ ↦ Real.cos (2 * m * φ),
      Fin.sum_univ_eq_sum_range fun m : ℕ ↦ Real.cos (2 * (m + 1 : ℕ) * φ),
      Fin.sum_univ_eq_sum_range fun m : ℕ ↦ if m = 0 then Real.cos (2 * (2 * r * φ)) - 1 else 0,
      sum_ite_eq' _ 0, ite_eq_left (mem_range.mpr (by omega))]
    ring
  rw [hsum]
  split_ifs with h
  · have : φ = 0 := by rw [hφ, h]; simp
    simp only [this, mul_zero, Real.cos_zero, sum_const, card_range, nsmul_eq_mul]
    field
  · rw [sum_cos_eq_zero ?_ ?_, mul_zero]
    · have hx' : (x : ℝ) + 1 ≤ 4 * r := by exact_mod_cast hx
      have hy' : (y : ℝ) + 1 ≤ 4 * r := by exact_mod_cast hy
      have hπ := Real.pi_pos
      have h₂ : (x : ℝ) - y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      refine (Real.sin_eq_zero_iff_of_lt_of_lt ?_ ?_).not.mpr (by positivity)
      · rw [hφ, lt_div_iff₀ (by positivity)]
        nlinarith
      · rw [hφ, div_lt_iff₀ (by positivity)]
        nlinarith
    · rw [hφ₂, Real.sin_sub, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
      ring

private theorem four_mul_eq (r : ℕ) : 4 * r = 2 * Module.finrank ℂ (MajoranaRingModes r) := by
  simp only [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The one-particle vectors of the sites span the space of the modes over the real numbers.
`module: periodic-majorana-ring.span` -/
theorem span_majoranaPeriodicSite (r : ℕ) :
    Submodule.span ℝ (majoranaPeriodicSite r '' Set.Iio (4 * r)) = ⊤ :=
  span_eq_top_of_re_inner (four_mul_eq r) fun _ hx _ hy ↦ re_inner_majoranaPeriodicSite hx hy

/-- Every irreducible family of `4 r` self-adjoint anticommuting unitaries is the family of the
fields of the sites of the ring without a seam in a Fock representation of the modes.
`module: periodic-majorana-ring.fock` -/
theorem exists_isFockRep_majoranaPeriodicSite {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F] {r : ℕ} {γ : ℕ → F →L[ℂ] F}
    (hsa : ∀ x < 4 * r, IsSelfAdjoint (γ x))
    (hγ : ∀ x < 4 * r, ∀ y < 4 * r, γ x * γ y + γ y * γ x = if x = y then 2 else 0)
    (hirr : ∀ T : F →L[ℂ] F, (∀ x < 4 * r, Commute T (γ x)) → ∃ z : ℂ, T = z • 1) :
    ∃ (c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F), IsFockRep c Ω ∧
      ∀ x < 4 * r, c (majoranaPeriodicSite r x) = γ x :=
  exists_isFockRep_of_re_inner (four_mul_eq r)
    (fun _ hx _ hy ↦ re_inner_majoranaPeriodicSite hx hy) hsa hγ hirr

end CftAnyons
