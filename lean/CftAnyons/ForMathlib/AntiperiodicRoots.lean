/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The roots of `w ^ (4 r) = -1` in the lower half plane

The `4 r` numbers `w` with `w ^ (4 r) = -1` are the phases of the antiperiodic functions on `4 r`
points. Half of them have a negative imaginary part. They are `exp (-i θ)` and `-exp (i θ)` with
`θ = 2 π (m + 1/2) / (4 r)` and `m < r`. The powers of these `2 r` numbers satisfy the two
orthogonality relations of a real Fourier transform.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace Complex

/-- The roots of `w ^ (4 r) = -1` in the lower half plane: `exp (-i θ)` for `(0, m)` and
`-exp (i θ)` for `(1, m)`, with `θ = 2 π (m + 1/2) / (4 r)`. -/
noncomputable def antiperiodicRoot (r : ℕ) (p : Fin 2 × Fin r) : ℂ :=
  if p.1 = 0 then exp (-(2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) * I)
  else -exp (2 * Real.pi * (p.2 + 1 / 2) / (4 * r) * I)

variable {r : ℕ}

private theorem exp_angle (m : Fin r) : exp (2 * Real.pi * (m + 1 / 2) / (4 * r) * I) =
    exp ((2 * Real.pi * (m + 1 / 2) / (4 * r) : ℝ) * I) := by
  push_cast
  rfl

private theorem exp_neg_angle (m : Fin r) : exp (-(2 * Real.pi * (m + 1 / 2) / (4 * r)) * I) =
    exp ((-(2 * Real.pi * (m + 1 / 2) / (4 * r)) : ℝ) * I) := by
  push_cast
  rfl

/-- The powers of the roots. -/
theorem antiperiodicRoot_pow_eq (p : Fin 2 × Fin r) (x : ℕ) : antiperiodicRoot r p ^ x =
    if p.1 = 0 then exp (-(2 * Real.pi * (p.2 + 1 / 2) * x / (4 * r)) * I)
    else (-1) ^ x * exp (2 * Real.pi * (p.2 + 1 / 2) * x / (4 * r) * I) := by
  rw [antiperiodicRoot]
  split_ifs
  · rw [← exp_nat_mul]
    ring_nf
  · rw [neg_pow, ← exp_nat_mul]
    ring_nf

/-- The two branches are related by `w ↦ -conj w`. -/
theorem antiperiodicRoot_one (m : Fin r) :
    antiperiodicRoot r (1, m) = -conj (antiperiodicRoot r (0, m)) := by
  simp [antiperiodicRoot, ← exp_conj, map_ofNat]

/-- The roots have modulus one. -/
theorem norm_antiperiodicRoot (p : Fin 2 × Fin r) : ‖antiperiodicRoot r p‖ = 1 := by
  rw [antiperiodicRoot]
  split_ifs
  · rw [exp_neg_angle, norm_exp_ofReal_mul_I]
  · rw [norm_neg, exp_angle, norm_exp_ofReal_mul_I]

/-- The conjugate of a root is its inverse. -/
theorem antiperiodicRoot_mul_conj (p : Fin 2 × Fin r) :
    antiperiodicRoot r p * conj (antiperiodicRoot r p) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, norm_antiperiodicRoot]
  simp

/-- The imaginary part does not depend on the branch. -/
theorem antiperiodicRoot_im (p : Fin 2 × Fin r) :
    (antiperiodicRoot r p).im = -Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) := by
  rw [antiperiodicRoot]
  split_ifs
  · rw [exp_neg_angle, exp_ofReal_mul_I_im, Real.sin_neg]
  · rw [neg_im, exp_angle, exp_ofReal_mul_I_im]

private theorem angle_mem (m : Fin r) : 0 < 2 * Real.pi * (m + 1 / 2) / (4 * r) ∧
    2 * Real.pi * (m + 1 / 2) / (4 * r) < Real.pi / 2 := by
  have hm : (m : ℝ) + 1 ≤ r := by exact_mod_cast m.2
  have hr : (0 : ℝ) < r := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℕ))]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- The roots lie in the lower half plane. -/
theorem antiperiodicRoot_im_neg (p : Fin 2 × Fin r) : (antiperiodicRoot r p).im < 0 := by
  rw [antiperiodicRoot_im, neg_neg_iff_pos]
  exact Real.sin_pos_of_pos_of_lt_pi (angle_mem _).1
    ((angle_mem _).2.trans (by linarith [Real.pi_pos]))

/-- The inverse of a root is not one of the roots. -/
theorem antiperiodicRoot_mul_ne_one (p q : Fin 2 × Fin r) :
    antiperiodicRoot r p * antiperiodicRoot r q ≠ 1 := fun h ↦ by
  have h₁ : antiperiodicRoot r q = conj (antiperiodicRoot r p) := by
    linear_combination conj (antiperiodicRoot r p) * h -
      antiperiodicRoot r q * antiperiodicRoot_mul_conj p
  have h₂ := congrArg im h₁
  rw [conj_im] at h₂
  linarith [antiperiodicRoot_im_neg p, antiperiodicRoot_im_neg q]

/-- Different labels give different roots. -/
theorem antiperiodicRoot_injective (r : ℕ) : Function.Injective (antiperiodicRoot r) := by
  have hpos (m : Fin r) : (0 : ℝ) < r := by exact_mod_cast m.pos
  have hcos {x y : ℝ} (hx : 0 < x ∧ x < Real.pi) (hy : 0 < y ∧ y < Real.pi)
      (h : Real.cos x = Real.cos y) : x = y :=
    Real.injOn_cos ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ h
  have hπ := Real.pi_pos
  have hre₀ (m : Fin r) :
      (antiperiodicRoot r (0, m)).re = Real.cos (2 * Real.pi * (m + 1 / 2) / (4 * r)) := by
    rw [antiperiodicRoot, ite_eq_left rfl, exp_neg_angle, exp_ofReal_mul_I_re, Real.cos_neg]
  have hre₁ (m : Fin r) : (antiperiodicRoot r (1, m)).re =
      Real.cos (Real.pi - 2 * Real.pi * (m + 1 / 2) / (4 * r)) := by
    rw [antiperiodicRoot, ite_eq_right one_ne_zero, neg_re, exp_angle, exp_ofReal_mul_I_re,
      Real.cos_pi_sub]
  have hinj (m m' : Fin r) (h : 2 * Real.pi * ((m : ℕ) + 1 / 2) / (4 * r) =
      2 * Real.pi * ((m' : ℕ) + 1 / 2) / (4 * r)) : m = m' := by
    have := hpos m
    field_simp at h
    exact Fin.ext (by exact_mod_cast (by linarith : ((m : ℕ) : ℝ) = (m' : ℕ)))
  have hne (m m' : Fin r) : antiperiodicRoot r (0, m) ≠ antiperiodicRoot r (1, m') := fun h ↦ by
    have h₁ := angle_mem m
    have h₂ := angle_mem m'
    have := hcos ⟨h₁.1, by linarith⟩ ⟨by linarith, by linarith⟩
      ((hre₀ m).symm.trans ((congrArg re h).trans (hre₁ m')))
    linarith
  rintro ⟨a, m⟩ ⟨b, m'⟩ h
  have h₁ := angle_mem m
  have h₂ := angle_mem m'
  fin_cases a <;> fin_cases b
  · have := hcos ⟨h₁.1, by linarith⟩ ⟨h₂.1, by linarith⟩
      ((hre₀ m).symm.trans ((congrArg re h).trans (hre₀ m')))
    exact congrArg _ (hinj _ _ this)
  · exact absurd h (hne _ _)
  · exact absurd h.symm (hne _ _)
  · have := hcos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ((hre₁ m).symm.trans ((congrArg re h).trans (hre₁ m')))
    exact congrArg _ (hinj _ _ (by linarith))

/-- The roots solve `w ^ (4 r) = -1`. -/
theorem antiperiodicRoot_pow (p : Fin 2 × Fin r) : antiperiodicRoot r p ^ (4 * r) = -1 := by
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast p.2.pos.ne'
  have h : exp (2 * Real.pi * ((p.2 : ℕ) + 1 / 2) / (4 * r) * I) ^ (4 * r) = -1 := by
    rw [← exp_nat_mul, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
    exact ⟨(p.2 : ℕ), by push_cast; field⟩
  rw [antiperiodicRoot]
  split_ifs
  · rw [neg_mul, exp_neg, inv_pow, h, inv_neg, inv_one]
  · rw [neg_pow, h, Even.neg_one_pow ⟨2 * r, by ring⟩, one_mul]

/-- The powers of two of the roots are orthogonal for the bilinear form. -/
theorem sum_antiperiodicRoot_pow_mul (p q : Fin 2 × Fin r) :
    ∑ x ∈ range (4 * r), antiperiodicRoot r p ^ x * antiperiodicRoot r q ^ x = 0 := by
  simp_rw [← mul_pow]
  rw [geom_sum_eq (antiperiodicRoot_mul_ne_one p q), mul_pow, antiperiodicRoot_pow,
    antiperiodicRoot_pow]
  simp

/-- The powers of different roots are orthogonal. -/
theorem sum_antiperiodicRoot_pow_mul_conj (p q : Fin 2 × Fin r) :
    ∑ x ∈ range (4 * r), antiperiodicRoot r p ^ x * conj (antiperiodicRoot r q) ^ x =
      if p = q then (4 * r : ℂ) else 0 := by
  simp_rw [← mul_pow]
  split_ifs with h
  · subst h
    simp [antiperiodicRoot_mul_conj]
  · have h₁ : antiperiodicRoot r p * conj (antiperiodicRoot r q) ≠ 1 := fun h₂ ↦ by
      refine h (antiperiodicRoot_injective r ?_)
      linear_combination antiperiodicRoot r q * h₂ -
        antiperiodicRoot r p * antiperiodicRoot_mul_conj q
    rw [geom_sum_eq h₁, mul_pow, antiperiodicRoot_pow, ← map_pow, antiperiodicRoot_pow]
    simp

/-- The completeness relation: the real part of the sum over the roots of the products of two
powers. -/
theorem re_sum_conj_antiperiodicRoot_pow_mul {x y : ℕ} (hx : x < 4 * r) (hy : y < 4 * r) :
    (∑ p, conj (antiperiodicRoot r p ^ x) * antiperiodicRoot r p ^ y).re =
      if x = y then (2 * r : ℝ) else 0 := by
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  let A : Matrix ((Fin 2 × Fin r) ⊕ (Fin 2 × Fin r)) (Fin (4 * r)) ℂ := .of fun s x ↦
    s.elim (fun p ↦ antiperiodicRoot r p ^ (x : ℕ)) fun p ↦ conj (antiperiodicRoot r p) ^ (x : ℕ)
  let B : Matrix (Fin (4 * r)) ((Fin 2 × Fin r) ⊕ (Fin 2 × Fin r)) ℂ := .of fun x s ↦
    (4 * r : ℂ)⁻¹ * s.elim (fun p ↦ conj (antiperiodicRoot r p) ^ (x : ℕ))
      fun p ↦ antiperiodicRoot r p ^ (x : ℕ)
  have hconj (p q : Fin 2 × Fin r) : ∑ x ∈ range (4 * r),
      conj (antiperiodicRoot r p) ^ x * conj (antiperiodicRoot r q) ^ x = 0 := by
    simpa using congrArg conj (sum_antiperiodicRoot_pow_mul p q)
  have hAB : A * B = 1 := by
    ext s t
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, mul_left_comm _ (4 * r : ℂ)⁻¹,
      ← mul_sum]
    obtain p | p := s <;> obtain q | q := t <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ite_false]
    · rw [Fin.sum_univ_eq_sum_range fun x ↦ antiperiodicRoot r p ^ x *
        conj (antiperiodicRoot r q) ^ x, sum_antiperiodicRoot_pow_mul_conj]
      split_ifs
      · exact inv_mul_cancel₀ (by simpa using hr)
      · exact mul_zero _
    · rw [Fin.sum_univ_eq_sum_range fun x ↦ antiperiodicRoot r p ^ x * antiperiodicRoot r q ^ x,
        sum_antiperiodicRoot_pow_mul, mul_zero]
    · rw [Fin.sum_univ_eq_sum_range fun x ↦ conj (antiperiodicRoot r p) ^ x *
        conj (antiperiodicRoot r q) ^ x, hconj, mul_zero]
    · simp only [mul_comm (conj (antiperiodicRoot r p) ^ _)]
      rw [Fin.sum_univ_eq_sum_range fun x ↦ antiperiodicRoot r q ^ x *
        conj (antiperiodicRoot r p) ^ x, sum_antiperiodicRoot_pow_mul_conj]
      simp only [eq_comm (a := q)]
      split_ifs
      · exact inv_mul_cancel₀ (by simpa using hr)
      · exact mul_zero _
  have hBA : B * A = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring)).1 hAB
  have h := congrFun (congrFun hBA ⟨x, hx⟩) ⟨y, hy⟩
  simp only [Matrix.mul_apply, A, B, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, mul_assoc, ← mul_sum, Matrix.one_apply, Fin.mk.injEq] at h
  set S := ∑ p, conj (antiperiodicRoot r p ^ x) * antiperiodicRoot r p ^ y with hS
  have h₁ : S + conj S = 4 * r * if x = y then 1 else 0 := by
    rw [← h, mul_inv_cancel_left₀ (by simpa using hr)]
    simp [hS]
  have h₂ := congrArg re h₁
  rw [add_conj] at h₂
  split_ifs at h₂ ⊢ <;> norm_num at h₂ ⊢ <;> linarith

end Complex
