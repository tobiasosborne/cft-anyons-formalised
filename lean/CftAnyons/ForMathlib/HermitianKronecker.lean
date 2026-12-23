/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A Hermitian matrix on pairs is a sum of Kronecker products of Hermitian matrices

The matrices `((1 + i) E p q + (1 - i) E q p) / 2`, for all pairs `(p, q)`, are a basis of the
Hermitian matrices that needs no order of the index type. The coefficients of a Hermitian matrix on
pairs in this basis are Hermitian again.
-/

@[expose] public section

open scoped Kronecker

namespace Matrix

/-- A Hermitian matrix on `m × k` is a sum of `card (m × m)` Kronecker products of Hermitian
matrices. -/
theorem IsHermitian.exists_eq_sum_kronecker {m k : Type*} [Fintype m]
    {T : Matrix (m × k) (m × k) ℂ} (hT : T.IsHermitian) :
    ∃ (P : m × m → Matrix m m ℂ) (Q : m × m → Matrix k k ℂ),
      (∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) ∧ T = ∑ α, P α ⊗ₖ Q α := by
  classical
  let c : ℂ := (1 + Complex.I) / 2
  have hc : star c = (1 - Complex.I) / 2 := by simp [c, sub_eq_add_neg]
  refine ⟨fun α ↦ of fun i j ↦ (if α = (i, j) then c else 0) + if α = (j, i) then star c else 0,
    fun α ↦ of fun x y ↦ star c * T (α.1, x) (α.2, y) + c * T (α.2, x) (α.1, y),
    fun α ↦ ⟨?_, ?_⟩, ?_⟩
  · ext i j
    simp only [conjTranspose_apply, of_apply, star_add, apply_ite star, star_star, star_zero]
    exact add_comm _ _
  · ext x y
    have h (p q : m) : star (T (p, y) (q, x)) = T (q, x) (p, y) := hT.apply _ _
    simp only [conjTranspose_apply, of_apply, star_add, star_mul', star_star, h]
    exact add_comm _ _
  · ext ⟨p, x⟩ ⟨q, y⟩
    simp only [Matrix.sum_apply, kronecker_apply, of_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hc]
    linear_combination ((T (p, x) (q, y) - T (q, x) (p, y)) / 2) * Complex.I_mul_I

end Matrix
