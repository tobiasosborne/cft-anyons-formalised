/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Operators of the form `A ⊗ 1` on a finite sum of copies of one space

An operator `T` on `⨁_{i : ι} X` whose blocks are scalars, `⟪x_{i'}, T x_i⟫ = a_{i'i} ⟪x', x⟫`,
acts as `A ⊗ 1` for the operator `A` on `ℂ^ι` with matrix elements `a_{i'i}`. Its form is the sum of
the forms of `A` over the coordinates of `X` in an orthonormal basis, so `T` is positive when `A`
is.

## Main results

* `PiLp.inner_apply_eq_sum_of_inner_single`: the form of `T` as a sum of forms of `A`.
* `PiLp.isPositive_of_inner_single`: `T` is positive if `A` is.
-/

@[expose] public section

open scoped InnerProductSpace

namespace PiLp

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

/-- A vector of a finite sum is the sum of its components. -/
theorem sum_single_apply_self {α : ι → Type*} [∀ i, NormedAddCommGroup (α i)]
    [∀ i, InnerProductSpace ℂ (α i)] (x : PiLp 2 α) : ∑ i, single 2 i (x i) = x := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j
    (fun i _ hi ↦ single_eq_of_ne _ (Ne.symm hi) _) (by simp), single_eq_same]

omit [FiniteDimensional ℂ X] in
/-- If the blocks of `T` on `⨁_{i : ι} X` are the matrix elements of `A` on `ℂ^ι` times the inner
product of `X`, then the form of `T` at `x` is the sum over an orthonormal basis `b` of `X` of the
forms of `A` at the coordinate vectors `(⟪b k, x i⟫)_i`. -/
theorem inner_apply_eq_sum_of_inner_single (T : PiLp 2 (fun _ : ι ↦ X) →L[ℂ] PiLp 2 (fun _ : ι ↦ X))
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (h : ∀ i i' (v v' : X), ⟪single 2 i' v', T (single 2 i v)⟫_ℂ =
      ⟪EuclideanSpace.single i' 1, A (EuclideanSpace.single i 1)⟫_ℂ * ⟪v', v⟫_ℂ)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ X) (x : PiLp 2 (fun _ : ι ↦ X)) :
    ⟪x, T x⟫_ℂ = ∑ k, ⟪(WithLp.toLp 2 fun i ↦ ⟪b k, x i⟫_ℂ : EuclideanSpace ℂ ι),
      A (WithLp.toLp 2 fun i ↦ ⟪b k, x i⟫_ℂ)⟫_ℂ := by
  have hy (y : EuclideanSpace ℂ ι) : y = ∑ i, y i • EuclideanSpace.single i (1 : ℂ) := by
    ext j
    simp [Pi.single_apply]
  have hA (y : EuclideanSpace ℂ ι) : ⟪y, A y⟫_ℂ = ∑ i', ∑ i, (starRingEnd ℂ (y i') * y i) *
      ⟪EuclideanSpace.single i' 1, A (EuclideanSpace.single i 1)⟫_ℂ := by
    conv_lhs => rw [hy y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  conv_lhs => rw [← sum_single_apply_self x]
  simp only [map_sum, sum_inner, inner_sum, h, hA, ← b.sum_inner_mul_inner (x _) (x _),
    Finset.mul_sum, inner_conj_symm]
  conv_lhs => enter [2, i']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- An operator on `⨁_{i : ι} X` whose blocks are the matrix elements of a positive operator `A`
on `ℂ^ι` times the inner product of `X` is positive. -/
theorem isPositive_of_inner_single (T : PiLp 2 (fun _ : ι ↦ X) →L[ℂ] PiLp 2 (fun _ : ι ↦ X))
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hA : A.IsPositive)
    (h : ∀ i i' (v v' : X), ⟪single 2 i' v', T (single 2 i v)⟫_ℂ =
      ⟪EuclideanSpace.single i' 1, A (EuclideanSpace.single i 1)⟫_ℂ * ⟪v', v⟫_ℂ) :
    T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hx : ⟪T x, x⟫_ℂ = ∑ k, ⟪A (WithLp.toLp 2 fun i ↦ ⟪stdOrthonormalBasis ℂ X k, x i⟫_ℂ),
      (WithLp.toLp 2 fun i ↦ ⟪stdOrthonormalBasis ℂ X k, x i⟫_ℂ : EuclideanSpace ℂ ι)⟫_ℂ := by
    rw [← inner_conj_symm, inner_apply_eq_sum_of_inner_single T A h (stdOrthonormalBasis ℂ X),
      map_sum]
    simp only [inner_conj_symm]
  have hk := fun k ↦ (ContinuousLinearMap.isPositive_iff_complex A).mp hA
    (WithLp.toLp 2 fun i ↦ ⟪stdOrthonormalBasis ℂ X k, x i⟫_ℂ)
  rw [hx, map_sum]
  refine ⟨?_, Finset.sum_nonneg fun k _ ↦ (hk k).2⟩
  push_cast
  exact Finset.sum_congr rfl fun k _ ↦ (hk k).1

end PiLp
