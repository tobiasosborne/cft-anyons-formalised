/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OrthonormalDiagonal
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The algebra of operators diagonal in an orthonormal basis

Products, scalar multiples, adjoints, exponentials and order bounds of the operators
`OrthonormalBasis.diagonalCLM` are computed on the diagonal entries.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace OrthonormalBasis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (b : OrthonormalBasis ι ℂ E)

omit [FiniteDimensional ℂ E] in
/-- Continuous linear maps that agree on an orthonormal basis are equal. -/
theorem continuousLinearMap_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U V : E →L[ℂ] F} (h : ∀ i, U (b i) = V (b i)) : U = V :=
  ContinuousLinearMap.coe_injective (b.toBasis.ext (by simpa using h))

/-- The operator with all diagonal entries one is the identity. -/
theorem diagonalCLM_one : b.diagonalCLM 1 = 1 := by
  refine b.continuousLinearMap_ext fun i ↦ ?_
  rw [diagonalCLM_apply_basis, Pi.one_apply, one_smul, one_apply_eq_self]

/-- Diagonal operators multiply entrywise. -/
theorem diagonalCLM_mul (z w : ι → ℂ) :
    b.diagonalCLM z * b.diagonalCLM w = b.diagonalCLM (z * w) := by
  refine b.continuousLinearMap_ext fun i ↦ ?_
  rw [mul_apply_eq_comp, diagonalCLM_apply_basis, map_smul,
    diagonalCLM_apply_basis, diagonalCLM_apply_basis, smul_smul, Pi.mul_apply, mul_comm]

/-- Scalar multiples of diagonal operators are taken entrywise. -/
theorem smul_diagonalCLM (c : ℂ) (z : ι → ℂ) :
    c • b.diagonalCLM z = b.diagonalCLM (c • z) := by
  refine b.continuousLinearMap_ext fun i ↦ ?_
  rw [smul_apply, diagonalCLM_apply_basis, diagonalCLM_apply_basis, smul_smul,
    Pi.smul_apply, smul_eq_mul]

/-- The adjoint of a diagonal operator has the conjugate entries. -/
theorem star_diagonalCLM [CompleteSpace E] (z : ι → ℂ) :
    star (b.diagonalCLM z) = b.diagonalCLM (star z) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [← b.repr.inner_map_map _ y, ← b.repr.inner_map_map x]
  simp only [PiLp.inner_apply, repr_diagonalCLM, RCLike.inner_apply, map_mul, Pi.star_apply,
    RCLike.star_def, RCLike.conj_conj]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The exponential of a diagonal operator is taken entrywise. -/
theorem exp_diagonalCLM [CompleteSpace E] (z : ι → ℂ) :
    NormedSpace.exp (b.diagonalCLM z) = b.diagonalCLM fun i ↦ Complex.exp (z i) := by
  refine b.continuousLinearMap_ext fun i ↦ ?_
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ _ _ (b.diagonalCLM_apply_basis z i),
    diagonalCLM_apply_basis, Complex.exp_eq_exp_ℂ]

/-- A diagonal operator with nonnegative entries is nonnegative. -/
theorem diagonalCLM_nonneg [CompleteSpace E] {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    0 ≤ b.diagonalCLM fun i ↦ (z i : ℂ) :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (b.isPositive_of_apply_eq_smul _ z hz fun i ↦ b.diagonalCLM_apply_basis _ i)

/-- A diagonal operator with entries at most `c` is at most `c`. -/
theorem diagonalCLM_le_smul_one [CompleteSpace E] {z : ι → ℝ} {c : ℝ} (hz : ∀ i, z i ≤ c) :
    b.diagonalCLM (fun i ↦ (z i : ℂ)) ≤ (c : ℂ) • 1 := by
  rw [← sub_nonneg]
  convert b.diagonalCLM_nonneg fun i ↦ sub_nonneg.mpr (hz i) using 1
  refine b.continuousLinearMap_ext fun i ↦ ?_
  simp [sub_smul]

end OrthonormalBasis
