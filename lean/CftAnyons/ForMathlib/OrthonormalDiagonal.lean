/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.DiagonalBasis
public import CftAnyons.ForMathlib.OperatorExponential
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Continuous operators diagonal in a finite orthonormal basis -/

@[expose] public section

open scoped InnerProductSpace

namespace OrthonormalBasis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The operator acting on each orthonormal basis vector by the given eigenvalue.
Auxiliary to `module: alternating-register.exists_register`. -/
noncomputable def diagonalCLM (b : OrthonormalBasis ι ℂ E) (z : ι → ℂ) : E →L[ℂ] E :=
  (b.toBasis.constr ℂ fun i ↦ z i • b i).toContinuousLinearMap

/-- The prescribed eigenvalues of the diagonal operator.
Auxiliary to `module: alternating-register.exists_register`. -/
@[simp] theorem diagonalCLM_apply_basis (b : OrthonormalBasis ι ℂ E) (z : ι → ℂ) (i : ι) :
    b.diagonalCLM z (b i) = z i • b i := by
  change (b.toBasis.constr ℂ fun j ↦ z j • b j) (b i) = _
  exact b.toBasis.constr_basis ℂ (fun j ↦ z j • b j) i

/-- A diagonal operator multiplies each basis coefficient by its eigenvalue.
Auxiliary to `module: alternating-register.exists_register`. -/
theorem repr_diagonalCLM (b : OrthonormalBasis ι ℂ E) (z : ι → ℂ) (x : E) (i : ι) :
    b.repr (b.diagonalCLM z x) i = z i * b.repr x i := by
  change b.repr ((b.diagonalCLM z : E →ₗ[ℂ] E) x) i = _
  simpa only [Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply] using
    b.toBasis.coord_apply_diagonal (b.diagonalCLM z : E →ₗ[ℂ] E) z
      (by simp [b.coe_toBasis]) x i

/-- An operator with real diagonal entries in an orthonormal basis is self-adjoint.
Auxiliary to `module: alternating-register.exists_register`. -/
theorem isSelfAdjoint_diagonalCLM [CompleteSpace E] (b : OrthonormalBasis ι ℂ E) (z : ι → ℝ) :
    IsSelfAdjoint (b.diagonalCLM fun i ↦ (z i : ℂ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  let D := b.diagonalCLM fun i ↦ (z i : ℂ)
  change ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ
  rw [← b.repr.inner_map_map (D x) y, ← b.repr.inner_map_map x (D y)]
  simp only [PiLp.inner_apply, D, repr_diagonalCLM, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-- Positivity of an operator with nonnegative eigenvalues in a complete orthonormal basis.
Auxiliary to `module: alternating-register.exists_register`. -/
theorem isPositive_of_apply_eq_smul (b : OrthonormalBasis ι ℂ E) (A : E →L[ℂ] E)
    (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (hA : ∀ i, A (b i) = (z i : ℂ) • b i) :
    A.IsPositive := by
  have he : A = b.diagonalCLM (fun i ↦ (z i : ℂ)) := by
    apply ContinuousLinearMap.coe_injective
    exact b.toBasis.ext (by simpa [b.coe_toBasis] using hA)
  rw [he, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  let D := b.diagonalCLM fun i ↦ (z i : ℂ)
  change ((⟪D x, x⟫_ℂ).re : ℂ) = ⟪D x, x⟫_ℂ ∧ 0 ≤ (⟪D x, x⟫_ℂ).re
  rw [← b.repr.inner_map_map (D x) x]
  have hi (i : ι) :
      ⟪b.repr (D x) i, b.repr x i⟫_ℂ =
        ((z i * ‖b.repr x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [show D x = b.diagonalCLM (fun j ↦ (z j : ℂ)) x from rfl, repr_diagonalCLM]
    change ⟪(z i : ℂ) • b.repr x i, b.repr x i⟫_ℂ = _
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal,
      Complex.ofReal_mul, Complex.ofReal_pow]
    rfl
  rw [PiLp.inner_apply]
  simp_rw [hi]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact ⟨rfl, Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz i) (sq_nonneg _)⟩

/-- The exponential of a scalar multiple of a real diagonal in an orthonormal basis.
Auxiliary to `module: alternating-register.exists_register`. -/
theorem exp_smul_diagonalCLM [CompleteSpace E] (b : OrthonormalBasis ι ℂ E) (z : ι → ℝ) (c : ℂ) :
    NormedSpace.exp (c • b.diagonalCLM (fun i ↦ (z i : ℂ))) =
      b.diagonalCLM (fun i ↦ Complex.exp (c * z i)) := by
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  simp only [ContinuousLinearMap.coe_coe, b.coe_toBasis, diagonalCLM_apply_basis]
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ _ (c * z i),
    ← Complex.exp_eq_exp_ℂ]
  simp only [smul_apply, diagonalCLM_apply_basis, smul_smul]

/-- An operator whose orthonormal-basis eigenvalues have norm one preserves norms.
Auxiliary to `module: alternating-register.exists_register`. -/
theorem norm_diagonalCLM (b : OrthonormalBasis ι ℂ E) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (x : E) : ‖b.diagonalCLM z x‖ = ‖x‖ := by
  rw [← b.repr.norm_map, ← b.repr.norm_map x, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [repr_diagonalCLM, norm_mul, hz, one_mul]

end OrthonormalBasis
