/-
Copyright (c) 2026 Tobias J. Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias J. Osborne
-/
module

public import CftAnyons.ForMathlib.FinrankSpan
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Coordinate spans and matrices on Euclidean space -/

@[expose] public section

open scoped Matrix
open Submodule Module

namespace EuclideanSpace

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Membership in a span of coordinate vectors is equivalent to vanishing off the index set.
Auxiliary to `module: anchored-completion.ordered`. -/
theorem mem_span_basisFun_image {s : Set ι} {x : EuclideanSpace 𝕜 ι} :
    x ∈ span 𝕜 (basisFun ι 𝕜 '' s) ↔ ∀ i, i ∉ s → x i = 0 := by
  rw [← OrthonormalBasis.coe_toBasis, Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
    OrthonormalBasis.coe_toBasis_repr_apply, basisFun_repr]
  exact forall_congr' fun _ => by tauto

/-- The span of finitely many coordinate vectors has the expected dimension.
Auxiliary to `module: anchored-completion.ordered`. -/
theorem finrank_span_basisFun_image (s : Finset ι) :
    finrank 𝕜 (span 𝕜 (basisFun ι 𝕜 '' s)) = s.card :=
  ((basisFun ι 𝕜).orthonormal.linearIndependent.linearIndepOn s).finrank_span_image

/-- Two spans of disjoint selections of coordinate vectors are orthogonal.
Auxiliary to `module: banded-factorisation.two_layers`. -/
theorem span_basisFun_image_le_orthogonal {s t : Set ι} (h : Disjoint s t) :
    span 𝕜 (basisFun ι 𝕜 '' s) ≤ (span 𝕜 (basisFun ι 𝕜 '' t))ᗮ := by
  rw [← isOrtho_iff_le, isOrtho_span]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  exact (basisFun ι 𝕜).orthonormal.inner_eq_zero (h.ne_of_mem hi hj)

end EuclideanSpace

namespace Matrix

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ]

/-- The action of a matrix on a coordinate vector is its corresponding column.
Auxiliary to `module: anchored-completion.ordered`. -/
theorem toEuclideanLin_basisFun (A : Matrix ι κ 𝕜) (j : κ) :
    A.toEuclideanLin (EuclideanSpace.basisFun κ 𝕜 j) = WithLp.toLp 2 (A.col j) := by
  rw [EuclideanSpace.basisFun_apply]
  exact congrArg (WithLp.toLp 2) (A.mulVec_single_one j)

/-- A one-sided matrix inverse acts as a one-sided inverse on Euclidean space.
Auxiliary to `module: anchored-completion.ordered`. -/
theorem leftInverse_toEuclideanLin [Fintype ι] [DecidableEq ι] {A : Matrix κ ι 𝕜}
    {B : Matrix ι κ 𝕜} (h : A * B = 1) :
    Function.LeftInverse A.toEuclideanLin B.toEuclideanLin := fun x => by
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, h, toLpLin_one, LinearMap.id_apply]

/-- A matrix with orthonormal columns preserves inner products.
Auxiliary to `module: banded-factorisation.two_layers`. -/
theorem inner_toEuclideanLin_toEuclideanLin [Fintype ι] {A : Matrix ι κ 𝕜}
    (h : Aᴴ * A = 1) (x y : EuclideanSpace 𝕜 κ) :
    inner 𝕜 (A.toEuclideanLin x) (A.toEuclideanLin y) = inner 𝕜 x y := by
  classical
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    leftInverse_toEuclideanLin h]

omit [Fintype κ] in
/-- The columns of a matrix are orthonormal exactly when the matrix is an isometry.
Auxiliary to `module: anchored-completion.ordered`. -/
theorem orthonormal_col_iff [Fintype ι] {A : Matrix ι κ 𝕜} :
    Orthonormal 𝕜 (fun j => (WithLp.toLp 2 (A.col j) : EuclideanSpace 𝕜 ι)) ↔ Aᴴ * A = 1 := by
  rw [orthonormal_iff_ite, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by rw [← inner_matrix_col_col, Matrix.one_apply]; rfl

/-- A square matrix is unitary exactly when its columns are orthonormal.
Auxiliary to `module: anchored-completion.ordered`. -/
theorem mem_unitaryGroup_iff_orthonormal_col {A : Matrix κ κ 𝕜} :
    A ∈ unitaryGroup κ 𝕜 ↔
      Orthonormal 𝕜 (fun j => (WithLp.toLp 2 (A.col j) : EuclideanSpace 𝕜 κ)) :=
  mem_unitaryGroup_iff'.trans orthonormal_col_iff.symm

end Matrix
