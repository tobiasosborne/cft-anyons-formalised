/-
Copyright (c) 2026 Tobias J. Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias J. Osborne
-/
module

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

/-- Two spans of disjoint selections of coordinate vectors are orthogonal.
Auxiliary to `module: banded-factorisation.two_layers`. -/
theorem span_basisFun_image_le_orthogonal {s t : Set ι} (h : Disjoint s t) :
    span 𝕜 (basisFun ι 𝕜 '' s) ≤ (span 𝕜 (basisFun ι 𝕜 '' t))ᗮ := by
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  change basisFun ι 𝕜 i ∈ (span 𝕜 (basisFun ι 𝕜 '' t))ᗮ
  rw [mem_orthogonal']
  intro x hx
  classical
  simpa [basisFun_apply, inner_single_left] using
    (mem_span_basisFun_image.mp hx i (fun ht => Set.disjoint_left.mp h hi ht))

end EuclideanSpace

namespace Matrix

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ]

/-- The action of a matrix on a coordinate vector is its corresponding column.
Auxiliary to `module: anchored-completion.ordered`. -/
theorem toEuclideanLin_basisFun (A : Matrix ι κ 𝕜) (j : κ) (i : ι) :
    A.toEuclideanLin (EuclideanSpace.basisFun κ 𝕜 j) i = A i j := by
  simp [EuclideanSpace.basisFun_apply, ofLp_toLpLin, mulVec, dotProduct, Pi.single_apply, mul_ite]

/-- Entries of a conjugate-transpose product are inner products of columns.
Auxiliary to `module: anchored-completion.ordered`. -/
theorem inner_toEuclideanLin_basisFun [Fintype ι] (A B : Matrix ι κ 𝕜) (i j : κ) :
    inner 𝕜 (A.toEuclideanLin (EuclideanSpace.basisFun κ 𝕜 i))
      (B.toEuclideanLin (EuclideanSpace.basisFun κ 𝕜 j)) = (Aᴴ * B) i j := by
  rw [← inner_matrix_col_col]
  congr 1 <;> ext k <;> exact toEuclideanLin_basisFun _ _ _

/-- A square matrix with orthonormal columns is unitary.
Auxiliary to `module: banded-factorisation.two_layers`. -/
theorem mem_unitaryGroup_of_orthonormal_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜}
    (h : Orthonormal 𝕜 fun i => A.toEuclideanLin (EuclideanSpace.basisFun ι 𝕜 i)) :
    A ∈ unitaryGroup ι 𝕜 := by
  apply mem_unitaryGroup_iff'.mpr
  ext i j
  change (Aᴴ * A) i j = _
  rw [← inner_toEuclideanLin_basisFun, orthonormal_iff_ite.mp h, Matrix.one_apply]

end Matrix
