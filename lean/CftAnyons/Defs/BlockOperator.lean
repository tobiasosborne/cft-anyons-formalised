/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.PiLpBlocks
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Block operators on finite Hilbert sums -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

noncomputable section

variable {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℂ (F i)]

variable [DecidableEq ι] in
/-- An operator reading the `a` component and writing only the `b` component.
`db: block-operator` -/
def blockOp (a b : ι) (T : F a →L[ℂ] F b) : PiLp 2 F →L[ℂ] PiLp 2 F :=
  (PiLp.continuousLinearEquiv 2 ℂ F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ F b ∘L T ∘L PiLp.proj 2 F a

/-- The operator acting by `T i` on each component `i` separately. `db: block-diagonal` -/
def blockDiag (T : ∀ i, F i →L[ℂ] F i) : PiLp 2 F →L[ℂ] PiLp 2 F :=
  (PiLp.continuousLinearEquiv 2 ℂ F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.piMap T ∘L (PiLp.continuousLinearEquiv 2 ℂ F).toContinuousLinearMap

/-- Read one component of the block-diagonal operator. `db: block-diagonal` -/
@[simp]
theorem blockDiag_apply (T : ∀ i, F i →L[ℂ] F i) (x : PiLp 2 F) (i : ι) :
    blockDiag T x i = T i (x i) := rfl

variable [DecidableEq ι] in
/-- A single block outputs a vector supported at its target index. `db: block-operator` -/
theorem blockOp_apply (a b : ι) (T : F a →L[ℂ] F b) (x : PiLp 2 F) :
    blockOp a b T x = PiLp.single 2 b (T (x a)) := rfl

variable [Fintype ι]

variable [DecidableEq ι] [∀ i, CompleteSpace (F i)] in
/-- Taking the adjoint reverses a block and takes its fibre adjoint. `db: block-operator` -/
@[simp]
theorem blockOp_adjoint (a b : ι) (T : F a →L[ℂ] F b) :
    (blockOp a b T).adjoint = blockOp b a T.adjoint := by
  ext x : 1
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, blockOp_apply, PiLp.inner_single_left,
    blockOp_apply, PiLp.inner_single_right, ContinuousLinearMap.adjoint_inner_right]

variable [∀ i, CompleteSpace (F i)] in
/-- Taking the adjoint of a block-diagonal operator takes the adjoint of every block.
`db: block-diagonal` -/
@[simp]
theorem blockDiag_adjoint (T : ∀ i, F i →L[ℂ] F i) :
    (blockDiag T).adjoint = blockDiag fun i ↦ (T i).adjoint := by
  ext x : 1
  apply ext_inner_left ℂ
  intro y
  simp only [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, blockDiag_apply]

variable [∀ i, CompleteSpace (F i)] in
/-- A block-diagonal operator with self-adjoint blocks is self-adjoint. `db: block-diagonal` -/
theorem isSelfAdjoint_blockDiag {T : ∀ i, F i →L[ℂ] F i} (hT : ∀ i, IsSelfAdjoint (T i)) :
    IsSelfAdjoint (blockDiag T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', blockDiag_adjoint]
  simp only [fun i ↦ (hT i).adjoint_eq]

/-- The diagonal with real scalars contributes a weighted sum of squared component norms.
`db: block-diagonal` -/
theorem re_inner_blockDiag_real (c : ι → ℝ) (x : PiLp 2 F) :
    RCLike.re ⟪x, blockDiag (fun i ↦ (c i : ℂ) • 1) x⟫_ℂ = ∑ i, c i * ‖x i‖ ^ 2 := by
  change RCLike.reLm (K := ℂ) _ = _
  simp only [PiLp.inner_apply, blockDiag_apply, smul_apply, one_apply_eq_self,
    inner_smul_right, inner_self_eq_norm_sq_to_K, map_sum]
  congr 1
  funext i
  change Complex.re ((c i : ℂ) * (‖x i‖ : ℂ) ^ 2) = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- A block-diagonal operator has norm at most a common bound of its blocks.
`db: block-diagonal` -/
theorem norm_blockDiag_le {T : ∀ i, F i →L[ℂ] F i} {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) :
    ‖blockDiag T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [blockDiag_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((T i).le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))) 2

end

end CftAnyons
