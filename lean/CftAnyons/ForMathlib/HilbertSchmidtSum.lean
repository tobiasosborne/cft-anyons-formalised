/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Hilbert–Schmidt sum of a bounded operator

For a bounded operator `A` between Hilbert spaces the sum `∑' i, ‖A (b i)‖ₑ ^ 2` over a Hilbert
basis `b` is the square of the Hilbert–Schmidt norm of `A`, with values in `[0, ∞]`.

## Main results

* `summable_norm_sq_iff_tsum_eNorm_sq_ne_top`: square summability read in `[0, ∞]`.
* `HilbertBasis.tsum_eNorm_inner_sq`: the Parseval identity in `[0, ∞]`.
* `HilbertBasis.tsum_eNorm_apply_sq_eq_of_inner_eq`: the sum is the same for two maps that are
  adjoint to each other. `ContinuousLinearMap.tsum_eNorm_adjoint_apply_sq` states it for `A†`.
* `ContinuousLinearMap.tsum_eNorm_apply_sq_eq`: the sum does not depend on the basis.
* `ContinuousLinearMap.tsum_eNorm_comp_apply_sq_le_left`,
  `ContinuousLinearMap.tsum_eNorm_comp_apply_sq_le_right`: the bounds for products.
-/

@[expose] public section

open scoped ENNReal InnerProduct

/-- A family is square summable if and only if the sum of its squared norms in `[0, ∞]` is
finite. -/
theorem summable_norm_sq_iff_tsum_eNorm_sq_ne_top {ι E : Type*} [SeminormedAddCommGroup E]
    {f : ι → E} : (Summable fun i ↦ ‖f i‖ ^ 2) ↔ ∑' i, ‖f i‖ₑ ^ 2 ≠ ∞ := by
  simp only [eNorm_eq_nnNorm, ← ENNReal.coe_pow, ENNReal.tsum_coe_ne_top_iff_summable,
    ← coe_nnNorm, ← NNReal.coe_pow, NNReal.summable_coe]

variable {𝕜 ι κ E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

namespace HilbertBasis

/-- A space with a Hilbert basis is complete. -/
theorem completeSpace (b : HilbertBasis ι 𝕜 E) : CompleteSpace E :=
  (completeSpace_congr (e := b.repr.toEquiv) b.repr.isometry.isUniformEmbedding).mpr inferInstance

/-- The Parseval identity in `[0, ∞]`. -/
theorem tsum_eNorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i, ‖inner 𝕜 (b i) x‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have h : HasSum (fun i ↦ ‖inner 𝕜 (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
    have := (b.hasSum_inner_mul_inner x x).mapL (RCLike.reCLM (K := 𝕜))
    simp only [RCLike.reCLM_apply, inner_self_eq_norm_sq] at this
    refine this.congr_fun fun i ↦ ?_
    rw [← inner_conj_symm x, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have h' := (NNReal.hasSum_coe (f := fun i ↦ ‖inner 𝕜 (b i) x‖₊ ^ 2) (r := ‖x‖₊ ^ 2)).mp
    (by simpa using h)
  simpa [eNorm_eq_nnNorm] using (ENNReal.hasSum_coe.mpr h').tsum_eq

/-- If two maps are adjoint to each other, the sums of the squared norms of their values on Hilbert
bases agree in `[0, ∞]`. -/
theorem tsum_eNorm_apply_sq_eq_of_inner_eq (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    {A : E → F} {B : F → E} (h : ∀ x y, inner 𝕜 (A x) y = inner 𝕜 x (B y)) :
    ∑' i, ‖A (b i)‖ₑ ^ 2 = ∑' j, ‖B (c j)‖ₑ ^ 2 := by
  simp only [← c.tsum_eNorm_inner_sq (A _), ← b.tsum_eNorm_inner_sq (B _)]
  rw [tsum_comm]
  refine tsum_congr fun j ↦ tsum_congr fun i ↦ ?_
  rw [← h, ← inner_conj_symm, RCLike.eNorm_conj]

end HilbertBasis

namespace ContinuousLinearMap

section Adjoint

variable [CompleteSpace E] [CompleteSpace F]

/-- The Hilbert–Schmidt sums of an operator and of its adjoint agree in `[0, ∞]`. -/
theorem tsum_eNorm_adjoint_apply_sq (A : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) : ∑' j, ‖(A†) (c j)‖ₑ ^ 2 = ∑' i, ‖A (b i)‖ₑ ^ 2 :=
  (b.tsum_eNorm_apply_sq_eq_of_inner_eq c fun x y ↦ (adjoint_inner_right A x y).symm).symm

end Adjoint

/-- The Hilbert–Schmidt sum of an operator does not depend on the Hilbert basis. -/
theorem tsum_eNorm_apply_sq_eq [CompleteSpace F] (A : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (b' : HilbertBasis κ 𝕜 E) : ∑' i, ‖A (b i)‖ₑ ^ 2 = ∑' j, ‖A (b' j)‖ₑ ^ 2 := by
  have := b.completeSpace
  obtain ⟨w, c, -⟩ := exists_hilbertBasis 𝕜 F
  rw [← A.tsum_eNorm_adjoint_apply_sq b c, A.tsum_eNorm_adjoint_apply_sq b' c]

/-- The bound for a bounded operator on the left. It holds for every family of vectors. -/
theorem tsum_eNorm_comp_apply_sq_le_left (B : F →L[𝕜] G) (A : E →L[𝕜] F) (v : ι → E) :
    ∑' i, ‖(B ∘L A) (v i)‖ₑ ^ 2 ≤ ‖B‖ₑ ^ 2 * ∑' i, ‖A (v i)‖ₑ ^ 2 := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  rw [← mul_pow, comp_apply]
  gcongr
  exact B.le_opENorm _

/-- The bound for a bounded operator on the right. -/
theorem tsum_eNorm_comp_apply_sq_le_right [CompleteSpace G] (A : F →L[𝕜] G) (B : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    ∑' i, ‖(A ∘L B) (b i)‖ₑ ^ 2 ≤ ‖B‖ₑ ^ 2 * ∑' j, ‖A (c j)‖ₑ ^ 2 := by
  have := b.completeSpace
  have := c.completeSpace
  obtain ⟨w, d, -⟩ := exists_hilbertBasis 𝕜 G
  rw [← tsum_eNorm_adjoint_apply_sq _ b d, ← A.tsum_eNorm_adjoint_apply_sq c d, adjoint_comp]
  convert tsum_eNorm_comp_apply_sq_le_left (B†) (A†) d using 3
  simp [eNorm_eq_nnNorm]

end ContinuousLinearMap
