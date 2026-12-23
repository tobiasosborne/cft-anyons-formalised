/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The product of two Hilbert–Schmidt operators as a sum over the natural numbers

A square summable family has countably many nonzero members. So the expansion of a product of two
Hilbert–Schmidt operators in a Hilbert basis with any index set is a sum over `ℕ`.

## Main results

* `Summable.countable_support_of_norm_sq`: the support of a square summable family is countable.
* `HilbertBasis.hasSum_inner_adjoint_mul_inner`: the expansion of a product in a Hilbert basis.
* `HilbertBasis.exists_nat_hasSum_inner_mul_inner`: the matrix elements of the product as sums of
  products of inner products with two square summable sequences.
-/

public section

open scoped InnerProductSpace

/-- The support of a square summable family is countable. -/
theorem Summable.countable_support_of_norm_sq {ι E : Type*} [NormedAddCommGroup E] {f : ι → E}
    (hf : Summable fun i ↦ ‖f i‖ ^ 2) : (Function.support f).Countable := by
  refine hf.countable_support.mono fun i hi ↦ ?_
  simpa using hi

namespace HilbertBasis

variable {𝕜 ι E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- The expansion of a product of two operators in a Hilbert basis of the space between them. -/
theorem hasSum_inner_adjoint_mul_inner (b : HilbertBasis ι 𝕜 E) (S : E →L[𝕜] F) (T : G →L[𝕜] E)
    (ξ : G) (ζ : F) :
    HasSum (fun i ↦ ⟪T.adjoint (b i), ξ⟫_𝕜 * ⟪ζ, S (b i)⟫_𝕜) ⟪ζ, S (T ξ)⟫_𝕜 := by
  refine (((b.hasSum_repr (T ξ)).mapL S).mapL (innerSL 𝕜 ζ)).congr_fun fun i ↦ ?_
  rw [b.repr_apply_apply, map_smul, map_smul, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.adjoint_inner_left]

/-- If the operators `S` and `T†` are Hilbert–Schmidt, then the matrix elements of `S T` are sums
over `ℕ` with two square summable sequences, for a Hilbert basis with any index set. -/
theorem exists_nat_hasSum_inner_mul_inner (b : HilbertBasis ι 𝕜 E) {S : E →L[𝕜] F}
    {T : G →L[𝕜] E} (hS : Summable fun i ↦ ‖S (b i)‖ ^ 2)
    (hT : Summable fun i ↦ ‖T.adjoint (b i)‖ ^ 2) :
    ∃ (x : ℕ → F) (y : ℕ → G), (Summable fun n ↦ ‖x n‖ ^ 2) ∧ (Summable fun n ↦ ‖y n‖ ^ 2) ∧
      ∀ (ξ : G) (ζ : F), HasSum (fun n ↦ ⟪y n, ξ⟫_𝕜 * ⟪ζ, x n⟫_𝕜) ⟪ζ, S (T ξ)⟫_𝕜 := by
  let s : Set ι := Function.support (fun i ↦ S (b i)) ∪ Function.support fun i ↦ T.adjoint (b i)
  have hs : s.Countable := hS.countable_support_of_norm_sq.union hT.countable_support_of_norm_sq
  have hSs (i : ι) (hi : i ∉ s) : S (b i) = 0 := by
    simpa using fun h ↦ hi (Or.inl h)
  have hTs (i : ι) (hi : i ∉ s) : T.adjoint (b i) = 0 := by
    simpa using fun h ↦ hi (Or.inr h)
  have : Countable s := hs.to_subtype
  obtain ⟨j, hj⟩ := exists_injective_nat s
  let x : ℕ → F := Function.extend j (fun i ↦ S (b i)) 0
  let y : ℕ → G := Function.extend j (fun i ↦ T.adjoint (b i)) 0
  have hx (i : s) : x (j i) = S (b i) := hj.extend_apply _ _ i
  have hy (i : s) : y (j i) = T.adjoint (b i) := hj.extend_apply _ _ i
  have hx0 (n : ℕ) (hn : n ∉ Set.range j) : x n = 0 := Function.extend_apply' _ _ _ hn
  have hy0 (n : ℕ) (hn : n ∉ Set.range j) : y n = 0 := Function.extend_apply' _ _ _ hn
  refine ⟨x, y, ?_, ?_, fun ξ ζ ↦ ?_⟩
  · refine (hj.summable_iff fun n hn ↦ by simp [hx0 n hn]).1 ?_
    simpa only [Function.comp_def, hx] using hS.subtype (· ∈ s)
  · refine (hj.summable_iff fun n hn ↦ by simp [hy0 n hn]).1 ?_
    simpa only [Function.comp_def, hy] using hT.subtype (· ∈ s)
  · refine (hj.hasSum_iff fun n hn ↦ by simp [hx0 n hn]).1 ?_
    have h := (hasSum_subtype_iff_of_support_subset (s := s) fun i hi ↦ ?_).2
      (b.hasSum_inner_adjoint_mul_inner S T ξ ζ)
    · simpa only [Function.comp_def, hx, hy] using h
    · by_contra his
      simp [hSs i his] at hi

end HilbertBasis
