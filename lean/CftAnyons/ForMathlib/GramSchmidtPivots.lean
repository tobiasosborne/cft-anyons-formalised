/-
Copyright (c) 2026 Tobias J. Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias J. Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # Ranks of prefixes in Gram–Schmidt -/

@[expose] public section

open Submodule Module

namespace InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι]

open scoped Classical in
private theorem finrank_span_gramSchmidtNormed_image (f : ι → E) (s : Finset ι) :
    finrank 𝕜 (span 𝕜 (gramSchmidtNormed 𝕜 f '' (s : Set ι))) =
      (s.filter fun i => gramSchmidtNormed 𝕜 f i ≠ 0).card := by
  classical
  let t := s.filter fun i => gramSchmidtNormed 𝕜 f i ≠ 0
  let v : t → E := fun i => gramSchmidtNormed 𝕜 f i
  have hspan : span 𝕜 (gramSchmidtNormed 𝕜 f '' (s : Set ι)) = span 𝕜 (Set.range v) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      by_cases hz : gramSchmidtNormed 𝕜 f i = 0
      · rw [hz]
        exact zero_mem _
      · exact subset_span ⟨⟨i, Finset.mem_filter.mpr ⟨hi, hz⟩⟩, rfl⟩
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨i, (Finset.mem_filter.mp i.property).1, rfl⟩
  have hv : Orthonormal 𝕜 v :=
    (gramSchmidtNormed_orthonormal' (𝕜 := 𝕜) f).comp
      (fun i : t => ⟨i, (Finset.mem_filter.mp i.property).2⟩)
      (fun _ _ h => Subtype.ext <|
        congrArg (fun x : { i | gramSchmidtNormed 𝕜 f i ≠ 0 } => (x : ι)) h)
  rw [hspan, finrank_span_eq_card hv.linearIndependent, Fintype.card_coe]

/-- The non-pivot count is the size of the selection minus its span dimension.
Auxiliary to `module: anchored-completion.ordered`. -/
theorem finrank_span_gramSchmidtNormed_image_add_card_zeros (f : ι → E) (s : Finset ι)
    [DecidablePred fun i => gramSchmidtNormed 𝕜 f i = 0] :
    finrank 𝕜 (span 𝕜 (gramSchmidtNormed 𝕜 f '' (s : Set ι))) +
      (s.filter fun i => gramSchmidtNormed 𝕜 f i = 0).card = s.card := by
  rw [finrank_span_gramSchmidtNormed_image, add_comm]
  convert Finset.card_filter_add_card_filter_not (s := s)
    (fun i => gramSchmidtNormed 𝕜 f i = 0) using 2
  congr 1
  ext i
  simp

end InnerProductSpace
