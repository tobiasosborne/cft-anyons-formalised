/-
Copyright (c) 2026 Tobias J. Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias J. Osborne
-/
module

public import CftAnyons.ForMathlib.FinrankSpan
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # Dimension of a partial span in Gram–Schmidt -/

@[expose] public section

open Submodule Module

namespace InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Finitely many outputs of `gramSchmidtNormed` span a space whose dimension is the number of
nonzero ones. Auxiliary to `module: anchored-completion.ordered`. -/
theorem finrank_span_gramSchmidtNormed_image (f : ι → E) (s : Finset ι)
    [DecidablePred fun i => gramSchmidtNormed 𝕜 f i ≠ 0] :
    finrank 𝕜 (span 𝕜 (gramSchmidtNormed 𝕜 f '' s)) =
      (s.filter fun i => gramSchmidtNormed 𝕜 f i ≠ 0).card := by
  have hli : LinearIndepOn 𝕜 (gramSchmidtNormed 𝕜 f)
      (s.filter fun i => gramSchmidtNormed 𝕜 f i ≠ 0 : Finset ι) :=
    LinearIndepOn.mono (s := {i | gramSchmidtNormed 𝕜 f i ≠ 0})
      (gramSchmidtNormed_orthonormal' f).linearIndependent
      fun i hi => (Finset.mem_filter.mp hi).2
  rw [← hli.finrank_span_image]
  refine congrArg (fun p : Submodule 𝕜 E => finrank 𝕜 p) (le_antisymm (span_le.mpr ?_)
    (span_mono (Set.image_mono fun i hi => (Finset.mem_filter.mp hi).1)))
  rintro _ ⟨i, hi, rfl⟩
  by_cases hz : gramSchmidtNormed 𝕜 f i = 0
  · rw [hz]
    exact zero_mem _
  · exact subset_span ⟨i, Finset.mem_filter.mpr ⟨hi, hz⟩, rfl⟩

end InnerProductSpace
