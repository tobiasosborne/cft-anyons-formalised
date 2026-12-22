/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import CftAnyons.ForMathlib.StrongConvergenceSpan
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Sequences

/-! # Strong separability of bounded sets of operators -/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology

/-- A nonempty norm-bounded set of operators from a separable space to a separable space contains a
sequence such that every element of the set is the pointwise limit of a sequence of its terms. -/
theorem ContinuousLinearMap.exists_seq_forall_tendsto_apply {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [SeparableSpace F] {S : Set (E →L[𝕜] F)}
    (hS : S.Nonempty) {r : ℝ} (hr : ∀ x ∈ S, ‖x‖ ≤ r) :
    ∃ u : ℕ → E →L[𝕜] F, (∀ n, u n ∈ S) ∧
      ∀ x ∈ S, ∃ φ : ℕ → ℕ, ∀ ξ, Tendsto (fun j ↦ u (φ j) ξ) atTop (𝓝 (x ξ)) := by
  have := UniformSpace.secondCountable_of_separable F
  -- evaluation on a dense sequence of vectors
  let ev (x : E →L[𝕜] F) (i : ℕ) : F := x (denseSeq E i)
  have : Nonempty (ev '' S) := (hS.image ev).to_subtype
  choose u hu hue using fun n ↦ (denseSeq (ev '' S) n).2
  refine ⟨u, hu, fun x hx ↦ ?_⟩
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1
    (denseRange_denseSeq (ev '' S) ⟨ev x, mem_image_of_mem ev hx⟩)
  choose φ hφ using hv
  refine ⟨φ, tendsto_apply_of_bounded_of_dense_span (s := range (denseSeq E)) (C := r + r)
    ((denseRange_denseSeq E).mono Submodule.subset_span) ?_ (.of_forall fun j ↦ ?_) ?_⟩
  · linarith [norm_nonneg x, hr x hx]
  · exact (norm_sub_le _ _).trans (add_le_add (hr _ (hu _)) (hr x hx))
  · rintro _ ⟨i, rfl⟩
    have h := (tendsto_pi_nhds.1 ((continuous_subtype_val.tendsto _).comp hlim)) i
    refine h.congr fun j ↦ ?_
    rw [Function.comp_apply, ← hφ j, ← hue (φ j)]
