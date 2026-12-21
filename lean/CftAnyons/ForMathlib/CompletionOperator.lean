/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# Bounded operators and isometries on completions

Extending a bounded operator does not increase its norm, and extending a dense isometry to a
complete codomain gives an isometric equivalence.
-/

@[expose] public section

noncomputable section

open UniformSpace

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Passing to completions does not increase the operator norm. -/
theorem ContinuousLinearMap.norm_completion_le (f : E →L[𝕜] F) :
    ‖f.completion‖ ≤ ‖f‖ := by
  apply f.completion.opNorm_le_bound (norm_nonneg _)
  apply isClosed_property Completion.denseRange_coe
    (isClosed_le f.completion.continuous.norm (continuous_const.mul continuous_norm))
  intro x
  change ‖f.completion (x : Completion E)‖ ≤ ‖f‖ * ‖(x : Completion E)‖
  rw [f.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
  exact f.le_opNorm x

/-- The canonical linear isometry into the completion has dense range. -/
theorem UniformSpace.Completion.denseRange_toComplₗᵢ :
    DenseRange (toComplₗᵢ : E →ₗᵢ[𝕜] Completion E) :=
  denseRange_coe

/-- The identity linear isometry has dense range. -/
theorem LinearIsometry.denseRange_id : DenseRange (LinearIsometry.id : E →ₗᵢ[𝕜] E) :=
  Function.surjective_id.denseRange

/-- A dense linear isometry into a complete space extends to an isometric equivalence. -/
def LinearIsometry.fromCompletionEquiv [CompleteSpace F] (f : E →ₗᵢ[𝕜] F) (hf : DenseRange f) :
    Completion E ≃ₗᵢ[𝕜] F :=
  LinearIsometryEquiv.ofSurjective f.fromCompletion (by
    have hsubset : Set.range f ⊆ Set.range f.fromCompletion := fun _ ⟨x, hx⟩ ↦
      ⟨(x : Completion E), (f.fromCompletion_apply_coe x).trans hx⟩
    have hd : DenseRange f.fromCompletion := hf.mono hsubset
    exact Set.range_eq_univ.mp
      (f.fromCompletion.isometry.isClosedEmbedding.isClosed_range.closure_eq.symm.trans
        hd.closure_range))

/-- The extension of a dense linear isometry agrees with it on the original space. -/
@[simp] theorem LinearIsometry.fromCompletionEquiv_apply_coe [CompleteSpace F]
    (f : E →ₗᵢ[𝕜] F) (hf : DenseRange f) (x : E) :
    f.fromCompletionEquiv hf (x : Completion E) = f x :=
  f.fromCompletion_apply_coe x

/-- A linear isometric equivalence extends to a linear isometric equivalence between completions. -/
def LinearIsometryEquiv.completion (e : E ≃ₗᵢ[𝕜] F) : Completion E ≃ₗᵢ[𝕜] Completion F :=
  ((Completion.toComplₗᵢ : F →ₗᵢ[𝕜] Completion F).comp e.toLinearIsometry).fromCompletionEquiv
    (Completion.denseRange_coe.comp e.surjective.denseRange (Completion.continuous_coe F))

/-- The completed equivalence agrees with the original on the embedded space. -/
@[simp] theorem LinearIsometryEquiv.completion_apply_coe (e : E ≃ₗᵢ[𝕜] F) (x : E) :
    e.completion (x : Completion E) = (e x : Completion F) :=
  LinearIsometry.fromCompletionEquiv_apply_coe ..
