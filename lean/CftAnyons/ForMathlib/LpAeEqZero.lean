/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Elements of `Lp` that vanish on a set

The elements of `Lp` that vanish almost everywhere on a set form a closed subset. The set need not
be measurable.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.Lp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- The elements of `Lp` that vanish almost everywhere on a set, measurable or not, form a closed
subset. -/
theorem isClosed_setOf_ae_mem_imp_eq_zero (s : Set α) :
    IsClosed {f : Lp E p μ | ∀ᵐ x ∂μ, x ∈ s → f x = 0} := by
  refine IsSeqClosed.isClosed fun f g hf hg ↦ ?_
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  filter_upwards [hk, ae_all_iff.mpr hf] with x hx h₀ hs
  exact tendsto_nhds_unique hx (by simp [h₀ _ hs])

end MeasureTheory.Lp
