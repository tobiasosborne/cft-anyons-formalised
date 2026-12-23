/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HasWeakLimit
public import CftAnyons.Defs.SmearedProbe

/-! # Representatives in a collar -/

@[expose] public section

open Filter
open scoped Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- Let contractions `B i` have the weak limit `b`, and let their averages over the times `[-s, s]`
be approximated in norm by contractions from given closed sets `S i`, for every small width `s`.
Then `b` is the full output limit of contractions from the sets `S i`. At every stage the proof
takes a best contraction in `S i`; closedness is needed if a stage lies in every set of the filter.
`module: collar-representatives.representatives` -/
theorem HeatLimit.exists_fullOutput_of_average (P : HeatLimit l K G 𝓗)
    (S : ∀ i, Set (K i →L[ℂ] K i)) (hS : ∀ i, IsClosed (S i))
    (B : ∀ i, K i →L[ℂ] K i) (hB : ∀ i, ‖B i‖ ≤ 1)
    (b : 𝓗 →L[ℂ] 𝓗) (hw : P.HasWeakLimit B b) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (h : ∀ s : ℝ, 0 < s → s < s₀ → ∃ C : ∀ i, K i →L[ℂ] K i, (∀ i, C i ∈ S i ∧ ‖C i‖ ≤ 1) ∧
      Tendsto (fun i ↦ ‖smearedProbe (P.heat i) (B i)
        ((Set.Icc (-s) s).indicator fun _ ↦ ((2 * s)⁻¹ : ℂ)) - C i‖) l (𝓝 0)) :
    ∃ C : ∀ i, K i →L[ℂ] K i, (∀ i, C i ∈ S i ∧ ‖C i‖ ≤ 1) ∧
      P.FullOutput (fun _ : Unit ↦ C) (fun _ ↦ b) := by
  sorry

end CftAnyons
