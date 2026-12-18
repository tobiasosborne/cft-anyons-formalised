/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TransitionProfiles
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The Gevrey Fourier bound -/

@[expose] public section

open scoped ContDiff FourierTransform

namespace CftAnyons

/-- The Gevrey Fourier bound with constants `s₀`, `F` and `κ`: `G` is smooth, and
for both signs `σ ∈ {1, -1}` every profile `f` of `transitionProfiles G σ` satisfies
`‖𝓕 f η‖ ≤ F * exp (-κ * |η| ^ (1 / s₀))` for all real `η`, where `𝓕` is Mathlib's
Fourier transform, `𝓕 f w = ∫ v, 𝐞 (-(v * w)) • f v`.

It is used as a hypothesis. Its only example so far is the Gevrey cutoff, output
`gevrey-cutoff.cutoff`, which is not yet proved. Symmetry of `G` is a hypothesis
of the users, not of this definition.
`db: gevrey-fourier-bound` -/
def GevreyFourierBound (G : ℝ → ℝ) (s₀ F κ : ℝ) : Prop :=
  ContDiff ℝ ∞ G ∧
    ∀ σ ∈ ({1, -1} : Set ℝ), ∀ f ∈ transitionProfiles G σ, ∀ η : ℝ,
      ‖𝓕 f η‖ ≤ F * Real.exp (-κ * |η| ^ (1 / s₀))

end CftAnyons
