/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorSpins

/-! # Heat of the spins of a sector

PLACEHOLDER: only statements of `sector-spin-heat`, copied from its interface. -/

@[expose] public section

noncomputable section

open CftAnyons ContinuousLinearMap Filter Topology
open NormedSpace (exp)

/-- Placeholder. `module: sector-spin-heat.contraction` -/
theorem CftAnyons.SectorSpins.heat_facts {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)} {X : K →L[ℂ] K} {spin : ℝ}
    (T : SectorSpins F π U X spin) :
    0 ≤ X ∧ X ≤ 1 ∧ Function.Injective X := by
  sorry
