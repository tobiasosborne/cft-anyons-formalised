/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EnergyBand
public import CftAnyons.Defs.HeatLimit
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # No escape to high energy for probe families on a heat limit -/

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

/-- A family of probes `B` on a heat limit `P` does not escape to high energy if, for every
threshold `r ∈ (0, 1]` and `ε > 0`, there is a threshold `q₀ ∈ (0, 1]` such that at every
`q ∈ (0, q₀]`, the parts of `B i` and of its adjoint mapping the energy band above `r` to
the complement of the band above `q` eventually have norm at most `ε` along `l`.
Boundedness of `B` is not assumed here; theorems using this predicate state it separately.
`db: no-energy-escape` -/
def HeatLimit.NoEscape (P : HeatLimit l K G 𝓗) (B : ∀ i, K i →L[ℂ] K i) : Prop :=
  ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ q₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ q ∈ Set.Ioc 0 q₀,
    ∀ᶠ i in l,
      ‖(1 - energyBand (P.heat i) q) ∘L B i ∘L energyBand (P.heat i) r‖ ≤ ε ∧
      ‖(1 - energyBand (P.heat i) q) ∘L ContinuousLinearMap.adjoint (B i) ∘L
        energyBand (P.heat i) r‖ ≤ ε

end CftAnyons
