/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.ThermalDefect
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Thermal continuity of probe families on a heat limit -/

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

/-- A family of probes `B` on a heat limit `P` is thermally continuous if, for every
`ε > 0`, the thermal defects of `B i` and of its adjoint at every sufficiently small time
scale `δ` are eventually at most `ε` in sum along `l`. Boundedness of `B` is not assumed
here; theorems using this predicate state it separately.
`db: thermal-continuity` -/
def HeatLimit.ThermallyContinuous (P : HeatLimit l K G 𝓗) (B : ∀ i, K i →L[ℂ] K i) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, ∀ᶠ i in l,
    thermalDefect (P.heat i) δ (B i) +
      thermalDefect (P.heat i) δ (ContinuousLinearMap.adjoint (B i)) ≤ ε

end CftAnyons
