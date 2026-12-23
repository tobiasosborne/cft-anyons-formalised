/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LimitNet
public import Mathlib.Topology.Instances.Real.Lemmas
import CftAnyons.Results.Limits.LatticeLimitNet
import CftAnyons.Results.Limits.RecoverableCommutant

/-! # Duality of the limit net at almost every level -/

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

/-- Let a heat limit capture the weak limits and let `h` be a continuous function on a compact space.
If for a dense set of levels `s` the stage algebra of `{h > s}` is the commutant of that of
`{h < s}`, eventually along the filter, then at every level `t` the commutant of the limit algebra
of `{h > t}` lies between the limit algebras of `{h < t}` and of `{h < u}`, for every `u > t`.
`module: lattice-limit-duality.inclusions` -/
theorem HeatLimit.limitNet_le_commutant_and_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [l.NeBot] (P : HeatLimit l K G 𝓗)
    (𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i)) (hmono : ∀ i, Monotone (𝓐 i))
    (hcomm : ∀ i, ∀ S S' : Set X, Disjoint S S' → ∀ a ∈ 𝓐 i S, ∀ b ∈ 𝓐 i S', Commute a b)
    (hP : P.CapturesWeakLimits 𝓐) {h : X → ℝ} (hh : Continuous h) {D : Set ℝ} (hD : Dense D)
    (hdual : ∀ s ∈ D, ∀ᶠ i in l, Set.centralizer (𝓐 i {x | h x < s} : Set (K i →L[ℂ] K i)) =
      𝓐 i {x | s < h x}) (t : ℝ) :
    P.limitNet 𝓐 {x | h x < t} ≤ (P.limitNet 𝓐 {x | t < h x}).commutant ∧
      ∀ u : ℝ, t < u → (P.limitNet 𝓐 {x | t < h x}).commutant ≤ P.limitNet 𝓐 {x | h x < u} := by
  sorry

/-- Let a heat limit capture the weak limits and let `h` be a continuous function on a compact
space. If for a dense set of levels `s` the stage algebra of `{h > s}` is the commutant of that of
`{h < s}`, eventually along the filter, then the limit algebras of `{h < t}` and `{h > t}` are
commutants of each other for all but countably many `t`. `module: lattice-limit-duality.levels` -/
theorem HeatLimit.countable_setOf_limitNet_ne_commutant {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [l.NeBot] (P : HeatLimit l K G 𝓗)
    (𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i)) (hmono : ∀ i, Monotone (𝓐 i))
    (hcomm : ∀ i, ∀ S S' : Set X, Disjoint S S' → ∀ a ∈ 𝓐 i S, ∀ b ∈ 𝓐 i S', Commute a b)
    (hP : P.CapturesWeakLimits 𝓐) {h : X → ℝ} (hh : Continuous h) {D : Set ℝ} (hD : Dense D)
    (hdual : ∀ s ∈ D, ∀ᶠ i in l, Set.centralizer (𝓐 i {x | h x < s} : Set (K i →L[ℂ] K i)) =
      𝓐 i {x | s < h x}) :
    {t : ℝ | P.limitNet 𝓐 {x | h x < t} ≠ (P.limitNet 𝓐 {x | t < h x}).commutant}.Countable := by
  sorry

end CftAnyons
