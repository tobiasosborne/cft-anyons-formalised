/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LimitNet
public import Mathlib.Order.Filter.CountablyGenerated

/-! # The recoverable operators are the commutant of the weak limit points of the commutant -/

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

/-- An operator on the limit space is a full output limit of operators from the stage algebras `M i`
if and only if it commutes with every weak limit point of contractions from their commutants.
`module: recoverable-commutant.main` -/
theorem HeatLimit.exists_fullOutput_iff_forall_commute [l.IsCountablyGenerated]
    (P : HeatLimit l K G 𝓗) (M : ∀ i, StarSubalgebra ℂ (K i →L[ℂ] K i)) (b : 𝓗 →L[ℂ] 𝓗) :
    (∃ B : ∀ i, K i →L[ℂ] K i, (∀ i, B i ∈ M i) ∧ P.FullOutput (fun _ : Unit ↦ B) (fun _ ↦ b)) ↔
      ∀ (l' : Filter ι) [l'.NeBot] (hl' : l' ≤ l) (C : ∀ i, K i →L[ℂ] K i) (c : 𝓗 →L[ℂ] 𝓗),
        (∀ i, C i ∈ Set.centralizer (M i : Set (K i →L[ℂ] K i)) ∧ ‖C i‖ ≤ 1) →
        (P.comap id hl').HasWeakLimit C c → Commute c b := by
  sorry

end CftAnyons
