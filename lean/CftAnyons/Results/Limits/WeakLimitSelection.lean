/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LimitNet

/-! # A subsequence along which every weak limit point is a limit -/

@[expose] public section

open Filter
open scoped Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- For countably many families of nonempty sets of contractions at the stages of a heat limit there
is one subsequence along which every weak limit point of every family is the weak limit of the whole
subsequence. `module: weak-limit-selection.subsequence` -/
theorem HeatLimit.exists_subseq_hasWeakLimit {K : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (P : HeatLimit atTop K G 𝓗) {κ : Type*} [Countable κ]
    (S : κ → ∀ n, Set (K n →L[ℂ] K n)) (hS : ∀ k n, (S k n).Nonempty)
    (hS1 : ∀ k n, ∀ A ∈ S k n, ‖A‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), ∀ (k : κ) (l' : Filter ℕ) [l'.NeBot] (hl' : l' ≤ atTop)
      (B : ∀ n, K (φ n) →L[ℂ] K (φ n)) (b : 𝓗 →L[ℂ] 𝓗), (∀ n, B n ∈ S k (φ n)) →
      (P.comap φ (hφ.tendsto_atTop.mono_left hl')).HasWeakLimit B b →
      ∃ C : ∀ n, K (φ n) →L[ℂ] K (φ n), (∀ n, C n ∈ S k (φ n)) ∧
        (P.comap φ hφ.tendsto_atTop).HasWeakLimit C b := by
  sorry

end CftAnyons
