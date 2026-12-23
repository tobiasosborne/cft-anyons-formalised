/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HeatLimit
public import CftAnyons.ForMathlib.Ell2Basis
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # One bounded heat trace gives a convergent subsequence of heats -/

@[expose] public section

open Filter
open scoped Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- Finite-dimensional Hamiltonians with lowest energy zero and bounded heat traces at one inverse
temperature `β` have a subsequence whose heats converge in trace norm at every `t > β`, in one
comparison of the spaces. The limit Hamiltonian is diagonal with energies `E k ≥ 0` on the
square-summable functions on a set `S` of indices, one of them zero. The limit space may be
one-dimensional. `module: heat-selection.subsequence` -/
theorem exists_subseq_heatLimit {K : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    (H : ∀ n, K n →L[ℂ] K n) (hH : ∀ n, 0 ≤ H n) (hground : ∀ n, ∃ ξ, ξ ≠ 0 ∧ H n ξ = 0)
    {β Z : ℝ} (hβ : 0 < β)
    (hZ : ∀ n, (LinearMap.trace ℂ (K n) (NormedSpace.exp (-β • H n) : K n →L[ℂ] K n)).re ≤ Z) :
    ∃ (φ : ℕ → ℕ) (S : Set ℕ) (E : S → ℝ)
      (j : ∀ n, K (φ n) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (J : lp (fun _ : S ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      StrictMono φ ∧ (∀ k, 0 ≤ E k) ∧ (∃ k, E k = 0) ∧
      (∀ k, J (ell2Basis S k) = ell2Basis ℕ k) ∧
      ∀ t : ℝ, β < t → ∃ P : HeatLimit atTop (fun n ↦ K (φ n)) (lp (fun _ : ℕ ↦ ℂ) 2)
          (lp (fun _ : S ↦ ℂ) 2),
        (∀ n, P.heat n = NormedSpace.exp (-t • H (φ n))) ∧
        (∀ k, P.limitHeat (ell2Basis S k) = (Real.exp (-t * E k) : ℂ) • ell2Basis S k) ∧
        P.emb = j ∧ P.limitEmb = J := by
  sorry

end CftAnyons
