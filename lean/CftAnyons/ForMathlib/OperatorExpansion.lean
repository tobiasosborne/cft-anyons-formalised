/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Intertwining relations from expansions with common coefficients -/

@[expose] public section

/-- An intertwining relation on one vector: `V` expands all vectors with the same coefficients `χ`,
and `P` acts on every term by the coefficients `c`. -/
theorem ContinuousLinearMap.apply_eq_of_expansions {H K κ L : Type*} [Fintype κ] [Fintype L]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    (P : K →L[ℂ] K) (V : H →L[ℂ] K) {x : H} {z : κ → H} {c : κ → ℂ} {χ : L → ℂ} {p : L → K}
    {q : κ → L → K} (hx : V x = ∑ l, χ l • p l) (hz : ∀ k, V (z k) = ∑ l, χ l • q k l)
    (hP : ∀ l, P (p l) = ∑ k, c k • q k l) : P (V x) = V (∑ k, c k • z k) := by
  simp only [hx, map_sum, map_smul, hP, hz, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _
