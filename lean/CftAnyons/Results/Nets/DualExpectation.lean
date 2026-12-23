/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex

/-!
# Finite index of the commutants

Skeleton: statements only.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- Open. `module: dual-expectation.main` -/
theorem hasFiniteIndex_commutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} (h : N ≤ M) {m : H →L[ℂ] H}
    (hm : m ∈ M) {r : ℝ} (hr : 0 < r) (hmm : m * star m = r • (1 : H →L[ℂ] H))
    (hb : ∀ x ∈ M, ∃ y ∈ N, x * m = m * y ∧ star x * m = m * star y)
    (h1 : ∃ b ∈ N, m * b = 1) :
    HasFiniteIndex M.commutant N.commutant := by
  sorry

/-- Open. `module: dual-expectation.trans` -/
theorem HasFiniteIndex.trans {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N P M : VonNeumannAlgebra H} (h₁ : HasFiniteIndex N P)
    (h₂ : HasFiniteIndex P M) : HasFiniteIndex N M := by
  sorry

end CftAnyons
