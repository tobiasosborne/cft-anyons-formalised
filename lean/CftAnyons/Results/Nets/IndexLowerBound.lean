/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex

/-! # Orthogonal unitaries bound the constant of an expectation -/

@[expose] public section

namespace CftAnyons

/-- Let `E` be a normal conditional expectation of `M` onto `N` with `c x ≤ E x` for `x ≥ 0`. If `M`
contains `n` unitaries `u i` with `E (u i* u j) = 0` for `i ≠ j`, and `N` contains `n` isometries
with orthogonal ranges, then `n c ≤ 1`. `module: index-lower-bound.main` -/
theorem IsNormalExpectation.card_mul_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {c : ℝ}
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) {ι : Type*} [Fintype ι] {u s : ι → H →L[ℂ] H}
    (hu : ∀ i, u i ∈ M) (huu : ∀ i, u i ∈ unitary (H →L[ℂ] H))
    (hE₀ : ∀ i j, i ≠ j → E (star (u i) * u j) = 0) (hs : ∀ i, s i ∈ N)
    (hss : ∀ i, star (s i) * s i = 1) (hss' : ∀ i j, i ≠ j → star (s i) * s j = 0) :
    Fintype.card ι * c ≤ 1 := by
  sorry

end CftAnyons
