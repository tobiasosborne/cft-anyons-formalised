/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex

/-! # The intertwiners of a canonical endomorphism form a finite-dimensional space -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `m` be a one-element basis for an expectation `E` of `M` onto `N` with the Pimsner-Popa
inequality, and let only scalars of `M` commute with `N`. Then every linear space of elements `t` of
`M` with `n * t = t * E (star m * n * m)` for all `n` in `N` is finite-dimensional.
`module: intertwiner-space-finite.main` -/
theorem IsExpectationBasis.finiteDimensional_of_intertwine {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) {m : H →L[ℂ] H} (hm : IsExpectationBasis M E m)
    (hN : ∀ z ∈ M, z ∈ N.commutant → ∃ a : ℂ, z = a • 1) (T : Submodule ℂ (H →L[ℂ] H))
    (hT : ∀ t ∈ T, t ∈ M ∧ ∀ n ∈ N, n * t = t * E (star m * n * m)) :
    FiniteDimensional ℂ T := by
  sorry

end CftAnyons
