/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex

/-! # The relative commutant of an inclusion of finite index is finite-dimensional -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If a normal conditional expectation of `M` onto a factor `N` satisfies the Pimsner-Popa
inequality, then every linear space of elements of `M` that commute with `N` is finite-dimensional.
`module: finite-index-relative-commutant.main` -/
theorem IsNormalExpectation.finiteDimensional_of_commute {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) (hN : ∀ z ∈ N, z ∈ N.commutant → ∃ a : ℂ, z = a • 1)
    (T : Submodule ℂ (H →L[ℂ] H)) (hT : ∀ x ∈ T, x ∈ M ∧ x ∈ N.commutant) :
    FiniteDimensional ℂ T := by
  sorry

end CftAnyons
