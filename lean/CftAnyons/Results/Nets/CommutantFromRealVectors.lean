/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # A von Neumann subalgebra with the same real vectors is the whole algebra -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `N ≤ M` and let `Ω` be cyclic for the commutant of `M`. If every vector `x Ω` with `x`
self-adjoint in `M` is a limit of vectors `y Ω` with `y` self-adjoint in `N`, then `N = M`.
`module: commutant-from-real-vectors.main` -/
theorem VonNeumannAlgebra.eq_of_forall_apply_mem_closure {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    {Ω : H} (hΩ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M.commutant : Set (H →L[ℂ] H))))
    (h : ∀ x ∈ M, IsSelfAdjoint x →
      x Ω ∈ closure ((fun T : H →L[ℂ] H ↦ T Ω) '' {y | y ∈ N ∧ IsSelfAdjoint y})) : N = M := by
  sorry

end CftAnyons
