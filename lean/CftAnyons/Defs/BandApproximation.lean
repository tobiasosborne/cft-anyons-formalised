/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Approximation of an energy by a low band

A large Hamiltonian has a small one as its low band if some isometry onto a reducing subspace is
close to a given comparison map, carries the large Hamiltonian to the small one up to an error, and
all energies off the subspace are large.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The operator `h` has the energy `K` as a band with the comparison map `J`: some isometry `B` has
an invariant range, differs from `J` by at most `p` in norm, compresses `h` to `K` up to `q` in
norm, and the form of `h` is at least `g` on the orthogonal complement of its range.
`db: band-approximation` -/
def IsBandApproximation (h : E →L[ℂ] E) (K : X →L[ℂ] X) (J : X →L[ℂ] E) (p q g : ℝ) : Prop :=
  ∃ B : X →ₗᵢ[ℂ] E, (∀ x, h (B x) ∈ LinearMap.range B.toLinearMap) ∧
    ‖B.toContinuousLinearMap - J‖ ≤ p ∧
    ‖adjoint B.toContinuousLinearMap ∘L h ∘L B.toContinuousLinearMap - K‖ ≤ q ∧
    ∀ y ∈ (LinearMap.range B.toLinearMap)ᗮ, g * ‖y‖ ^ 2 ≤ (⟪y, h y⟫_ℂ).re

/-- A band approximation with worse constants. -/
theorem IsBandApproximation.mono {h : E →L[ℂ] E} {K : X →L[ℂ] X} {J : X →L[ℂ] E}
    {p q g p' q' g' : ℝ} (hB : IsBandApproximation h K J p q g) (hp : p ≤ p') (hq : q ≤ q')
    (hg : g' ≤ g) : IsBandApproximation h K J p' q' g' := by
  obtain ⟨B, h1, h2, h3, h4⟩ := hB
  exact ⟨B, h1, h2.trans hp, h3.trans hq, fun y hy ↦ le_trans (by gcongr) (h4 y hy)⟩

end CftAnyons
