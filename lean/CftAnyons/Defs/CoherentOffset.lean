/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PrincipalRoot
public import Mathlib.Analysis.Real.Sqrt

/-!
# The coherent offset embedding

## Main definitions

* `CftAnyons.coherentOffset`: the embedding `R^{-1/2} ∑ s, E s ∘ (Z†) ^ s` with `Z` the principal
  `R`-th root of `S`.
-/

@[expose] public section

namespace CftAnyons

/-- The coherent offset embedding `R^{-1/2} ∑_{s < R} E s ∘ (Z†) ^ s` of maps `E s : H → D`,
with `Z` the principal `R`-th root of `S`. It has the intended meaning for isometries `E s` with
orthogonal ranges and a unitary `S` on a finite-dimensional space. `db: coherent-offset` -/
noncomputable def coherentOffset {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup D] [InnerProductSpace ℂ D] {R : ℕ}
    (E : Fin R → H →ₗᵢ[ℂ] D) (S : H →L[ℂ] H) : H →L[ℂ] D :=
  ((√(R : ℝ))⁻¹ : ℝ) • ∑ s, (E s).toContinuousLinearMap ∘L star (principalRoot R S) ^ (s : ℕ)

end CftAnyons
