/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PlaneWave

/-! # The rescaled twisted lattice Laplacian -/

@[expose] public section

open scoped Matrix

namespace CftAnyons

/-- The operator `n²(2 - s - s†)` on a ring with seam factor `γ`.
`db: lattice-laplacian` -/
noncomputable def latticeLaplacian (n : ℕ) [NeZero n] (γ : ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanLin ((n : ℂ) ^ 2 •
    (2 • (1 : Matrix (Fin n) (Fin n) ℂ) - twistedShift n γ - (twistedShift n γ)ᴴ))

end CftAnyons
