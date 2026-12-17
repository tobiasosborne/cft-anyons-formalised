/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PlaneWave

/-! # Nested Fourier injections -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

/-- The Fourier map that sends `planeWaveVec N (-q)` to `planeWaveVec M (-q)` for every
`q ∈ α + ℤ` in `(-N/2, N/2]`. So the retained labels `-q` of the plane waves lie in `[-N/2, N/2)`.
At the tie, the source waves of labels `N/2` and `-N/2` are equal, and their image is the target
wave of label `-N/2`. The empty expansion gives the zero map at `N = 0`.
`db: fourier-injection` -/
noncomputable def fourierInjection (α : ℝ) (N M : ℕ) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) :=
  let j₀ := -α - (⌊(N : ℝ) / 2 - α⌋ : ℤ)
  ∑ i : Fin N, (innerₛₗ ℂ (planeWaveVec N (j₀ + (i : ℕ)))).smulRight
    (planeWaveVec M (j₀ + (i : ℕ)))

end CftAnyons
