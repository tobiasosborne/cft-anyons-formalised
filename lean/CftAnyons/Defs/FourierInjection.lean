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

/-- The Fourier map that retains the source labels in `(-N/2, N/2]`.
It expands the source in its Fourier basis and replaces each wave by the target wave
with the same label. The empty expansion gives the zero map at `N = 0`.
`db: fourier-injection` -/
noncomputable def fourierInjection (α : ℝ) (N M : ℕ) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) :=
  let j₀ := -α - (⌊(N : ℝ) / 2 - α⌋ : ℤ)
  ∑ i : Fin N, (innerₛₗ ℂ (planeWaveVec N (j₀ + (i : ℕ)))).smulRight
    (planeWaveVec M (j₀ + (i : ℕ)))

end CftAnyons
