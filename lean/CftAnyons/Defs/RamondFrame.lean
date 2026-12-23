/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaMultipletSpace

/-!
# Complex one-particle spaces for several real periodic fermions

The real periodic functions of one fermion have the vectors `y` of `ℓ²(ℕ)` with real `y 0`, the mean
value. This is a real Hilbert space. For several fermions the mean values can be paired to complex
numbers. A frame is a map into a complex Hilbert space that does this, for any choice of the pairs. If
the number of the fermions is odd, one mean value has no partner, and one real direction of the complex
space is not reached.
-/

@[expose] public section

namespace CftAnyons

/-- `B` puts the vectors of the real periodic functions of the fermions indexed by `ι` into a complex
Hilbert space. It is isometric on the vectors with real mean values, complex linear on the vectors with
mean values zero, and leaves out at most one real direction. Only the restriction of `B` to the vectors
with real mean values has a meaning: nothing is said about its values on the imaginary parts of the mean
values. `db: ramond-frame` -/
structure IsRamondFrame {ι : Type*} [Fintype ι] {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] (B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h) : Prop where
  /-- `B` is isometric on the vectors with real mean values. -/
  norm_map : ∀ y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, (y i 0).im = 0) → ‖B y‖ = ‖y‖
  /-- `B` is complex linear on the vectors with mean values zero. -/
  map_I_smul : ∀ y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, y i 0 = 0) →
    B (Complex.I • y) = Complex.I • B y
  /-- Two vectors that are orthogonal to the image for the real inner product are dependent over `ℝ`. -/
  defect : ∀ u v : h, (∀ y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, (y i 0).im = 0) →
    (inner ℂ (B y) u).re = 0 ∧ (inner ℂ (B y) v).re = 0) →
      ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s • u + t • v = 0

end CftAnyons
