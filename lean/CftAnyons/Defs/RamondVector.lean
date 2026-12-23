/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace

/-!
# One-particle vectors of real periodic functions

The one-particle vectors of the real fermion belong to real functions on the line that change their
sign after a full turn. Here the same is done for real functions of period one. Their coefficients
at the natural numbers, with a factor, form a vector of `ℓ²(ℕ)` whose coordinate at zero is real.

Cutting an antiperiodic function at a turn `a` and continuing it from `(a, a + 1)` with period one
relates the two kinds of functions. The two functions agree on every arc that does not contain the
point of `a`, up to a sign that depends on the lift of the arc.
-/

@[expose] public section

open MeasureTheory

namespace CftAnyons

/-- `y` is the one-particle vector of the function `k` of the turn: `k` is real, `y 0` is its mean
value, and `y n` is `√2` times the conjugate of its Fourier coefficient at `n` for `n ≥ 1`.
`db: ramond-vector` -/
def IsRamondVector (k : TurnL2) (y : lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  (∀ᵐ t, starRingEnd ℂ (k t) = k t) ∧ y 0 = fourierCoeff k 0 ∧
    ∀ n : ℕ, 1 ≤ n → y n = Real.sqrt 2 * starRingEnd ℂ (fourierCoeff k (n : ℤ))

/-- `y` is the vector of the periodic function that agrees on `(a, a + 1)` with the antiperiodic
function `exp (π i t) * f t` of the vector `x`. `db: ramond-cut` -/
def IsRamondCut (a : ℝ) (x y : lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  ∃ f k : TurnL2, IsMajoranaVector f x ∧ IsRamondVector k y ∧
    ∀ᵐ t : ℝ, t ∈ Set.Ioo a (a + 1) → k t = Complex.exp (Real.pi * t * Complex.I) * f t

end CftAnyons
