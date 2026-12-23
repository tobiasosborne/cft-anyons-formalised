/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.MobiusAction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The generators of the one-particle representation of the real fermion

The representation of `SL(2, ℝ)` on the one-particle space `ℓ²(ℕ)` that moves the localised
subspaces is differentiable at the unit vectors. The derivatives are those of the operators
`L 0`, `L 1`, `L (-1)` on the one-particle vectors.
-/

@[expose] public section

namespace CftAnyons

/-- There is a strongly continuous homomorphism `u` of `SL(2, ℝ)` into the unitary group of `ℓ²(ℕ)`
that maps `-1` to `-1` and moves the localised one-particle subspaces as the Möbius group moves the
points of the circle, with the following derivatives. If a curve `g` in `SL(2, ℝ)` with `g 0 = 1`
has the derivative with the rows `(p, q)` and `(r, -p)` at `0`, then the derivative of
`t ↦ u (g t) δₙ` at `0` is
`i ((q - r) (n + 1 / 2) δₙ + ((q + r) / 2 - i p) n δₙ₋₁ + ((q + r) / 2 + i p) (n + 1) δₙ₊₁)`.
`module: spinor-generators.main` -/
theorem exists_spinor_mobius_hasDerivAt : ∃ u : Matrix.SpecialLinearGroup (Fin 2) ℝ →*
      unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
    (u (-1) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = -1 ∧
    (∀ x, Continuous fun g ↦ (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
      (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x ∈
        majoranaSpace ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) ↔
          x ∈ majoranaSpace S) ∧
    ∀ (g : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ) (p q r : ℝ), g 0 = 1 →
      HasDerivAt (fun t ↦ g t 0 0) p 0 → HasDerivAt (fun t ↦ g t 0 1) q 0 →
      HasDerivAt (fun t ↦ g t 1 0) r 0 → HasDerivAt (fun t ↦ g t 1 1) (-p) 0 → ∀ n : ℕ,
      HasDerivAt (fun t ↦ (u (g t) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
          (lp.single 2 n 1))
        (Complex.I • ((((q - r : ℝ) : ℂ) * (n + 1 / 2)) • lp.single 2 n 1 +
          ((((q + r) / 2 : ℝ) - p * Complex.I) * n) • lp.single 2 (n - 1) 1 +
          ((((q + r) / 2 : ℝ) + p * Complex.I) * (n + 1)) • lp.single 2 (n + 1) 1)) 0 := by
  sorry

end CftAnyons
