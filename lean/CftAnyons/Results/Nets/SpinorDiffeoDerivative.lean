/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
public import CftAnyons.Defs.MajoranaSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The derivative of the diffeomorphisms on the one-particle space of the real fermion

SKELETON FILE. The last conjunct below is to become a new last clause of
`CftAnyons.exists_spinor_circleDiffeo` (module `spinor-diffeos`) and, for the basis vectors
`PiLp.single 2 i (lp.single 2 n 1)`, of `CftAnyons.exists_multiplet_symmetries` (module
`multiplet-diffeos`). The isometries `R g` of these theorems are not determined by the other
clauses, so the derivative cannot be a separate theorem on them.
-/

public section

open Filter Topology
open scoped ContDiff ENNReal

namespace CftAnyons

/-- **The derivative along a smooth curve of diffeomorphisms through the identity.** Let `f` be the
velocity in turns and `f̂(n) = ∫₀¹ f(x) exp (-2 π i n x) dx`. For suitable signs the isometries of
the curve have at the basis vector `e n` and at `i e n` the derivatives `X n + Y n` and `i X n - i Y n`,
with the coefficients `π i (n + k + 1) f̂(n - k)` of `X n` and `π i (k - n) f̂(-(n + k + 1))` of
`Y n` at `e k`. The antilinear parts of the inverse isometries have the derivative `-Y` in the
Hilbert–Schmidt norm. -/
theorem exists_spinor_circleDiffeo_hasDerivAt :
    ∃ R : circleDiffeoGroup → (lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ (g : circleDiffeoGroup) (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        R g x ∈ majoranaSpace (g.val '' S) ↔ x ∈ majoranaSpace S) ∧
      ∀ (d : ℝ → circleDiffeoGroup) (F : ℝ → ℝ → ℝ),
        ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) →
        (∀ t x, (d t).val (circleTurnPoint x) = circleTurnPoint (F t x)) → (∀ x, F 0 x = x) →
        ∃ (σ : ℝ → ℤˣ) (X Y : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
          (∀ x, σ 0 • R (d 0) x = x) ∧
          (∀ n k : ℕ, X n k = Real.pi * Complex.I * (n + k + 1) *
            ∫ x in (0 : ℝ)..1, (deriv (fun t ↦ F t x) 0 : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * (n - k : ℤ) * x))) ∧
          (∀ n k : ℕ, Y n k = Real.pi * Complex.I * (k - n) *
            ∫ x in (0 : ℝ)..1, (deriv (fun t ↦ F t x) 0 : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * (-(n + k + 1) : ℤ) * x))) ∧
          (∀ n, HasDerivAt (fun t ↦ σ t • R (d t) (lp.single 2 n 1)) (X n + Y n) 0) ∧
          (∀ n, HasDerivAt (fun t ↦ σ t • R (d t) (Complex.I • lp.single 2 n 1))
            (Complex.I • X n - Complex.I • Y n) 0) ∧
          Tendsto (fun t : ℝ ↦ ∑' n : ℕ, ‖t⁻¹ • σ t • ((R (d t)).symm (lp.single 2 n 1) +
            Complex.I • (R (d t)).symm (Complex.I • lp.single 2 n 1)) + (2 : ℂ) • Y n‖ₑ ^ 2)
              (𝓝[≠] 0) (𝓝 0) := by
  sorry

end CftAnyons
