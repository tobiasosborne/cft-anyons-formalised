/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Differentiable phases for the implementers of a curve of real-linear isometries

Module `implementer-derivative`. Let `S t` be real-linear isometries of the one-particle space with
unitary implementers `W t` on the Fock space, and let the antilinear parts of the inverses of `S t`
have a derivative at `0` in the Hilbert–Schmidt norm. Then the implementers can be multiplied by
phases such that the image of the vacuum is differentiable at `0`. No determinant and no exponential
of a quadratic operator is needed: the difference quotient is a Cauchy family, because the square of
the norm of a vector orthogonal to the vacuum is at most the sum of `‖a(e i) x‖ ^ 2`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace CftAnyons.IsFockRep

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- **The image of the vacuum is differentiable.** The vectors `q i` are the derivatives of the
defects `(S t)⁻¹ e + i (S t)⁻¹ (i e)` at the vectors `e = e i` of a Hilbert basis, in the sense of
square sums. The derivative `ξ` of the vacuum is the vector orthogonal to the vacuum with
`a(e i) ξ = c (q i) Ω / 2`. `module: implementer-derivative.vacuum` -/
theorem exists_phase_hasDerivAt_vacuum (hc : IsFockRep c Ω) {S : ℝ → h ≃ₗᵢ[ℝ] h}
    {W : ℝ → F ≃ₗᵢ[ℂ] F} (hW : ∀ t f x, W t (c f x) = c (S t f) (W t x)) (h0 : ∀ f, S 0 f = f)
    (hS : ∀ f, ContinuousAt (fun t ↦ S t f) 0) {ι : Type*} (e : HilbertBasis ι ℂ h) {q : ι → h}
    (hq : ∑' i, ‖q i‖ₑ ^ 2 ≠ ∞)
    (hd : Tendsto (fun t : ℝ ↦ ∑' i, ‖t⁻¹ • ((S t).symm (e i) +
      Complex.I • (S t).symm (Complex.I • e i)) - q i‖ₑ ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    ∃ (z : ℝ → ℂ) (ξ : F), (∀ t, ‖z t‖ = 1) ∧ (∀ x, z 0 • W 0 x = x) ∧
      HasDerivAt (fun t ↦ z t • W t Ω) ξ 0 ∧ inner ℂ Ω ξ = 0 ∧
        ∀ i, fieldAnnihilation c (e i) ξ = (2⁻¹ : ℂ) • c (q i) Ω := by
  sorry

/-- A vector orthogonal to the vacuum is determined by its images under the annihilation operators.
`module: implementer-derivative.unique` -/
theorem eq_of_fieldAnnihilation_eq (hc : IsFockRep c Ω) {ι : Type*} (e : HilbertBasis ι ℂ h)
    {x y : F} (h₀ : inner ℂ Ω x = inner ℂ Ω y)
    (h₁ : ∀ i, fieldAnnihilation c (e i) x = fieldAnnihilation c (e i) y) : x = y := by
  sorry

/-- **The product rule.** If `t ↦ z t • W t x` has the derivative `x'` at `0` and `t ↦ S t f` has
the derivative `f'`, then `t ↦ z t • W t (c f x)` has the derivative `c f' x + c f x'`.
`module: implementer-derivative.product` -/
theorem hasDerivAt_smul_field (hc : IsFockRep c Ω) {S : ℝ → h ≃ₗᵢ[ℝ] h} {W : ℝ → F ≃ₗᵢ[ℂ] F}
    (hW : ∀ t f x, W t (c f x) = c (S t f) (W t x)) (h0 : ∀ f, S 0 f = f) {z : ℝ → ℂ}
    (hz : ∀ x, z 0 • W 0 x = x) {f f' : h} {x x' : F} (hf : HasDerivAt (fun t ↦ S t f) f' 0)
    (hx : HasDerivAt (fun t ↦ z t • W t x) x' 0) :
    HasDerivAt (fun t ↦ z t • W t (c f x)) (c f' x + c f x') 0 := by
  sorry

end CftAnyons.IsFockRep
