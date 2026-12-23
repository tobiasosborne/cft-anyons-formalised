/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermionModes
public import CftAnyons.Defs.FockModes
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Infinite combinations of the Virasoro operators on the Fock space

Module `fock-stress-energy`. The one-particle space has a Hilbert basis `e (n, i)` with finitely
many `i`, and `L n` are the Virasoro operators of the fermions summed over `i`. Let the isometries
`S t` have at `0` the derivative that belongs to the rapidly decreasing coefficients `a n` with
`a (-n) = conj (a n)`. Then their implementers have, after multiplication by phases, the derivative
`i ∑ₙ a n • L n` on the vectors of finite energy.
-/

public section

open Filter Topology
open scoped ENNReal ComplexConjugate

namespace CftAnyons.IsFockRep

variable {ι h F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- **The implementers have the derivative `i ∑ₙ a n • L n`.** The vectors `X p` and `Y p` are the
complex linear and the antilinear part of the derivative of `S t` at the basis vector `e p`. The
coefficients of `X (n, i)` and `Y (n, i)` at `e (k, i)` are `(i / 2) (n + k + 1) a (n - k)` and
`(i / 2) (k - n) a (-(n + k + 1))`. `module: fock-stress-energy.main` -/
theorem exists_phase_hasDerivAt_virasoro (hc : IsFockRep c Ω) {e : HilbertBasis (ℕ × ι) ℂ h}
    {ψ : ι → ℤ → Module.End ℂ (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) :
      Submodule ℂ F)}
    (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v)
    {a : ℤ → ℂ} (ha : ∀ n, a (-n) = conj (a n))
    (ha' : ∀ k : ℕ, ∃ C : ℝ, ∀ n : ℤ, |(n : ℝ)| ^ k * ‖a n‖ ≤ C)
    {S : ℝ → h ≃ₗᵢ[ℝ] h} {W : ℝ → F ≃ₗᵢ[ℂ] F} (hW : ∀ t f x, W t (c f x) = c (S t f) (W t x))
    (h0 : ∀ f, S 0 f = f) {X Y : ℕ × ι → h}
    (hX : ∀ p q : ℕ × ι, inner ℂ (e q) (X p) =
      if p.2 = q.2 then Complex.I / 2 * (p.1 + q.1 + 1) * a (p.1 - q.1) else 0)
    (hY : ∀ p q : ℕ × ι, inner ℂ (e q) (Y p) =
      if p.2 = q.2 then Complex.I / 2 * (q.1 - p.1) * a (-(p.1 + q.1 + 1)) else 0)
    (hd : ∀ p, HasDerivAt (fun t ↦ S t (e p)) (X p + Y p) 0)
    (hdI : ∀ p, HasDerivAt (fun t ↦ S t (Complex.I • e p)) (Complex.I • X p - Complex.I • Y p) 0)
    (hHS : Tendsto (fun t : ℝ ↦ ∑' p, ‖t⁻¹ • ((S t).symm (e p) +
      Complex.I • (S t).symm (Complex.I • e p)) + (2 : ℂ) • Y p‖ₑ ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    ∃ z : ℝ → ℂ, (∀ t, ‖z t‖ = 1) ∧ (∀ x, z 0 • W 0 x = x) ∧
      ∀ v : (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F), ∃ ξ : F,
        HasSum (fun n : ℤ ↦ a n • ((∑ i, (hψ i).virasoro n) v : F)) ξ ∧
          HasDerivAt (fun t ↦ z t • W t v) (Complex.I • ξ) 0 := by
  sorry

end CftAnyons.IsFockRep
