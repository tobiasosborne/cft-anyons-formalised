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
import CftAnyons.Results.Fermion.FermionVirasoro
import CftAnyons.Results.Fermion.FockModes

/-!
# The generators of second quantised one-particle operators

If a family of one-particle operators has at the vectors of a Hilbert basis the derivative of the
operators `L 0`, `L 1`, `L (-1)`, then its second quantisation has the derivative of these operators
at every vector of finite energy.
-/

@[expose] public section

namespace CftAnyons.IsFockRep

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- Let `e` be a Hilbert basis of the one-particle space, `R t` operators on this space with
`R 0 = 1`, and `W t` operators on the Fock space that fix the vacuum and intertwine the field with
`R t`. If the derivative of `t ↦ R t eₙ` at `0` is
`i (x (n + 1 / 2) eₙ + y n eₙ₋₁ + z (n + 1) eₙ₊₁)` for every `n`, then the derivative of `t ↦ W t v`
at `0` is `i (x L 0 + y L 1 + z L (-1)) v` for every `v` of finite energy. That such `W t` exist
forces `R t` to be isometric, so `x` is real and `z` is the conjugate of `y`.
`module: fock-generators.main` -/
theorem hasDerivAt_of_intertwine (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h)
    {ψ : ℤ → Module.End ℂ (finiteModeSpace (fieldMode c e))}
    (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v)
    {R : ℝ → h →L[ℂ] h} {W : ℝ → F →L[ℂ] F}
    (hR : R 0 = 1) (hWΩ : ∀ t, W t Ω = Ω) (hW : ∀ t f, W t * c f = c (R t f) * W t) {x y z : ℂ}
    (hd : ∀ n : ℕ, HasDerivAt (fun t ↦ R t (e n))
      (Complex.I • ((x * (n + 1 / 2)) • e n + (y * n) • e (n - 1) +
        (z * (n + 1)) • e (n + 1))) 0)
    (v : finiteModeSpace (fieldMode c e)) :
    HasDerivAt (fun t ↦ W t v) (Complex.I • ((x • hψ.virasoro 0 v + y • hψ.virasoro 1 v +
      z • hψ.virasoro (-1) v : finiteModeSpace (fieldMode c e)) : F)) 0 := by
  sorry

end CftAnyons.IsFockRep
