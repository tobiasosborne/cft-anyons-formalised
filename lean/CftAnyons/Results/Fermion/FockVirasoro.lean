/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermionModes
public import CftAnyons.Defs.FockModes
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.Virasoro
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import CftAnyons.Results.Fermion.FermionVirasoro
import CftAnyons.Results.Fermion.FockModes

/-!
# The Virasoro algebra on the Fock space of the real free fermion

On the vectors of finite energy in the Fock space the quadratic operators of the half-integer modes
satisfy the Virasoro relations with the central term `1 / 2`. The operator `L 0`
is the generator of the second quantised rotations, for which the vector `e n` of the Hilbert basis
has the energy `n + 1 / 2`. Its lowest eigenvalue is `0` on the even part,
with the vacuum as the only eigenvector up to a factor, and `1 / 2` on the odd part.

This is a representation of the Virasoro algebra on the Fock space. It is not a statement on the
central charge of the net of the even part.
-/

@[expose] public section

namespace CftAnyons.IsFockRep

attribute [local instance] LieRing.ofAssociativeRing

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- **The Virasoro algebra on the Fock space of the real free fermion.** The modes `ψ k` of a Fock
representation along a Hilbert basis `e` of the one-particle space act on the dense subspace of the
vectors of finite energy, and their operators `L n` satisfy the Virasoro relations with the central
term `1 / 2`.
`L n` is adjoint to `L (-n)`, and `L n` maps the vacuum to zero for `n ≥ -1`. On an eigenvector of
`L 0` with the eigenvalue `E` the second quantised rotation through `θ` acts by `exp (i θ E)`, and
the space is spanned by such eigenvectors with `E` a multiple of `1 / 2`.
`module: fock-virasoro.main` -/
theorem exists_virasoro (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) :
    let D := finiteModeSpace (fieldMode c e)
    ∃ (ψ : ℤ → Module.End ℂ D) (hψ : IsFermionModes 1 ψ),
      (∀ k v, (ψ k v : F) = fieldMode c e k v) ∧
      Dense (D : Set F) ∧
      IsVirasoro ℂ hψ.virasoro ((2 : ℂ)⁻¹ • (1 : Module.End ℂ D)) ∧
      (∀ n v w, inner ℂ (hψ.virasoro n v) w = inner ℂ v (hψ.virasoro (-n) w)) ∧
      (∀ v : D, (v : F) = Ω → ∀ n : ℤ, -1 ≤ n → hψ.virasoro n v = 0) ∧
      (∀ (θ : ℝ) (r : h →L[ℂ] h) (W : F →L[ℂ] F),
        (∀ n : ℕ, r (e n) = Complex.exp ((n + 1 / 2) * θ * Complex.I) • e n) →
        W Ω = Ω → (∀ f, W * c f = c (r f) * W) →
        ∀ (E : ℂ) (v : D), hψ.virasoro 0 v = E • v →
          W v = Complex.exp (E * θ * Complex.I) • (v : F)) ∧
      ⨆ n : ℕ, Module.End.eigenspace (hψ.virasoro 0) ((n : ℂ) / 2) = ⊤ := by
  sorry

/-- **The lowest energies.** On the even part the eigenvalues of `L 0` are natural numbers, and the
eigenvectors for `0` are the multiples of the vacuum. On the orthogonal complement of the even part
the eigenvalues are `n + 1 / 2` with a natural number `n`, and the eigenvectors for `1 / 2` are the
multiples of `c (e 0) Ω`. `module: fock-virasoro.energies` -/
theorem virasoro_zero_eigenvalues (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {ψ : ℤ → Module.End ℂ (finiteModeSpace (fieldMode c e))}
    (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) {E : ℂ}
    {v : finiteModeSpace (fieldMode c e)} (hv : v ≠ 0)
    (hE : hψ.virasoro 0 v = E • v) :
    ((v : F) ∈ Set.range j → (∃ n : ℕ, E = n) ∧ (E = 0 → ∃ z : ℂ, (v : F) = z • Ω)) ∧
      ((v : F) ∈ (LinearMap.range j.toLinearMap)ᗮ → (∃ n : ℕ, E = n + 1 / 2) ∧
        (E = 1 / 2 → ∃ z : ℂ, (v : F) = z • c (e 0) Ω)) := by
  sorry

end CftAnyons.IsFockRep
