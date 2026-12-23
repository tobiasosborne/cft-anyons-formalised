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
satisfy the Virasoro relations with the central element `1 / 2`. The operator `L 0` is the generator
of the second quantised rotations, for which the vector `e n` of the Hilbert basis has the energy
`n + 1 / 2`. Its lowest eigenvalue is `0` on the even part, with the vacuum as the only eigenvector
up to a factor, and `1 / 2` on the orthogonal complement of the even part.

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
element `1 / 2`. `L n` is adjoint to `L (-n)`. The vacuum lies in the subspace, and `L n` maps it to
zero for `n ≥ -1`. The subspace is spanned by eigenvectors of `L 0` with eigenvalues in
`0, 1 / 2, 1, …`.
`module: fock-virasoro.main` -/
theorem exists_virasoro (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) :
    let D := finiteModeSpace (fieldMode c e)
    ∃ (ψ : ℤ → Module.End ℂ D) (hψ : IsFermionModes 1 ψ),
      (∀ k v, (ψ k v : F) = fieldMode c e k v) ∧
      Dense (D : Set F) ∧
      IsVirasoro ℂ hψ.virasoro ((2 : ℂ)⁻¹ • (1 : Module.End ℂ D)) ∧
      (∀ n v w, inner ℂ (hψ.virasoro n v) w = inner ℂ v (hψ.virasoro (-n) w)) ∧
      (∃ hΩ : Ω ∈ D, ∀ n : ℤ, -1 ≤ n → hψ.virasoro n ⟨Ω, hΩ⟩ = 0) ∧
      ⨆ n : ℕ, Module.End.eigenspace (hψ.virasoro 0) ((n : ℂ) / 2) = ⊤ := by
  sorry

variable {e : HilbertBasis ℕ ℂ h} {ψ : ℤ → Module.End ℂ (finiteModeSpace (fieldMode c e))}

/-- **`L 0` is the generator of the rotations.** Let `W θ` be the second quantised rotations, for
which the vector `e n` of the Hilbert basis has the energy `n + 1 / 2`. Every `W θ` multiplies a
vector of the Fock space by `exp (i E θ)` if and only if the vector has finite energy and is an
eigenvector of `L 0` with the eigenvalue `E`. `module: fock-virasoro.rotation` -/
theorem virasoro_zero_eq_smul_iff (hc : IsFockRep c Ω) (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) {r : ℝ → h →L[ℂ] h} {W : ℝ → F →L[ℂ] F}
    (hr : ∀ (θ : ℝ) (n : ℕ), r θ (e n) = Complex.exp ((n + 1 / 2) * θ * Complex.I) • e n)
    (hWΩ : ∀ θ, W θ Ω = Ω) (hW : ∀ θ f, W θ * c f = c (r θ f) * W θ) (E : ℂ) (v : F) :
    (∃ w : finiteModeSpace (fieldMode c e), (w : F) = v ∧ hψ.virasoro 0 w = E • w) ↔
      ∀ θ : ℝ, W θ v = Complex.exp (E * θ * Complex.I) • v := by
  sorry

/-- **The lowest energies.** The eigenvectors of `L 0` for the eigenvalue `0` are the multiples of
the vacuum, and those for `1 / 2` are the multiples of `c (e 0) Ω`. An eigenvector lies in the even
part if and only if its eigenvalue is a natural number `n`, and it is orthogonal to the even part if
and only if its eigenvalue is `n + 1 / 2`. So the lowest energy is `0` on the even part and `1 / 2`
on its orthogonal complement. `module: fock-virasoro.energies` -/
theorem virasoro_zero_eigenvectors (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    (hψ : IsFermionModes 1 ψ) (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v)
    (v : finiteModeSpace (fieldMode c e)) :
    (hψ.virasoro 0 v = 0 ↔ ∃ z : ℂ, (v : F) = z • Ω) ∧
      (hψ.virasoro 0 v = (1 / 2 : ℂ) • v ↔ ∃ z : ℂ, (v : F) = z • c (e 0) Ω) ∧
      ∀ E : ℂ, v ≠ 0 → hψ.virasoro 0 v = E • v →
        ((v : F) ∈ Set.range j ↔ ∃ n : ℕ, E = n) ∧
        ((v : F) ∈ (LinearMap.range j.toLinearMap)ᗮ ↔ ∃ n : ℕ, E = n + 1 / 2) := by
  sorry

end CftAnyons.IsFockRep
