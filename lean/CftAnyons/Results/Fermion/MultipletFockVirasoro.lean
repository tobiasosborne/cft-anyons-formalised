/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FermionModes
public import CftAnyons.Defs.FockModes
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.Virasoro
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import CftAnyons.Results.Fermion.FermionVirasoro
import CftAnyons.Results.Fermion.FockModes
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# The Virasoro algebra on the Fock space of finitely many real free fermions

Let the Hilbert basis `e (n, i)` of the one-particle space be indexed by the modes `n` of finitely
many real fermions `i : ι`. On the vectors that the modes of high energy of every fermion map to
zero, the sums over the fermions of their quadratic operators satisfy the Virasoro relations with
the central element `N / 2`, where `N` is the number of the fermions. The sum of the operators `L 0`
is the generator of the second quantised rotations, for which `e (n, i)` has the energy `n + 1 / 2`.

This is a representation of the Virasoro algebra on the Fock space. It is not a statement on the
central charge of a net.
-/

@[expose] public section

namespace CftAnyons.IsFockRep

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- **The Virasoro algebra on the Fock space of finitely many real free fermions.** The modes
`ψ i k` of the fermions `i : ι` along a Hilbert basis `e (n, i)` of the one-particle space act on
the dense subspace of the vectors of finite energy. The sums `∑ i, L n` of their operators satisfy
the Virasoro relations with the central element `N / 2`, where `N` is the number of the fermions.
The operator with the index `n` is adjoint to that with the index `-n`. The vacuum lies in the
subspace and is mapped to zero for `n ≥ -1`. The subspace is spanned by eigenvectors of the operator
with the index `0` with eigenvalues in `0, 1 / 2, 1, …`.
`module: multiplet-fock-virasoro.main` -/
theorem exists_virasoro_sum (hc : IsFockRep c Ω) (e : HilbertBasis (ℕ × ι) ℂ h) :
    let D := ⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i))
    ∃ (ψ : ι → ℤ → Module.End ℂ D) (hψ : ∀ i, IsFermionModes 1 (ψ i)),
      (∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v) ∧
      Dense (D : Set F) ∧
      IsVirasoro ℂ (fun n ↦ ∑ i, (hψ i).virasoro n)
        (((Fintype.card ι : ℂ) / 2) • (1 : Module.End ℂ D)) ∧
      (∀ n v w, inner ℂ ((∑ i, (hψ i).virasoro n) v) w =
        inner ℂ v ((∑ i, (hψ i).virasoro (-n)) w)) ∧
      (∃ hΩ : Ω ∈ D, ∀ n : ℤ, -1 ≤ n → (∑ i, (hψ i).virasoro n) ⟨Ω, hΩ⟩ = 0) ∧
      ⨆ n : ℕ, Module.End.eigenspace (∑ i, (hψ i).virasoro 0) ((n : ℂ) / 2) = ⊤ := by
  sorry

variable {e : HilbertBasis (ℕ × ι) ℂ h}
  {ψ : ι → ℤ → Module.End ℂ (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)}

/-- **The sum of the operators `L 0` is the generator of the rotations.** Let `W θ` be the second
quantised rotations, for which the vector `e (n, i)` of the Hilbert basis has the energy
`n + 1 / 2`. Every `W θ` multiplies a vector of the Fock space by `exp (i E θ)` if and only if the
vector has finite energy and is an eigenvector of `∑ i, L 0` with the eigenvalue `E`.
`module: multiplet-fock-virasoro.rotation` -/
theorem virasoro_sum_zero_eq_smul_iff (hc : IsFockRep c Ω) (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v)
    {r : ℝ → h →L[ℂ] h} {W : ℝ → F →L[ℂ] F}
    (hr : ∀ (θ : ℝ) (n : ℕ) (i : ι),
      r θ (e (n, i)) = Complex.exp ((n + 1 / 2) * θ * Complex.I) • e (n, i))
    (hWΩ : ∀ θ, W θ Ω = Ω) (hW : ∀ θ f, W θ * c f = c (r θ f) * W θ) (E : ℂ) (v : F) :
    (∃ w : (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F),
      (w : F) = v ∧ (∑ i, (hψ i).virasoro 0) w = E • w) ↔
      ∀ θ : ℝ, W θ v = Complex.exp (E * θ * Complex.I) • v := by
  sorry

/-- **The lowest energies.** The eigenvectors of `∑ i, L 0` for the eigenvalue `0` are the multiples
of the vacuum, and those for `1 / 2` are the linear combinations of the vectors `c (e (0, i)) Ω`. An
eigenvector lies in the even part if and only if its eigenvalue is a natural number `n`, and it is
orthogonal to the even part if and only if its eigenvalue is `n + 1 / 2`.
`module: multiplet-fock-virasoro.energies` -/
theorem virasoro_sum_zero_eigenvectors (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F}
    (hj : IsEvenPart c Ω j) (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v)
    (v : (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)) :
    ((∑ i, (hψ i).virasoro 0) v = 0 ↔ ∃ z : ℂ, (v : F) = z • Ω) ∧
      ((∑ i, (hψ i).virasoro 0) v = (1 / 2 : ℂ) • v ↔
        ∃ z : ι → ℂ, (v : F) = ∑ i, z i • c (e (0, i)) Ω) ∧
      ∀ E : ℂ, v ≠ 0 → (∑ i, (hψ i).virasoro 0) v = E • v →
        ((v : F) ∈ Set.range j ↔ ∃ n : ℕ, E = n) ∧
        ((v : F) ∈ (LinearMap.range j.toLinearMap)ᗮ ↔ ∃ n : ℕ, E = n + 1 / 2) := by
  sorry

/-- Let `R t` be operators on the one-particle space with `R 0 = 1`, and `W t` operators on the Fock
space that fix the vacuum and intertwine the field with `R t`. If the derivative of
`t ↦ R t (e (n, i))` at `0` is
`i (x (n + 1 / 2) e (n, i) + y n e (n - 1, i) + z (n + 1) e (n + 1, i))` for every `n` and `i`, then
the derivative of `t ↦ W t v` at `0` is `i ∑ i, (x L 0 + y L 1 + z L (-1)) v` for every `v` of finite
energy. `module: multiplet-fock-virasoro.derivative` -/
theorem hasDerivAt_sum_of_intertwine (hc : IsFockRep c Ω) (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v)
    {R : ℝ → h →L[ℂ] h} {W : ℝ → F →L[ℂ] F}
    (hR : R 0 = 1) (hWΩ : ∀ t, W t Ω = Ω) (hW : ∀ t f, W t * c f = c (R t f) * W t) {x y z : ℂ}
    (hd : ∀ (n : ℕ) (i : ι), HasDerivAt (fun t ↦ R t (e (n, i)))
      (Complex.I • ((x * (n + 1 / 2)) • e (n, i) + (y * n) • e (n - 1, i) +
        (z * (n + 1)) • e (n + 1, i))) 0)
    (v : (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)) :
    HasDerivAt (fun t ↦ W t v) (Complex.I • ((x • (∑ i, (hψ i).virasoro 0) v +
      y • (∑ i, (hψ i).virasoro 1) v + z • (∑ i, (hψ i).virasoro (-1)) v :
        (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)) : F)) 0 := by
  sorry

end CftAnyons.IsFockRep
