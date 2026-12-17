/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Spectral subspaces below a level

For an operator `T` on a complex inner product space and a real level `c`, the spectral subspace
`spectralSubspaceLE T c` is the sum of the eigenspaces of `T` for the real eigenvalues at most `c`.
It is meant for self-adjoint operators on finite-dimensional spaces. The spectral projection is
`(spectralSubspaceLE T c).starProjection`.

## Main definitions

* `CftAnyons.spectralSubspaceLE`: the spectral subspace below a level.

## Main results

* `CftAnyons.mem_spectralSubspaceLE_iff` and `CftAnyons.mem_orthogonal_spectralSubspaceLE_iff`:
  the spectral subspace and its orthogonal complement in the coordinates of an orthonormal basis of
  eigenvectors.
-/

@[expose] public section

open Module
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The spectral subspace of `T` below the level `c`: the sum of the eigenspaces of `T` over the
real numbers `μ ≤ c`. Use it only for a self-adjoint `T` on a finite-dimensional space. In infinite
dimension it misses the continuous spectrum. `db: spectral-subspace-le` -/
def spectralSubspaceLE (T : H →L[ℂ] H) (c : ℝ) : Submodule ℂ H :=
  ⨆ (μ : ℝ) (_ : μ ≤ c), End.eigenspace (T : H →ₗ[ℂ] H) (μ : ℂ)

/-- Eigenvectors with eigenvalue at most `c` lie in the spectral subspace.
`db: spectral-subspace-le` -/
theorem eigenspace_le_spectralSubspaceLE (T : H →L[ℂ] H) {μ c : ℝ} (h : μ ≤ c) :
    End.eigenspace (T : H →ₗ[ℂ] H) (μ : ℂ) ≤ spectralSubspaceLE T c :=
  le_iSup₂_of_le μ h le_rfl

/-- The spectral subspace grows with the level. `db: spectral-subspace-le` -/
theorem spectralSubspaceLE_mono (T : H →L[ℂ] H) : Monotone (spectralSubspaceLE T) :=
  fun _ _ h ↦ iSup₂_le fun _ hμ ↦ eigenspace_le_spectralSubspaceLE T (hμ.trans h)

variable [FiniteDimensional ℂ H] {n : ℕ} {T : H →L[ℂ] H}

/-- A vector lies in the spectral subspace if and only if its coordinates in an orthonormal basis of
eigenvectors vanish for the eigenvalues above the level. `db: spectral-subspace-le` -/
theorem mem_spectralSubspaceLE_iff (hT : (T : H →ₗ[ℂ] H).IsSymmetric) (hn : finrank ℂ H = n)
    {c : ℝ} {x : H} : x ∈ spectralSubspaceLE T c ↔
      ∀ i, c < hT.eigenvalues hn i → (hT.eigenvectorBasis hn).repr x i = 0 := by
  refine ⟨fun hx i hi ↦ ?_, fun hx ↦ ?_⟩
  · have hle : spectralSubspaceLE T c ≤
        (EuclideanSpace.projₗ i ∘ₗ (hT.eigenvectorBasis hn).repr.toLinearMap).ker := by
      refine iSup₂_le fun μ hμ y hy ↦ ?_
      have h := hT.eigenvectorBasis_apply_self_apply hn y i
      rw [End.mem_eigenspace_iff.1 hy, map_smul, PiLp.smul_apply, smul_eq_mul] at h
      simpa [(hμ.trans_lt hi).ne] using h
    simpa using hle hx
  · rw [← (hT.eigenvectorBasis hn).sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases lt_or_ge c (hT.eigenvalues hn i) with hi | hi
    · simp [hx i hi]
    · exact Submodule.smul_mem _ _ <| eigenspace_le_spectralSubspaceLE T hi
        (hT.hasEigenvector_eigenvectorBasis hn i).1

/-- A vector of an orthonormal basis of eigenvectors lies in the spectral subspace if and only if
its eigenvalue is at most the level. `db: spectral-subspace-le` -/
theorem eigenvectorBasis_mem_spectralSubspaceLE_iff (hT : (T : H →ₗ[ℂ] H).IsSymmetric)
    (hn : finrank ℂ H = n) {c : ℝ} {i : Fin n} :
    hT.eigenvectorBasis hn i ∈ spectralSubspaceLE T c ↔ hT.eigenvalues hn i ≤ c := by
  refine ⟨fun h ↦ le_of_not_gt fun hi ↦ ?_, fun h ↦ eigenspace_le_spectralSubspaceLE T h
    (hT.hasEigenvector_eigenvectorBasis hn i).1⟩
  simpa using (mem_spectralSubspaceLE_iff hT hn).1 h i hi

/-- A vector is orthogonal to the spectral subspace if and only if its coordinates in an orthonormal
basis of eigenvectors vanish for the eigenvalues up to the level. `db: spectral-subspace-le` -/
theorem mem_orthogonal_spectralSubspaceLE_iff (hT : (T : H →ₗ[ℂ] H).IsSymmetric)
    (hn : finrank ℂ H = n) {c : ℝ} {x : H} : x ∈ (spectralSubspaceLE T c)ᗮ ↔
      ∀ i, hT.eigenvalues hn i ≤ c → (hT.eigenvectorBasis hn).repr x i = 0 := by
  refine ⟨fun hx i hi ↦ ?_, fun hx y hy ↦ ?_⟩
  · rw [OrthonormalBasis.repr_apply_apply]
    exact hx _ ((eigenvectorBasis_mem_spectralSubspaceLE_iff hT hn).2 hi)
  · rw [← (hT.eigenvectorBasis hn).repr.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases lt_or_ge c (hT.eigenvalues hn i) with hi | hi
    · simp [(mem_spectralSubspaceLE_iff hT hn).1 hy i hi]
    · simp [hx i hi]

end CftAnyons
