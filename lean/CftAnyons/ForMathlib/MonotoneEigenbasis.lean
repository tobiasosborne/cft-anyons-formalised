/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # An orthonormal eigenbasis with the eigenvalues in increasing order -/

@[expose] public section

open Module

namespace ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- A nonnegative operator on a finite-dimensional space has an orthonormal eigenbasis whose
eigenvalues are nonnegative and increase. -/
theorem exists_monotone_eigenbasis (T : K →L[ℂ] K) (hT : 0 ≤ T) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ K)) ℂ K) (e : Fin (finrank ℂ K) → ℝ),
      Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ i, T (b i) = (e i : ℂ) • b i := by
  have hp : T.toLinearMap.IsPositive :=
    (isPositive_toLinearMap_iff T).2 (nonneg_iff_isPositive.1 hT)
  have hS := hp.isSymmetric
  refine ⟨(hS.eigenvectorBasis rfl).reindex Fin.revPerm, hS.eigenvalues rfl ∘ Fin.rev,
    (hS.eigenvalues_antitone rfl).comp Fin.rev_anti, fun i ↦ hp.nonneg_eigenvalues rfl _,
    fun i ↦ ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  exact hS.apply_eigenvectorBasis rfl _

end ContinuousLinearMap
