/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # A uniform norm bound for the images of an element of a finite-dimensional algebra -/

@[expose] public section

universe u

/-- The selfadjoint images of an element of a finite-dimensional algebra are uniformly bounded: the
spectrum of each of them consists of roots of one polynomial. -/
theorem AlgHom.exists_norm_map_le {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (x : A) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (B : Type u) [CStarAlgebra B] (φ : A →ₐ[ℂ] B),
      IsSelfAdjoint (φ x) → ‖φ x‖ ≤ c := by
  have hx : minpoly ℂ x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  obtain ⟨c, hc⟩ := ((minpoly ℂ x).rootSet_finite ℂ).isBounded.exists_norm_le
  refine ⟨max c 0, le_max_right _ _, fun B _ φ hφ ↦ ?_⟩
  obtain _ | _ := subsingleton_or_nontrivial B
  · rw [Subsingleton.elim (φ x) 0, norm_zero]
    exact le_max_right _ _
  rw [← hφ.toReal_spectralRadius_complex_eq_norm]
  refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) (iSup₂_le fun l hl ↦ ?_)
  rw [quasispectrum_eq_spectrum_union_zero] at hl
  obtain hl | rfl := hl
  swap
  · simp
  have h0 : Polynomial.eval l (minpoly ℂ x) ∈ spectrum ℂ (Polynomial.aeval (φ x) (minpoly ℂ x)) :=
    spectrum.subset_polynomial_aeval (φ x) (minpoly ℂ x) ⟨l, hl, rfl⟩
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero, spectrum.zero_eq] at h0
  have hr : l ∈ (minpoly ℂ x).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨hx, by simpa using h0⟩
  exact ENNReal.coe_le_coe.2 (NNReal.le_toNNReal_of_coe_le ((hc l hr).trans (le_max_left _ _)))
