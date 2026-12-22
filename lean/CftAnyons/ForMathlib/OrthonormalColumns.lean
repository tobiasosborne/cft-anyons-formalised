/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.InnerProductFamily

/-! # Matrices with orthonormal columns

A matrix with orthonormal columns, of any size, is the matrix of an isometry in two Hilbert bases.
For finite products of matrices with finite columns the sums factor. -/

@[expose] public section

open scoped InnerProductSpace

/-- The distributive law for a finite product of sums with finitely many nonzero terms each, over
index sets of any size. -/
theorem hasSum_pi_prod_of_finite_support {κ X R : Type*} [Fintype κ] [CommSemiring R]
    [TopologicalSpace R] [T2Space R] {F : κ → X → R} {s : κ → R} (hF : ∀ i, (F i).support.Finite)
    (h : ∀ i, HasSum (F i) (s i)) : HasSum (fun x : κ → X ↦ ∏ i, F i (x i)) (∏ i, s i) := by
  classical
  have hs (i : κ) : s i = ∑ y ∈ (hF i).toFinset, F i y :=
    (h i).unique (hasSum_sum_of_ne_finset_zero fun y hy ↦ by simpa using hy)
  simp only [hs, Finset.prod_univ_sum]
  refine hasSum_sum_of_ne_finset_zero fun x hx ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, F i (x i) = 0 := by simpa [Fintype.mem_piFinset] using hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- A matrix with orthonormal columns is the matrix of a linear isometry. -/
theorem HilbertBasis.exists_isometry_of_columns {ι κ E F : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (b : HilbertBasis ι ℂ E) (b' : HilbertBasis κ ℂ F) (c : ι → κ → ℂ)
    (h : ∀ i j, HasSum (fun k ↦ starRingEnd ℂ (c i k) * c j k) (if i = j then 1 else 0)) :
    ∃ V : E →ₗᵢ[ℂ] F, ∀ i k, b'.repr (V (b i)) k = c i k := by
  have hc (i : ι) : Memℓp (c i) 2 := by
    refine memℓp_gen ?_
    have := (h i i).summable
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.summable_ofReal] at this
    simpa using this
  obtain ⟨V, hV⟩ := exists_linearIsometry_of_inner_eq (𝕜 := ℂ) b
    (fun i ↦ b'.repr.symm ⟨c i, hc i⟩)
    (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) fun i j ↦ by
      rw [LinearIsometryEquiv.inner_map_map, orthonormal_iff_ite.1 b.orthonormal]
      refine (lp.hasSum_inner _ _).unique ?_
      simpa [mul_comm] using h i j
  exact ⟨V, fun i k ↦ by rw [hV, LinearIsometryEquiv.apply_symm_apply]⟩
