/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Real orthonormal families in a real subspace with a dense complex span -/

@[expose] public section

open Submodule
open scoped ClosedSubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- In a complex inner product space of infinite dimension, a real subspace with a dense complex
span contains families of every finite length that are orthonormal for the real part of the inner
product. -/
theorem Submodule.exists_re_inner_eq_ite (hE : ¬ FiniteDimensional ℂ E) {V : Submodule ℝ E}
    (hV : Dense (span ℂ (V : Set E) : Set E)) (n : ℕ) :
    ∃ f : Fin n → E, (∀ i, f i ∈ V) ∧
      ∀ i k, (inner ℂ (f i) (f k)).re = if i = k then 1 else 0 := by
  have hV' : ¬ FiniteDimensional ℝ V := fun h ↦ by
    obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional V).mpr h
    have : FiniteDimensional ℂ (span ℂ (V : Set E)) := by
      rw [← hs, span_span_of_tower]
      exact .span_finset ℂ s
    have htop : span ℂ (V : Set E) = ⊤ :=
      SetLike.coe_injective <|
        (span ℂ (V : Set E)).isClosed_of_finiteDimensional.closure_eq.symm.trans hV.closure_eq
    exact hE (Module.finite_def.mpr (htop ▸ (Submodule.fg_iff_finiteDimensional _).mpr this))
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank (R := ℝ) (M := V) (n := n)
    ((Cardinal.natCast_lt_aleph0).le.trans (not_lt.mp fun h ↦ hV' (Module.rank_lt_aleph0_iff.mp h)))
  have hf' : LinearIndependent ℝ fun i ↦ (f i : E) := hf.map' V.subtype V.ker_subtype
  have h := InnerProductSpace.gramSchmidtNormed_orthonormal hf'
  refine ⟨InnerProductSpace.gramSchmidtNormed ℝ fun i ↦ (f i : E), fun i ↦ ?_,
    fun i k ↦ orthonormal_iff_ite.mp h i k⟩
  have h₁ : span ℝ (Set.range fun i ↦ (f i : E)) ≤ V :=
    span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (f i).2)
  rw [← InnerProductSpace.span_gramSchmidt, ← InnerProductSpace.span_gramSchmidtNormed_range] at h₁
  exact h₁ (subset_span ⟨i, rfl⟩)
