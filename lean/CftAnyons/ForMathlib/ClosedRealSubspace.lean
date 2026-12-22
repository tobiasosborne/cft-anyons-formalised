/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-!
# Complements of the closed real span of a set

Membership in the real orthogonal and in the symplectic complement of the closed real span of a set
is tested on the set. The complex span of a standard subspace is dense.
-/

public section

open Complex Submodule

namespace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Membership in `i S`. -/
theorem mem_mulI_iff' {S : ClosedSubmodule ℝ H} {x : H} : x ∈ S.mulI ↔ -I • x ∈ S := by
  rw [mem_mapEquiv_iff, scalarSMulCLE_symm_apply]; simp [Units.smul_def]

/-- Membership in the real orthogonal complement by the complex inner product. -/
theorem mem_orthogonal_iff_re {S : ClosedSubmodule ℝ H} {x : H} :
    x ∈ Sᗮ ↔ ∀ y ∈ S, (inner ℂ y x).re = 0 := by
  rw [mem_orthogonal]; rfl

/-- The real orthogonal complement of a closed real span. -/
theorem mem_orthogonal_closure_span_iff {E : Set H} {x : H} :
    x ∈ (span ℝ E).closureᗮ ↔ ∀ y ∈ E, (inner ℂ y x).re = 0 := by
  rw [mem_orthogonal_iff_re]
  refine ⟨fun hx y hy ↦ hx y ((span ℝ E).le_topologicalClosure (subset_span hy)), fun hx ↦ ?_⟩
  let N : ClosedSubmodule ℝ H := ⟨(ℝ ∙ x)ᗮ, isClosed_orthogonal _⟩
  have hN (y : H) : y ∈ N ↔ (inner ℂ y x).re = 0 := mem_orthogonal_singleton_iff_inner_left
  have : (span ℝ E).closure ≤ N := closure_le.mpr (span_le.mpr fun y hy ↦ (hN y).mpr (hx y hy))
  exact fun y hy ↦ (hN y).mp (this hy)

/-- The symplectic complement of a closed real span. -/
theorem mem_symplComp_closure_span_iff {E : Set H} {x : H} :
    x ∈ (span ℝ E).closure.symplComp ↔ ∀ y ∈ E, (inner ℂ y x).im = 0 := by
  rw [← mulI_orthogonal_eq_symplComp, mem_mulI_iff', mem_orthogonal_closure_span_iff]
  simp

end ClosedSubmodule

namespace StandardSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open ClosedSubmodule

/-- The complex span of a standard subspace is dense. -/
theorem dense_span (K : StandardSubspace H) :
    Dense (span ℂ (K.toClosedSubmodule : Set H) : Set H) := by
  let W : ClosedSubmodule ℝ H :=
    ⟨(span ℂ (K.toClosedSubmodule : Set H)).topologicalClosure.restrictScalars ℝ, isClosed_closure⟩
  have hK : K.toClosedSubmodule ≤ W := fun x hx ↦ subset_closure (subset_span hx)
  have hI : K.toClosedSubmodule.mulI ≤ W := fun x hx ↦ by
    have h : I • -I • x ∈ (span ℂ (K.toClosedSubmodule : Set H)).topologicalClosure :=
      Submodule.smul_mem _ I (hK (mem_mulI_iff'.mp hx))
    rwa [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul] at h
  exact fun x ↦ sup_le hK hI (K.IsCyclic ▸ ClosedSubmodule.mem_top : x ∈ _)

end StandardSubspace
