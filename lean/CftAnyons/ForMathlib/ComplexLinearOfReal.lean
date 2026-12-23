/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Real-linear maps that commute with `i`

A real-linear map between complex spaces is complex linear at every vector where it commutes with
`i`. For a continuous map on a Hilbert space it is enough that this holds on a Hilbert basis.
-/

@[expose] public section

variable {E G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

private theorem complex_smul_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (a : ℂ) (x : M) :
    a • x = a.re • x + a.im • Complex.I • x := by
  conv_lhs => rw [← Complex.re_add_im a, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- A real-linear map that commutes with `i` at `x` commutes with all complex scalars at `x`. -/
theorem LinearMap.map_complex_smul_of_map_I_smul [AddCommGroup E] [Module ℂ E] (R : E →ₗ[ℝ] G)
    {x : E} (hx : R (Complex.I • x) = Complex.I • R x) (a : ℂ) : R (a • x) = a • R x := by
  rw [complex_smul_eq a x, complex_smul_eq a (R x), map_add, map_smul, map_smul, hx]

/-- A continuous real-linear map that commutes with `i` on a Hilbert basis commutes with `i`. -/
theorem HilbertBasis.map_I_smul_of_basis {κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (e : HilbertBasis κ ℂ E) (R : E →L[ℝ] G)
    (hR : ∀ i, R (Complex.I • e i) = Complex.I • R (e i)) (x : E) :
    R (Complex.I • x) = Complex.I • R x := by
  let S : Submodule ℂ E :=
    { carrier := {y | R (Complex.I • y) = Complex.I • R y}
      zero_mem' := by simp
      add_mem' := fun {y z} hy hz ↦ by
        change R _ = _ at hy hz ⊢
        rw [smul_add, map_add, hy, hz, map_add, smul_add]
      smul_mem' := fun a y hy ↦ by
        have h := R.toLinearMap.map_complex_smul_of_map_I_smul hy
        change R _ = _ • R _
        rw [smul_smul]
        exact (h _).trans ((mul_smul _ _ _).trans (congrArg _ (h a).symm)) }
  have hS : IsClosed (S : Set E) :=
    isClosed_eq (R.continuous.comp (continuous_const_smul _)) (R.continuous.const_smul _)
  have hle := Submodule.topologicalClosure_minimal (t := S) _
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)) hS
  rw [e.dense_span] at hle
  exact hle (Submodule.mem_top (x := x))
