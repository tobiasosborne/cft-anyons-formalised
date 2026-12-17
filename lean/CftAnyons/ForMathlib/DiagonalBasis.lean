/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # Coordinates and bounds for maps diagonal in a basis -/

@[expose] public section

open scoped InnerProductSpace

namespace Module.Basis

/-- A diagonal map multiplies each basis coordinate by the corresponding diagonal entry. -/
theorem coord_apply_diagonal {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
    (b : Basis I K E) (A : Module.End K E) (d : I → K) (h : ∀ i, A (b i) = d i • b i)
    (x : E) (i : I) : b.coord i (A x) = d i * b.coord i x := by
  classical
  have he : b.coord i ∘ₗ A = d i • b.coord i := by
    refine b.ext fun j ↦ ?_
    simp only [LinearMap.comp_apply, h, map_smul, smul_eq_mul, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, LinearMap.smul_apply]
    split_ifs with hji
    · simp [hji]
    · simp
  exact LinearMap.congr_fun he x

/-- The eigenvalues of a diagonal map are the diagonal entries. -/
theorem hasEigenvalue_iff_of_diagonal {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Finite I] (b : Basis I K E) (A : Module.End K E) (d : I → K)
    (h : ∀ i, A (b i) = d i • b i) (z : K) :
    A.HasEigenvalue z ↔ z ∈ Set.range d := by
  classical
  let := Fintype.ofFinite I
  have he : (Matrix.diagonal d).toLin b b = A := by
    apply b.ext
    intro i
    rw [h]
    exact Module.End.mem_eigenspace_iff.mp
      (hasEigenvector_toLin_diagonal d i b).1
  rw [← he, hasEigenvalue_toLin_diagonal_iff]
  rfl

/-- The eigenspace of a diagonal map is the span of the basis vectors with that diagonal entry. -/
theorem eigenspace_eq_span_of_diagonal {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Finite I] (b : Basis I K E) (A : Module.End K E) (d : I → K)
    (h : ∀ i, A (b i) = d i • b i) (z : K) :
    A.eigenspace z = Submodule.span K (b '' {i | d i = z}) := by
  classical
  let := Fintype.ofFinite I
  apply le_antisymm
  · intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : d i = z
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hcoord := b.coord_apply_diagonal A d h x i
      rw [hx, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at hcoord
      have hz := (mul_eq_zero.mp hcoord).resolve_left (sub_ne_zero.mpr (Ne.symm hi))
      rw [← b.coord_apply, hz, zero_smul]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (hi ▸ h i)

end Module.Basis

namespace OrthonormalBasis

/-- A diagonal map is bounded by `C` on the span of its eigenvectors with eigenvalue of norm
at most `C`. -/
theorem norm_apply_le_of_mem_span_eigenvectors {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype I]
    (b : OrthonormalBasis I ℂ E) (A : E →ₗ[ℂ] E) (d : I → ℂ)
    (h : ∀ i, A (b i) = d i • b i) {C : ℝ} (hC : 0 ≤ C) {x : E}
    (hx : x ∈ Submodule.span ℂ {y | ∃ z : ℂ, ‖z‖ ≤ C ∧ A y = z • y}) :
    ‖A x‖ ≤ C * ‖x‖ := by
  classical
  have hz (i : I) (hi : C < ‖d i‖) : b.toBasis.coord i x = 0 := by
    have hh : Submodule.span ℂ {y | ∃ z : ℂ, ‖z‖ ≤ C ∧ A y = z • y} ≤
        (b.toBasis.coord i).ker := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨z, hbound, heq⟩
      have hc := b.toBasis.coord_apply_diagonal A d h y i
      rw [heq, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at hc
      refine (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr ?_)
      exact fun he ↦ hi.not_ge (he ▸ hbound)
    exact hh hx
  have hnorm (y : E) : ‖y‖ ^ 2 = ∑ i, ‖b.toBasis.coord i y‖ ^ 2 := by
    simpa only [Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply] using (b.sum_sq_norm_inner_right y).symm
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  rw [hnorm (A x), mul_pow, hnorm x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [b.toBasis.coord_apply_diagonal A d h, norm_mul, mul_pow]
  by_cases hi : ‖d i‖ ≤ C
  · gcongr
  · simp [hz i (lt_of_not_ge hi)]

end OrthonormalBasis
