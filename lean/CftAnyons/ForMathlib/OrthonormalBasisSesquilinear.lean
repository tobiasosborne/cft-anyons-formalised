/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The trace of a sesquilinear map over an orthonormal basis

The sum of the diagonal values of a sesquilinear map over an orthonormal basis does not depend on
the basis.
-/

public section

variable {ι κ E W : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [AddCommGroup W] [Module ℂ W]

/-- The sum of `Φ (b i) (b i)` over an orthonormal basis `b` is the same for all bases, if `Φ` is
conjugate linear in the first and linear in the second argument. -/
theorem OrthonormalBasis.sum_sesquilinear_eq (b : OrthonormalBasis ι ℂ E)
    (b' : OrthonormalBasis κ ℂ E) (Φ : E →ₗ⋆[ℂ] E →ₗ[ℂ] W) :
    ∑ i, Φ (b i) (b i) = ∑ k, Φ (b' k) (b' k) := by
  classical
  calc
    _ = ∑ i, ∑ k, ∑ l, (inner ℂ (b' l) (b i) * inner ℂ (b i) (b' k)) • Φ (b' k) (b' l) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← b'.sum_repr' (b i)]
      simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, Finset.smul_sum,
        smul_smul, inner_conj_symm, RingHom.id_apply]
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ l, (∑ i, inner ℂ (b' l) (b i) * inner ℂ (b i) (b' k)) • Φ (b' k) (b' l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [b.sum_inner_mul_inner, b'.inner_eq_ite, ite_smul, one_smul, zero_smul]
      simp
