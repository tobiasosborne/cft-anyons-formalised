/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Self-adjoint parts of members of a von Neumann algebra

Every member of a von Neumann algebra is `b + i c` with self-adjoint members `b` and `c`, and the
inner product of the images of one vector under two commuting self-adjoint operators is real.
-/

@[expose] public section

open Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every member of a von Neumann algebra is `b + i c` with self-adjoint members `b` and `c`. -/
theorem VonNeumannAlgebra.exists_eq_add_I_smul {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : a ∈ M) : ∃ b ∈ M, ∃ c ∈ M, IsSelfAdjoint b ∧ IsSelfAdjoint c ∧ a = b + I • c := by
  have hsmul (z : ℂ) {b : H →L[ℂ] H} (hb : b ∈ M) : z • b ∈ M :=
    M.toStarSubalgebra.smul_mem hb z
  refine ⟨realPart a, ?_, imaginaryPart a, ?_, (realPart a).2, (imaginaryPart a).2,
    (realPart_add_I_smul_imaginaryPart a).symm⟩
  · rw [realPart_apply_coe, ← coe_smul]
    exact hsmul _ (add_mem ha (star_mem ha))
  · rw [imaginaryPart_apply_coe, ← coe_smul (2 : ℝ)⁻¹]
    exact hsmul _ (hsmul _ (sub_mem ha (star_mem ha)))

/-- If `a` and `c` are commuting self-adjoint operators, then `⟪a u, c u⟫` is real. -/
theorem IsSelfAdjoint.im_inner_apply_apply_eq_zero {a c : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    (hc : IsSelfAdjoint c) (h : Commute a c) (u : H) : (inner ℂ (a u) (c u)).im = 0 := by
  rw [← conj_eq_iff_im, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right a, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, ha.star_eq, hc.star_eq]
  exact congrArg (inner ℂ u) (congr($h.eq u)).symm
