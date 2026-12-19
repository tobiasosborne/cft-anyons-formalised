/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # A range test for a bounded self-adjoint operator -/

@[expose] public section

open scoped InnerProductSpace

/-- A bound on the inner product in the norm induced by a densely ranged self-adjoint
operator gives a preimage with the same bound, by Riesz representation. -/
theorem IsSelfAdjoint.exists_apply_eq_of_inner_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : H →L[ℂ] H} (hQ : IsSelfAdjoint Q) (hd : DenseRange Q)
    (a : H) {C : ℝ} (hC : 0 ≤ C) (h : ∀ u, ‖⟪a, u⟫_ℂ‖ ≤ C * ‖Q u‖) :
    ∃ w, Q w = a ∧ ‖w‖ ≤ C := by
  let f := (innerSL ℂ a).toLinearMap
  let g := f.extendOfNorm Q.toLinearMap
  have hg (u : H) : g (Q u) = ⟪a, u⟫_ℂ :=
    LinearMap.extendOfNorm_eq hd ⟨C, h⟩ u
  let w := (InnerProductSpace.toDual ℂ H).symm g
  refine ⟨w, ?_, ?_⟩
  · apply ext_inner_right ℂ
    intro u
    calc
      _ = ⟪w, Q u⟫_ℂ := hQ.isSymmetric w u
      _ = _ := by rw [InnerProductSpace.toDual_symm_apply, hg]
  · rw [show ‖w‖ = ‖g‖ from (InnerProductSpace.toDual ℂ H).symm.norm_map g]
    exact LinearMap.opNorm_extendOfNorm_le hd hC h
