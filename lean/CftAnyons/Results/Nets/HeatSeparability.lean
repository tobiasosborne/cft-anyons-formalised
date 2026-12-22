/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetDynamics
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # An injective trace-class heat forces a separable Hilbert space

The diagonal entries of a positive injective operator in an orthonormal basis are nonzero. If the
extended trace norm is finite, then they are summable, so the basis is countable. -/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator annihilates every vector at which its quadratic form vanishes. -/
private theorem apply_eq_zero_of_inner_eq_zero {X : H →L[ℂ] H} (hX : 0 ≤ X) {x : H}
    (hx : ⟪x, X x⟫_ℂ = 0) : X x = 0 := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
  have hS : S x = 0 := by
    rwa [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at hx
  simp [hS]

omit [CompleteSpace H] in
/-- The extended trace norm bounds the absolute sum of the diagonal entries in an orthonormal
family. -/
private theorem tsum_enorm_inner_le_extendedTraceNorm {ι : Type*} {e : ι → H}
    (he : Orthonormal ℂ e) (X : H →L[ℂ] H) :
    ∑' i, ‖⟪e i, X (e i)⟫_ℂ‖ₑ ≤ extendedTraceNorm X := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hs := he.comp (fun k ↦ (s.equivFin.symm k : ι))
    (Subtype.val_injective.comp s.equivFin.symm.injective)
  rw [← s.sum_coe_sort, ← s.equivFin.symm.sum_comp]
  exact le_iSup_of_le _ <| le_iSup_of_le _ <| le_iSup_of_le _ <| le_iSup₂_of_le hs hs le_rfl

/-- A Hilbert space that carries a positive injective operator of finite extended trace norm is
separable. `module: heat-separability.of_trace` -/
theorem separableSpace_of_extendedTraceNorm_ne_top {X : H →L[ℂ] H} (hX : 0 ≤ X)
    (hinj : Function.Injective X) (htr : extendedTraceNorm X ≠ ⊤) :
    TopologicalSpace.SeparableSpace H := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hne (i : w) : ‖⟪b i, X (b i)⟫_ℂ‖ₑ ≠ 0 := fun h ↦
    b.orthonormal.ne_zero i <| (map_eq_zero_iff X hinj).mp <|
      apply_eq_zero_of_inner_eq_zero hX (eNorm_eq_zero.mp h)
  have hc := Summable.countable_support_ennreal
    (ne_top_of_le_ne_top htr (tsum_enorm_inner_le_extendedTraceNorm b.orthonormal X))
  rw [Function.support_eq_univ hne, Set.countable_univ_iff] at hc
  have hsep := (Set.countable_range b).isSeparable.span (R := ℂ) |>.closure
  rw [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe] at hsep
  exact TopologicalSpace.isSeparable_univ_iff.mp hsep

/-- A Hilbert space that carries a heat of a net with rotations is separable.
`module: heat-separability.of_dynamics` -/
theorem NetDynamics.separableSpace {Ω : H} {R : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (h : NetDynamics Ω R X) : TopologicalSpace.SeparableSpace H :=
  separableSpace_of_extendedTraceNorm_ne_top h.nonneg h.injective <| by
    simpa only [CFC.rpow_one X h.nonneg] using h.extendedTraceNorm_rpow_ne_top 1 one_pos

end CftAnyons
