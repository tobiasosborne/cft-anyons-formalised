/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.Normed.Module.WeakDual

/-! # Compactness of operator-norm balls in the weak operator topology -/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

namespace CftAnyons

/-- Operator-norm closed balls are compact in the weak operator topology.
`module: wot-compact-ball.main` -/
theorem ContinuousLinearMapWOT.isCompact_equiv_symm_closedBall
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℝ) :
    IsCompact (ContinuousLinearMapWOT.equiv.symm '' Metric.closedBall (0 : H →L[ℂ] H) r :
      Set (H →WOT[ℂ] H)) := by
  classical
  by_cases hr : 0 ≤ r
  · rw [isCompact_iff_ultrafilter_le_nhds']
    intro f hf
    -- Apply Banach–Alaoglu to each vector after transporting it to the dual by Riesz.
    have hex (x : H) : ∃ v : H, ‖v‖ ≤ r * ‖x‖ ∧
        ∀ y : H, Tendsto (fun X : H →WOT[ℂ] H ↦ ⟪X x, y⟫_ℂ) (↑f) (𝓝 ⟪v, y⟫_ℂ) := by
      let g (X : H →WOT[ℂ] H) := (InnerProductSpace.toDual ℂ H (X x)).toWeakDual
      have hg : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) (r * ‖x‖)
          ∈ f.map g := by
        apply Ultrafilter.mem_map.mpr
        refine Filter.mem_of_superset (Ultrafilter.mem_coe.mpr hf) ?_
        rintro _ ⟨A, hA, rfl⟩
        have hnorm : ‖A‖ ≤ r := by simpa using hA
        change InnerProductSpace.toDual ℂ H (A x) ∈ Metric.closedBall 0 (r * ‖x‖)
        simpa using (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))
      obtain ⟨l, hl, hlim⟩ := IsCompact.ultrafilter_le_nhds'
        (WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) (r * ‖x‖)) (f.map g) hg
      let v := (InnerProductSpace.toDual ℂ H).symm l.toStrongDual
      have hnorm : ‖l.toStrongDual‖ ≤ r * ‖x‖ := by simpa using hl
      refine ⟨v, by simpa [v] using hnorm, fun y ↦ ?_⟩
      have ht : Tendsto g (↑f) (𝓝 l) := hlim
      rw [InnerProductSpace.toDual_symm_apply]
      exact (WeakDual.eval_continuous y).continuousAt.tendsto.comp ht
    choose v hv hlim using hex
    let A : H →ₗ[ℂ] H :=
      { toFun := v
        map_add' := fun x z ↦ ext_inner_right ℂ fun y ↦ by
          rw [inner_add_left]
          exact tendsto_nhds_unique (hlim (x + z) y)
            (by simpa only [map_add, inner_add_left] using (hlim x y).add (hlim z y))
        map_smul' := fun c x ↦ ext_inner_right ℂ fun y ↦ by
          rw [RingHom.id_apply, inner_smul_left]
          exact tendsto_nhds_unique (hlim (c • x) y)
            (by simpa only [map_smul, inner_smul_left] using
              (hlim x y).const_mul ((starRingEnd ℂ) c)) }
    let B := A.mkContinuous r hv
    refine ⟨ContinuousLinearMapWOT.equiv.symm B, ⟨B, ?_, rfl⟩, ?_⟩
    · simpa using A.mkContinuous_norm_le hr hv
    · apply ContinuousLinearMapWOT.le_nhds_iff_forall_inner_apply_le_nhds.mpr
      intro x y
      change Tendsto (fun X : H →WOT[ℂ] H ↦ ⟪y, X x⟫_ℂ) (↑f) (𝓝 ⟪y, v x⟫_ℂ)
      simpa only [Function.comp_def, RCLike.star_def, inner_conj_symm] using
        (continuous_star.continuousAt.tendsto.comp (hlim x y))
  · rw [Metric.closedBall_eq_empty.mpr (lt_of_not_ge hr), Set.image_empty]
    exact isCompact_empty

end CftAnyons
