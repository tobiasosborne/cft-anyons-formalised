/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.WotCompactBall
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # Limits of matrix coefficients of bounded families of operators -/

@[expose] public section

open Filter Topology
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {ι G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Along an ultrafilter the matrix coefficients of a bounded family of operators converge to those
of an operator with the same bound. Auxiliary to `module: joint-compression-rules.intertwines`. -/
theorem exists_tendsto_inner_of_norm_le (F : Ultrafilter ι) {X : ι → G →L[ℂ] G} {C : ℝ}
    (hC : ∀ k, ‖X k‖ ≤ C) :
    ∃ Y : G →L[ℂ] G, ‖Y‖ ≤ C ∧ ∀ ξ η, Tendsto (fun k ↦ ⟪η, X k ξ⟫_ℂ) F (𝓝 ⟪η, Y ξ⟫_ℂ) := by
  have hball := CftAnyons.ContinuousLinearMapWOT.isCompact_equiv_symm_closedBall (H := G) C
  obtain ⟨_, ⟨Y, hY, rfl⟩, hlim⟩ :=
    hball.ultrafilter_le_nhds' (F.map fun k ↦ ContinuousLinearMapWOT.equiv.symm (X k))
      (Ultrafilter.mem_map.2 <| Filter.univ_mem' fun k ↦
        ⟨X k, mem_closedBall_zero_iff.2 (hC k), rfl⟩)
  exact ⟨Y, mem_closedBall_zero_iff.1 hY,
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hlim⟩

variable {F : Filter ι} [NeBot F] {X : ι → G →L[ℂ] G} {Y : G →L[ℂ] G}

/-- An operator that commutes with a family of operators from some index on commutes with a limit of
its matrix coefficients. Auxiliary to `module: joint-compression-rules.intertwines`. -/
theorem commute_of_tendsto_inner
    (hY : ∀ ξ η, Tendsto (fun k ↦ ⟪η, X k ξ⟫_ℂ) F (𝓝 ⟪η, Y ξ⟫_ℂ)) {B : G →L[ℂ] G}
    (hB : ∀ᶠ k in F, Commute B (X k)) : Commute B Y := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
  have h := hY ξ (adjoint B η)
  simp only [adjoint_inner_left] at h
  refine tendsto_nhds_unique (h.congr' ?_) (hY (B ξ) η)
  exact hB.mono fun k hk ↦ congrArg (inner ℂ η) (DFunLike.congr_fun hk.eq ξ)

omit [CompleteSpace G] in
/-- A limit of matrix coefficients agrees with a strong limit on one vector.
Auxiliary to `module: joint-compression-rules.contains`. -/
theorem apply_eq_of_tendsto_inner
    (hY : ∀ ξ η, Tendsto (fun k ↦ ⟪η, X k ξ⟫_ℂ) F (𝓝 ⟪η, Y ξ⟫_ℂ)) {v w : G}
    (hw : Tendsto (fun k ↦ X k v) F (𝓝 w)) : Y v = w :=
  ext_inner_left ℂ fun η ↦ tendsto_nhds_unique (hY v η) (tendsto_const_nhds.inner hw)

omit [NeBot F] in
/-- The adjoints have the adjoint as the limit of their matrix coefficients.
Auxiliary to `module: joint-compression-rules.contains`. -/
theorem tendsto_inner_star
    (hY : ∀ ξ η, Tendsto (fun k ↦ ⟪η, X k ξ⟫_ℂ) F (𝓝 ⟪η, Y ξ⟫_ℂ)) (ξ η : G) :
    Tendsto (fun k ↦ ⟪η, star (X k) ξ⟫_ℂ) F (𝓝 ⟪η, star Y ξ⟫_ℂ) := by
  simpa only [star_eq_adjoint, adjoint_inner_right, RCLike.star_def, inner_conj_symm] using
    (hY η ξ).star

/-- A bounded family of operators that is in a von Neumann algebra from some index on has a limit of
its matrix coefficients in that algebra.
Auxiliary to `module: joint-compression-rules.contains`. -/
theorem _root_.VonNeumannAlgebra.exists_tendsto_inner_of_norm_le (M : VonNeumannAlgebra G)
    (F : Ultrafilter ι) {X : ι → G →L[ℂ] G} {C : ℝ} (hC : ∀ k, ‖X k‖ ≤ C)
    (hM : ∀ᶠ k in F, X k ∈ M) :
    ∃ Y ∈ M, ∀ ξ η, Tendsto (fun k ↦ ⟪η, X k ξ⟫_ℂ) F (𝓝 ⟪η, Y ξ⟫_ℂ) := by
  obtain ⟨Y, -, hY⟩ := ContinuousLinearMap.exists_tendsto_inner_of_norm_le F hC
  refine ⟨Y, ?_, hY⟩
  rw [← SetLike.mem_coe, ← M.centralizer_centralizer]
  intro Z hZ
  exact commute_of_tendsto_inner hY (hM.mono fun k hk ↦ (hZ _ hk).symm)

end ContinuousLinearMap
