/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The continuous functional calculus under conjugation by an isometry

For an isometry `V` and a self-adjoint operator `S`, the continuous functional
calculus satisfies `f(V S V†) = V f(S) V†` whenever `f 0 = 0`. Positivity and
the bound `S ≤ 1` are preserved by the conjugation `S ↦ V S V†`, and the
spectrum of a positive contraction in a C⋆-algebra lies over `[0, 1]`.
-/

@[expose] public section

open scoped InnerProductSpace Topology

/-- The spectrum of an element between `0` and `1` in a C⋆-algebra with a
compatible order lies over the real interval `[0, 1]`. -/
theorem spectrum_re_mem_unitInterval_of_nonneg_le_one {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {T : A} (h0 : 0 ≤ T) (h1 : T ≤ 1) {z : ℂ}
    (hz : z ∈ spectrum ℂ T) : z.re ∈ Set.Icc (0 : ℝ) 1 := by
  have hsa := IsSelfAdjoint.of_nonneg h0
  have hr := hsa.spectrumRestricts.apply_mem hz
  exact ⟨spectrum_nonneg_of_nonneg h0 hr, (CFC.le_one_iff (R := ℝ) T hsa).mp h1 z.re hr⟩

namespace ContinuousLinearMap

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace H] [CompleteSpace G] in
/-- The operator norm of an isometry, seen as a continuous linear map, is at most `1`. -/
theorem _root_.LinearIsometry.opNorm_toContinuousLinearMap_le_one (V : H →ₗᵢ[ℂ] G) :
    ‖V.toContinuousLinearMap‖ ≤ 1 := by
  refine V.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact le_of_eq (V.norm_map x)

/-- The adjoint of an isometry does not increase norms of vectors. -/
theorem _root_.LinearIsometry.norm_adjoint_toContinuousLinearMap_apply_le (V : H →ₗᵢ[ℂ] G)
    (y : G) : ‖adjoint V.toContinuousLinearMap y‖ ≤ ‖y‖ := by
  refine ((adjoint V.toContinuousLinearMap).le_opNorm y).trans ?_
  have hn : ‖adjoint V.toContinuousLinearMap‖ = ‖V.toContinuousLinearMap‖ :=
    LinearIsometryEquiv.norm_map _ _
  rw [hn]
  calc ‖V.toContinuousLinearMap‖ * ‖y‖ ≤ 1 * ‖y‖ :=
        mul_le_mul_of_nonneg_right V.opNorm_toContinuousLinearMap_le_one (norm_nonneg y)
    _ = ‖y‖ := one_mul _

/-- Conjugation by an isometry preserves positivity. -/
theorem nonneg_isometry_comp_adjoint (V : H →ₗᵢ[ℂ] G) {S : H →L[ℂ] H} (hS : 0 ≤ S) :
    0 ≤ V.toContinuousLinearMap ∘L S ∘L adjoint V.toContinuousLinearMap := by
  rw [nonneg_iff_isPositive]
  have h := (nonneg_iff_isPositive.mp hS).adjoint_conj (adjoint V.toContinuousLinearMap)
  rwa [adjoint_adjoint] at h

private theorem isPositive_one_sub_isometry_comp_adjoint (V : H →ₗᵢ[ℂ] G) :
    (1 - V.toContinuousLinearMap ∘L adjoint V.toContinuousLinearMap).IsPositive := by
  set Vc := V.toContinuousLinearMap with hVc
  set Vd := adjoint Vc with hVd
  have hadjVd : adjoint Vd = Vc := by rw [hVd, adjoint_adjoint]
  have hsa : IsSelfAdjoint (1 - Vc ∘L Vd) := by
    rw [IsSelfAdjoint, star_sub, star_one]
    congr 1
    rw [star_eq_adjoint, adjoint_comp, hadjVd]
  rw [isPositive_def']
  refine ⟨hsa, fun x ↦ ?_⟩
  have h1 : ⟪(1 - Vc ∘L Vd) x, x⟫_ℂ = ⟪x, x⟫_ℂ - ⟪Vd x, Vd x⟫_ℂ := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left, comp_apply, adjoint_inner_right]
  have hle : ‖Vd x‖ ≤ ‖x‖ := V.norm_adjoint_toContinuousLinearMap_apply_le x
  rw [reApplyInnerSelf_apply, h1, map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq,
    sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Conjugation by an isometry preserves the bound `S ≤ 1`. -/
theorem isometry_comp_adjoint_le_one (V : H →ₗᵢ[ℂ] G) {S : H →L[ℂ] H}
    (hS : S ≤ 1) :
    V.toContinuousLinearMap ∘L S ∘L adjoint V.toContinuousLinearMap ≤ 1 := by
  rw [le_def]
  set Vc := V.toContinuousLinearMap with hVc
  set Vd := adjoint Vc with hVd
  have hdec : (1 : G →L[ℂ] G) - Vc ∘L S ∘L Vd =
      (1 - Vc ∘L Vd) + Vc ∘L (1 - S) ∘L Vd := by
    have hmid : Vc ∘L Vd = Vc ∘L (1 : H →L[ℂ] H) ∘L Vd := by
      rw [one_def, ContinuousLinearMap.id_comp]
    rw [hmid, sub_comp, comp_sub]
    abel
  rw [hdec]
  refine (isPositive_one_sub_isometry_comp_adjoint V).add ?_
  have h := (le_def.mp hS).adjoint_conj (adjoint Vc)
  rwa [adjoint_adjoint] at h

/-- For an isometry `V`, a self-adjoint operator `S` and a continuous function
`f` with `f 0 = 0`, the continuous functional calculus satisfies
`f(V S V†) = V f(S) V†`. -/
theorem cfc_isometry_comp_adjoint (V : H →ₗᵢ[ℂ] G) {S : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) {f : ℂ → ℂ} (hf : Continuous f) (hf0 : f 0 = 0) :
    cfc f (V.toContinuousLinearMap ∘L S ∘L adjoint V.toContinuousLinearMap) =
      V.toContinuousLinearMap ∘L cfc f S ∘L adjoint V.toContinuousLinearMap := by
  set Vc := V.toContinuousLinearMap with hVc
  set Vd := adjoint Vc with hVd
  have hadj : Vd ∘L Vc = 1 := LinearIsometry.adjoint_comp_self V
  have hadjVd : adjoint Vd = Vc := by rw [hVd, adjoint_adjoint]
  have hpt : ∀ z, Vd (Vc z) = z := fun z ↦ by
    have h := DFunLike.congr_fun hadj z
    rwa [comp_apply, one_apply_eq_self] at h
  let φ : (H →L[ℂ] H) →⋆ₙₐ[ℂ] (G →L[ℂ] G) :=
    { toFun := fun T ↦ Vc ∘L T ∘L Vd
      map_smul' := fun c T ↦ by simp only [smul_comp, comp_smul, MonoidHom.id_apply]
      map_zero' := by simp
      map_add' := fun T₁ T₂ ↦ by simp only [comp_add, add_comp]
      map_mul' := fun T₁ T₂ ↦ by
        ext x
        simp only [mul_apply_eq_comp, comp_apply, hpt]
      map_star' := fun T ↦ by
        simp only [star_eq_adjoint, adjoint_comp, hadjVd, ← hVd, comp_assoc] }
  have hφapply : ∀ T : H →L[ℂ] H, φ T = Vc ∘L T ∘L Vd := fun _ ↦ rfl
  have hφcont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro T₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun T hT ↦ ?_⟩
    rw [dist_eq_norm] at hT ⊢
    have hsub : φ T - φ T₀ = Vc ∘L (T - T₀) ∘L Vd := by
      rw [hφapply, hφapply, sub_comp, comp_sub]
    rw [hsub]
    refine ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
      (norm_nonneg _))).trans_lt ?_
    calc ‖Vc‖ * (‖T - T₀‖ * ‖Vd‖) ≤ 1 * (‖T - T₀‖ * 1) := by
          gcongr
          · exact V.opNorm_toContinuousLinearMap_le_one
          · have hn : ‖Vd‖ = ‖Vc‖ := by
              rw [hVd]
              exact LinearIsometryEquiv.norm_map _ _
            rw [hn]
            exact V.opNorm_toContinuousLinearMap_le_one
      _ = ‖T - T₀‖ := by ring
      _ < ε := hT
  have hφS : IsSelfAdjoint (φ S) := by
    rw [IsSelfAdjoint, ← map_star φ, hS.star_eq]
  have hmap : φ (cfcₙ f S) = cfcₙ f (φ S) :=
    φ.map_cfcₙ f S hf.continuousOn hf0 hφcont hS.isStarNormal hφS.isStarNormal
  rw [cfcₙ_eq_cfc (f := f) (a := φ S) hf.continuousOn hf0] at hmap
  rw [← hφapply S, ← hmap, cfcₙ_eq_cfc (f := f) (a := S) hf.continuousOn hf0, hφapply]

end ContinuousLinearMap
