/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Strong convergence on finite-dimensional ranges -/

@[expose] public section

open Filter
open scoped Topology InnerProductSpace

/-- Strong convergence becomes operator-norm convergence after composition with a fixed map
of finite rank. -/
theorem ContinuousLinearMap.tendsto_norm_sub_comp_of_finiteDimensional_range
    {H 𝒟 𝒟' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [NormedAddCommGroup 𝒟']
    [InnerProductSpace ℂ 𝒟'] {ι : Type*} {l : Filter ι} (B : ι → 𝒟 →L[ℂ] 𝒟') (B₀ : 𝒟 →L[ℂ] 𝒟') (hB
    : ∀ ψ, Tendsto (fun i ↦ B i ψ) l (𝓝 (B₀ ψ))) (F : H →L[ℂ] 𝒟) [FiniteDimensional ℂ
    (LinearMap.range F.toLinearMap)] : Tendsto (fun i ↦ ‖(B i - B₀) ∘L F‖) l (𝓝 0) := by
  let M := LinearMap.range F.toLinearMap
  let v := stdOrthonormalBasis ℂ M
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun i ↦ ‖F‖ * ∑ j, ‖(B i - B₀) (v j : 𝒟)‖) ?_ ?_
  · intro i
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun x ↦ ?_
    let y : M := ⟨F x, ⟨x, rfl⟩⟩
    have hexpand : ∑ j, ⟪v j, y⟫_ℂ • (v j : 𝒟) = F x := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg M.subtype (v.sum_repr' y)
    have hcoeff (j : Fin (Module.finrank ℂ M)) : ‖⟪v j, y⟫_ℂ‖ ≤ ‖F‖ * ‖x‖ := by
      calc
        ‖⟪v j, y⟫_ℂ‖ ≤ ‖v j‖ * ‖y‖ := norm_inner_le_norm _ _
        _ = ‖F x‖ := by rw [v.orthonormal.norm_eq_one, one_mul]; rfl
        _ ≤ ‖F‖ * ‖x‖ := F.le_opNorm x
    calc
      ‖((B i - B₀) ∘L F) x‖ =
          ‖∑ j, ⟪v j, y⟫_ℂ • (B i - B₀) (v j : 𝒟)‖ := by
        rw [ContinuousLinearMap.comp_apply, ← hexpand, map_sum]
        simp only [map_smul]
      _ ≤ ∑ j, ‖⟪v j, y⟫_ℂ • (B i - B₀) (v j : 𝒟)‖ := norm_sum_le _ _
      _ ≤ ∑ j, (‖F‖ * ‖x‖) * ‖(B i - B₀) (v j : 𝒟)‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hcoeff j) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ac_rfl
  · have hv (j : Fin (Module.finrank ℂ M)) :
        Tendsto (fun i ↦ ‖(B i - B₀) (v j : 𝒟)‖) l (𝓝 0) := by
      simpa only [sub_apply, sub_self, norm_zero] using
        ((hB (v j : 𝒟)).sub (tendsto_const_nhds (x := B₀ (v j : 𝒟)))).norm
    simpa only [Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum Finset.univ fun j _ ↦ hv j).const_mul ‖F‖
