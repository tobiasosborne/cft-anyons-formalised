/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CftAnyons.ForMathlib.IsometryPhases

/-! # Strong convergence of conjugations with unitary operators

A unitary operator that is known up to a phase determines its conjugation. So conjugations converge
strongly if the moduli of the matrix elements of the unitary operators converge. -/

@[expose] public section

open Filter Topology

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Operators that differ by a phase give the same conjugation. -/
theorem ContinuousLinearMap.smul_mul_star_smul {z : 𝕜} (hz : ‖z‖ = 1) (u x : H →L[𝕜] H) :
    z • u * x * star (z • u) = u * x * star u := by
  rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, RCLike.star_def,
    RCLike.mul_conj, hz, RCLike.ofReal_one, one_pow, one_smul]

/-- If the moduli of all matrix elements of the unitary operators `v k` converge to those of the
unitary operator `u`, then conjugation with `v k` converges strongly to conjugation with `u`. -/
theorem Unitary.tendsto_conj_apply {ι : Type*} {l : Filter ι} {v : ι → unitary (H →L[𝕜] H)}
    {u : unitary (H →L[𝕜] H)} (h : ∀ ξ η : H, Tendsto
      (fun k ↦ ‖inner 𝕜 η ((v k : H →L[𝕜] H) ξ)‖) l (𝓝 ‖inner 𝕜 η ((u : H →L[𝕜] H) ξ)‖))
    (x : H →L[𝕜] H) (ξ : H) :
    Tendsto (fun k ↦ ((v k : H →L[𝕜] H) * x * star (v k : H →L[𝕜] H)) ξ) l
      (𝓝 (((u : H →L[𝕜] H) * x * star (u : H →L[𝕜] H)) ξ)) := by
  have hu : (u : H →L[𝕜] H) * star (u : H →L[𝕜] H) = 1 := Unitary.coe_mul_star_self u
  let V (w : unitary (H →L[𝕜] H)) : H →ₗᵢ[𝕜] H := ⟨(w : H →L[𝕜] H).toLinearMap, Unitary.norm_map w⟩
  obtain ⟨z, hz, hlim⟩ := LinearIsometry.exists_phase_tendsto_apply (v := fun k ↦ V (v k))
    (u := V u) h
  let w (k : ι) : H →L[𝕜] H := z k • (v k : H →L[𝕜] H)
  have hw (k : ι) (ξ : H) : ‖w k ξ‖ = ‖ξ‖ := by
    simp only [w, smul_apply, norm_smul, hz, one_mul]
    exact Unitary.norm_map _ _
  have hlim' (ξ : H) : Tendsto (fun k ↦ w k ξ) l (𝓝 ((u : H →L[𝕜] H) ξ)) := hlim ξ
  have hww (k : ι) : w k * star (w k) = 1 := by
    simpa [w] using ContinuousLinearMap.smul_mul_star_smul (hz k) (v k : H →L[𝕜] H) 1
  have hww' (k : ι) (ξ : H) : w k (star (w k) ξ) = ξ := by
    rw [← mul_apply_eq_comp, hww, one_apply_eq_self]
  -- the adjoints converge too
  have hstar : Tendsto (fun k ↦ star (w k) ξ - star (u : H →L[𝕜] H) ξ) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h₁ := (hlim' (star (u : H →L[𝕜] H) ξ)).const_sub ξ
    rw [← mul_apply_eq_comp, hu, one_apply_eq_self, sub_self] at h₁
    refine (tendsto_zero_iff_norm_tendsto_zero.1 h₁).congr fun k ↦ ?_
    rw [← hw k (star (w k) ξ - star (u : H →L[𝕜] H) ξ), map_sub, hww']
  have h₂ : Tendsto (fun k ↦ w k (x (star (w k) ξ - star (u : H →L[𝕜] H) ξ))) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hw]
    have h₂ := (x.continuous.tendsto 0).norm.comp hstar
    rwa [map_zero, norm_zero] at h₂
  have h₃ := h₂.add (hlim' (x (star (u : H →L[𝕜] H) ξ)))
  rw [zero_add] at h₃
  refine h₃.congr fun k ↦ ?_
  rw [← ContinuousLinearMap.smul_mul_star_smul (hz k)]
  simp only [map_sub, sub_add_cancel]
  rfl
