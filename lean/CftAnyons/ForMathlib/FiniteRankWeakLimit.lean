/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-rank operators turn weak limits into norm limits

If `⟪η, w i⟫ → ⟪η, w₀⟫` for every `η` and `T` is a bounded operator of finite rank, then
`T (w i) → T w₀` in norm. The family `w` need not be bounded.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

/-- A bounded operator of finite rank maps a weakly convergent family to a norm convergent one. -/
theorem ContinuousLinearMap.tendsto_apply_of_tendsto_inner {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) [FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F))]
    {l : Filter ι} {w : ι → E} {w₀ : E}
    (hw : ∀ η : E, Tendsto (fun i ↦ ⟪η, w i⟫_𝕜) l (𝓝 ⟪η, w₀⟫_𝕜)) :
    Tendsto (fun i ↦ T (w i)) l (𝓝 (T w₀)) := by
  let b := stdOrthonormalBasis 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F))
  have key (x : E) : T x = ∑ k, ⟪adjoint T (b k : F), x⟫_𝕜 • (b k : F) := by
    have h := congrArg Subtype.val
      (b.sum_repr' ⟨T x, LinearMap.mem_range_self (T : E →ₗ[𝕜] F) x⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Submodule.coe_inner] at h
    simp only [adjoint_inner_left]
    exact h.symm
  rw [key w₀]
  simp only [key (w _)]
  exact tendsto_finsetSum _ fun k _ ↦ (hw _).smul_const _
