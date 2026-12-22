/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Restriction of a linear isometry equivalence to the ranges of two isometries

A linear isometry equivalence that maps the range of an isometry `j` onto the range of an isometry
`j₂` restricts to a linear isometry equivalence of their domains.
-/

@[expose] public section

/-- If `U` maps the range of `j` onto the range of `j₂`, then `U ∘ j = j₂ ∘ V` for a linear isometry
equivalence `V`. -/
theorem LinearIsometryEquiv.exists_restrict {𝕜 E E₂ G G₂ : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]
    (U : E ≃ₗᵢ[𝕜] E₂) {j : G →ₗᵢ[𝕜] E} {j₂ : G₂ →ₗᵢ[𝕜] E₂}
    (h : ∀ x, U x ∈ Set.range j₂ ↔ x ∈ Set.range j) :
    ∃ V : G ≃ₗᵢ[𝕜] G₂, ∀ x, j₂ (V x) = U (j x) := by
  choose V hV using fun x ↦ (h (j x)).2 ⟨x, rfl⟩
  let V' : G →ₗᵢ[𝕜] G₂ :=
    { toFun := V
      map_add' := fun x y ↦ j₂.injective (by simp [hV])
      map_smul' := fun z x ↦ j₂.injective (by simp [hV])
      norm_map' := fun x ↦ by
        change ‖V x‖ = ‖x‖
        rw [← j₂.norm_map, hV, U.norm_map, j.norm_map] }
  refine ⟨LinearIsometryEquiv.ofSurjective V' fun y ↦ ?_, hV⟩
  obtain ⟨x, hx⟩ := (h (U.symm (j₂ y))).1 (by simp)
  exact ⟨x, j₂.injective ((hV x).trans (by simp [hx]))⟩
