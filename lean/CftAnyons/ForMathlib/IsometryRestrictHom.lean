/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! # Restriction of an isometric action to the range of an isometry -/

@[expose] public section

/-- An action of a group by isometric equivalences that maps the range of an isometry `ι` into
itself comes from an action on the domain of `ι`. The equivalences may be linear over a larger ring
than `ι`. -/
theorem LinearIsometry.exists_monoidHom_apply_eq {G 𝕜 𝕜' E F : Type*} [Group G] [Semiring 𝕜]
    [Semiring 𝕜'] [NormedAddCommGroup E] [NormedAddCommGroup F] [Module 𝕜 E] [Module 𝕜 F]
    [Module 𝕜' F] [LinearMap.CompatibleSMul F F 𝕜 𝕜'] (ι : E →ₗᵢ[𝕜] F) (U : G →* (F ≃ₗᵢ[𝕜'] F))
    (h : ∀ g x, ∃ y, ι y = U g (ι x)) :
    ∃ R : G →* (E ≃ₗᵢ[𝕜] E), ∀ g x, ι (R g x) = U g (ι x) := by
  choose r hr using h
  have hmul (g g' : G) (x : E) : r (g * g') x = r g (r g' x) := ι.injective (by
    rw [hr, hr, hr, map_mul]
    rfl)
  have hone (x : E) : r 1 x = x := ι.injective (by
    rw [hr, map_one]
    rfl)
  refine ⟨{ toFun g :=
              { toFun := r g
                invFun := r g⁻¹
                left_inv x := by rw [← hmul, inv_mul_cancel, hone]
                right_inv x := by rw [← hmul, mul_inv_cancel, hone]
                map_add' x y := ι.injective (by simp only [hr, map_add])
                map_smul' c x := ι.injective ?_
                norm_map' x := ?_ }
            map_one' := by
              ext1 x
              exact hone x
            map_mul' g g' := by
              ext1 x
              exact hmul g g' x }, hr⟩
  · rw [RingHom.id_apply, ι.map_smul, hr, hr, ι.map_smul]
    exact (U g).toLinearEquiv.toLinearMap.map_smul_of_tower c (ι x)
  · change ‖r g x‖ = ‖x‖
    rw [← ι.norm_map, hr, LinearIsometryEquiv.norm_map, ι.norm_map]
