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
  have hinv (g : G) (x : E) : r g⁻¹ (r g x) = x := ι.injective (by
    rw [hr, hr, ← LinearIsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      LinearIsometryEquiv.coe_one, id])
  refine ⟨{ toFun g := { toFun := r g, invFun := r g⁻¹, left_inv := hinv g, right_inv x := ?_,
                         map_add' x y := ?_, map_smul' c x := ?_, norm_map' x := ?_ },
            map_one' := ?_, map_mul' g g' := ?_ }, hr⟩
  · simpa using hinv g⁻¹ x
  · exact ι.injective (by simp only [hr, map_add])
  · refine ι.injective ?_
    rw [RingHom.id_apply, hr, map_smul, map_smul, hr]
    exact LinearMap.map_smul_of_tower (U g).toLinearEquiv.toLinearMap c (ι x)
  · change ‖r g x‖ = ‖x‖
    rw [← ι.norm_map, hr, LinearIsometryEquiv.norm_map, ι.norm_map]
  · ext x
    refine ι.injective ((hr 1 x).trans ?_)
    rw [map_one]
    rfl
  · ext x
    refine ι.injective ((hr (g * g') x).trans ?_)
    rw [map_mul, LinearIsometryEquiv.mul_apply, ← hr g', ← hr g]
    rfl
