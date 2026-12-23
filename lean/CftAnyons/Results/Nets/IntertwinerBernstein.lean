/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Order.FixedPoints

/-!
# Cantor–Bernstein for isometries that intertwine operators

Two isometries `V : H → K` and `W : K → H` give a unitary `T : H ≃ K` that intertwines every pair
of operators that `V` and `W` intertwine together with the adjoints. The map
`M ↦ (W (V M)ᗮ)ᗮ` of the subspaces of `H` is monotone. On its least fixed point `M` the unitary is
`V`, and on `Mᗮ = W (V M)ᗮ` it is the inverse of `W`. The subspaces that are invariant under the
operators are preserved by the map and by suprema, so the least fixed point is one of them.
-/

@[expose] public section

open ContinuousLinearMap Submodule

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
/-- The image of a complete subspace under an isometry is complete. -/
private theorem completeSpace_map (V : H →ₗᵢ[ℂ] K) (M : Submodule ℂ H) [CompleteSpace M] :
    CompleteSpace (M.map V.toLinearMap) :=
  ((V.isometry.isUniformInducing.isComplete_iff (s := (M : Set H))).mpr
    (completeSpace_coe_iff_isComplete.mp ‹_›)).completeSpace_coe

/-- A subspace `M` whose orthogonal complement is `W (V M)ᗮ` gives a unitary that is `V` on `M` and
the inverse of `W` on `Mᗮ`. -/
private theorem exists_equiv_of_orthogonal_eq (V : H →ₗᵢ[ℂ] K) (W : K →ₗᵢ[ℂ] H) {M : Submodule ℂ H}
    [CompleteSpace M] (hM : Mᗮ = (M.map V.toLinearMap)ᗮ.map W.toLinearMap) :
    ∃ T : H ≃ₗᵢ[ℂ] K, ∀ m ∈ M, ∀ y ∈ (M.map V.toLinearMap)ᗮ, T (m + W y) = V m + y := by
  let T : H →L[ℂ] K := V.toContinuousLinearMap ∘L M.starProjection +
    adjoint W.toContinuousLinearMap ∘L (1 - M.starProjection)
  have hW (y : K) : adjoint W.toContinuousLinearMap (W y) = y :=
    ext_inner_left ℂ fun z ↦ by
      rw [adjoint_inner_right]
      exact W.inner_map_map z y
  have hT : ∀ m ∈ M, ∀ y ∈ (M.map V.toLinearMap)ᗮ, T (m + W y) = V m + y := by
    intro m hm y hy
    have hP : M.starProjection (m + W y) = m := by
      rw [map_add, starProjection_eq_self_iff.mpr hm,
        (starProjection_apply_eq_zero_iff M).mpr (hM ▸ mem_map_of_mem hy), add_zero]
    simp only [T, add_apply, comp_apply, sub_apply, one_apply_eq_self, hP, add_sub_cancel_left, hW,
      LinearIsometry.coe_toContinuousLinearMap]
  have hnorm (ξ : H) : ‖T ξ‖ = ‖ξ‖ := by
    obtain ⟨m, hm, z, hz, rfl⟩ := M.exists_add_mem_mem_orthogonal ξ
    obtain ⟨y, hy, rfl⟩ := hM ▸ hz
    have h₁ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (V m) y
      (hy _ (mem_map_of_mem hm))
    have h₂ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) m (W y) (hz m hm)
    refine (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖T (m + W y)‖ * ‖T (m + W y)‖ = ‖m + W y‖ * ‖m + W y‖
    rw [hT m hm y hy, h₁, h₂, V.norm_map, W.norm_map]
  have := completeSpace_map V M
  refine ⟨.ofSurjective ⟨T.toLinearMap, hnorm⟩ fun η ↦ ?_, hT⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, y, hy, rfl⟩ := (M.map V.toLinearMap).exists_add_mem_mem_orthogonal η
  exact ⟨m + W y, hT m hm y hy⟩

/-- An operator whose adjoint maps `L` into itself maps the orthogonal complement into itself. -/
private theorem apply_mem_orthogonal {b : K →L[ℂ] K} {L : Submodule ℂ K}
    (h : ∀ x ∈ L, star b x ∈ L) {y : K} (hy : y ∈ Lᗮ) : b y ∈ Lᗮ := fun x hx ↦ by
  rw [← adjoint_inner_left, ← star_eq_adjoint]
  exact hy _ (h x hx)

omit [CompleteSpace H] [CompleteSpace K] in
/-- The image under `V` of a subspace that `a` maps into itself is mapped into itself by `b` if `V`
intertwines `a` and `b`. -/
private theorem apply_mem_map {V : H →ₗᵢ[ℂ] K} {a : H →L[ℂ] H} {b : K →L[ℂ] K}
    (hV : ∀ ξ, V (a ξ) = b (V ξ)) {L : Submodule ℂ H} (h : ∀ x ∈ L, a x ∈ L) :
    ∀ y ∈ L.map V.toLinearMap, b y ∈ L.map V.toLinearMap := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨a x, h x hx, hV x⟩

/-- **Cantor–Bernstein for intertwining isometries.** Two isometries in opposite directions give a
unitary, chosen before the operators, that intertwines every pair of operators that both isometries
intertwine together with the adjoints. `module: intertwiner-bernstein.main` -/
theorem exists_linearIsometryEquiv_of_isometries {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H →ₗᵢ[ℂ] K) (W : K →ₗᵢ[ℂ] H) :
    ∃ T : H ≃ₗᵢ[ℂ] K, ∀ (a : H →L[ℂ] H) (b : K →L[ℂ] K),
      (∀ ξ, V (a ξ) = b (V ξ)) → (∀ ξ, V (star a ξ) = star b (V ξ)) →
      (∀ η, W (b η) = a (W η)) → (∀ η, W (star b η) = star a (W η)) →
      ∀ ξ, T (a ξ) = b (T ξ) := by
  let Φ : Submodule ℂ H →o Submodule ℂ H :=
    ⟨fun L ↦ ((L.map V.toLinearMap)ᗮ.map W.toLinearMap)ᗮ, fun _ _ h ↦
      orthogonal_le (map_mono (orthogonal_le (map_mono h)))⟩
  let M := Φ.lfp
  have hfix : ((M.map V.toLinearMap)ᗮ.map W.toLinearMap)ᗮ = M := Φ.map_lfp
  have hMc : CompleteSpace M := by
    rw [← hfix]
    infer_instance
  have hM : Mᗮ = (M.map V.toLinearMap)ᗮ.map W.toLinearMap := by
    have := completeSpace_map W (M.map V.toLinearMap)ᗮ
    rw [← hfix, orthogonal_orthogonal, hfix]
  obtain ⟨T, hT⟩ := exists_equiv_of_orthogonal_eq V W hM
  refine ⟨T, fun a b h₁ h₂ h₃ h₄ ↦ ?_⟩
  have hinv : (∀ x ∈ M, a x ∈ M) ∧ ∀ x ∈ M, star a x ∈ M := by
    refine Φ.lfp_induction (p := fun L ↦ (∀ x ∈ L, a x ∈ L) ∧ ∀ x ∈ L, star a x ∈ L)
      (fun L hL _ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩) fun s hs ↦ ⟨?_, ?_⟩
    · exact apply_mem_orthogonal (apply_mem_map h₄ fun y ↦ apply_mem_orthogonal (b := star b)
        (by rw [star_star]; exact apply_mem_map h₁ hL.1))
    · exact apply_mem_orthogonal (b := star a) (by
        rw [star_star]
        exact apply_mem_map h₃ fun y ↦ apply_mem_orthogonal (apply_mem_map h₂ hL.2))
    · exact sSup_le (a := (sSup s).comap a.toLinearMap) fun L hL x hx ↦
        le_sSup hL ((hs L hL).1 x hx)
    · exact sSup_le (a := (sSup s).comap (star a).toLinearMap) fun L hL x hx ↦
        le_sSup hL ((hs L hL).2 x hx)
  intro ξ
  obtain ⟨m, hm, z, hz, rfl⟩ := M.exists_add_mem_mem_orthogonal ξ
  obtain ⟨y, hy, rfl⟩ := hM ▸ hz
  change T (a (m + W y)) = b (T (m + W y))
  rw [hT m hm y hy, map_add, map_add b, ← h₁, ← h₃]
  exact hT _ (hinv.1 m hm) _ (apply_mem_orthogonal (apply_mem_map h₂ hinv.2) hy)

end CftAnyons
