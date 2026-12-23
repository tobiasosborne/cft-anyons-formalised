/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.InvariantClosureProjection

/-!
# The Schröder–Bernstein theorem for isometries of Hilbert spaces

Two linear isometries `V : K → L` and `V' : L → K` give a unitary `W : K → L`. It is `V` on the
closed span `Z` of the subspaces `(V' V)ⁿ (ran V')ᗮ` and the inverse of `V'` on the orthogonal
complement of `Z`. So it intertwines all that `V` and `V'` intertwine.
-/

@[expose] public section

open scoped InnerProductSpace

namespace LinearIsometry

variable {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- Two isometries in opposite directions give a unitary, which intertwines every pair of operators
that both isometries intertwine together with the adjoints. -/
theorem exists_linearIsometryEquiv_intertwining (V : K →ₗᵢ[ℂ] L) (V' : L →ₗᵢ[ℂ] K) :
    ∃ W : K ≃ₗᵢ[ℂ] L, ∀ (T : K →L[ℂ] K) (T' : L →L[ℂ] L),
      (∀ x, V (T x) = T' (V x)) → (∀ y, V' (T' y) = T (V' y)) →
      (∀ x, V (T.adjoint x) = T'.adjoint (V x)) → (∀ y, V' (T'.adjoint y) = T.adjoint (V' y)) →
      ∀ x, W (T x) = T' (W x) := by
  let P : K →L[ℂ] L := V'.toContinuousLinearMap.adjoint
  have hP (x : K) (y : L) : ⟪P x, y⟫_ℂ = ⟪x, V' y⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_left V'.toContinuousLinearMap y x
  have hPV (y : L) : P (V' y) = y := ext_inner_right ℂ fun z ↦ by rw [hP, V'.inner_map_map]
  let G : Set K := {x | ∃ (n : ℕ) (w : K), P w = 0 ∧ (fun x ↦ V' (V x))^[n] w = x}
  let U := Submodule.span ℂ G
  let Z := U.topologicalClosure
  have hGZ {x : K} (hx : x ∈ G) : x ∈ Z := U.le_topologicalClosure (Submodule.subset_span hx)
  have hUZ {S : K →L[ℂ] K} (hS : ∀ x ∈ G, S x ∈ G) : ∀ x ∈ U, S x ∈ U :=
    fun x hx ↦ (Submodule.span_le (p := U.comap S.toLinearMap)).mpr
      (fun y hy ↦ Submodule.subset_span (hS y hy)) hx
  have : CompleteSpace Z := U.isClosed_topologicalClosure.completeSpace_coe
  have hRZ {x : K} (hx : x ∈ Z) : V' (V x) ∈ Z := by
    let R : K →L[ℂ] K := V'.toContinuousLinearMap ∘L V.toContinuousLinearMap
    refine map_mem_closure (f := R) R.continuous hx (hUZ (S := R) ?_)
    rintro _ ⟨n, w, hw, rfl⟩
    exact ⟨n + 1, w, hw, Function.iterate_succ_apply' ..⟩
  -- on the orthogonal complement of `Z` the adjoint of `V'` inverts `V'`
  have hZP {x : K} (hx : x ∈ Zᗮ) : V' (P x) = x := by
    have hd : x - V' (P x) ∈ Z := hGZ ⟨0, _, by rw [map_sub, hPV, sub_self], rfl⟩
    have h0 : ⟪x - V' (P x), x - V' (P x)⟫_ℂ = 0 := by
      rw [inner_sub_right, Submodule.inner_right_of_mem_orthogonal hd hx, ← hP, map_sub, hPV,
        sub_self, inner_zero_left, sub_zero]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
  let e := Z.starProjection
  have he (x : K) : e x ∈ Z := Z.starProjection_apply_mem x
  have he' (x : K) : x - e x ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal x
  let W₀ : K →ₗ[ℂ] L := V.toLinearMap ∘ₗ e.toLinearMap +
    P.toLinearMap ∘ₗ (LinearMap.id - e.toLinearMap)
  have hW₀ (x : K) : W₀ x = V (e x) + P (x - e x) := rfl
  have hnorm (x : K) : ‖W₀ x‖ = ‖x‖ := by
    have h1 : V' (W₀ x) = V' (V (e x)) + (x - e x) := by rw [hW₀, map_add, hZP (he' x)]
    have h2 := norm_add_pow_two (𝕜 := ℂ) (V' (V (e x))) (x - e x)
    have h3 := norm_add_pow_two (𝕜 := ℂ) (e x) (x - e x)
    rw [Submodule.inner_right_of_mem_orthogonal (hRZ (he x)) (he' x), V'.norm_map, V.norm_map] at h2
    rw [Submodule.inner_right_of_mem_orthogonal (he x) (he' x), add_sub_cancel] at h3
    rw [← V'.norm_map, h1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h2.trans h3.symm)
  let W : K →ₗᵢ[ℂ] L := ⟨W₀, hnorm⟩
  have hWZ {x : K} (hx : x ∈ Z) : W x = V x := by
    change W₀ x = V x
    rw [hW₀, show e x = x from Submodule.starProjection_eq_self_iff.mpr hx, sub_self, map_zero,
      add_zero]
  have hWZ' {x : K} (hx : x ∈ Zᗮ) : W x = P x := by
    change W₀ x = P x
    rw [hW₀, show e x = 0 from (Submodule.starProjection_apply_eq_zero_iff _).mpr hx, sub_zero,
      map_zero, zero_add]
  -- a vector orthogonal to the range of `W` is zero
  have hsurj : Function.Surjective W := by
    have hc : IsClosed (LinearMap.range W.toLinearMap : Set L) :=
      W.isometry.isClosedEmbedding.isClosed_range
    have : CompleteSpace (LinearMap.range W.toLinearMap) := hc.completeSpace_coe
    refine LinearMap.range_eq_top.mp ((Submodule.orthogonal_eq_bot_iff).mp
      ((Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_))
    have hy' (x : K) : ⟪W x, y⟫_ℂ = 0 := hy _ ⟨x, rfl⟩
    have h1 : V' y ∈ Z := by
      rw [← Z.orthogonal_orthogonal]
      intro x hx
      rw [← hP, ← hWZ' hx, hy']
    have h2 : V' y ∈ Zᗮ := by
      rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
      refine fun u hu ↦ Submodule.span_induction ?_ (inner_zero_left _)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
      rintro _ ⟨n, w, hw, rfl⟩
      cases n with
      | zero => exact (hP w y).symm.trans (by rw [hw, inner_zero_left])
      | succ n =>
        rw [Function.iterate_succ_apply', V'.inner_map_map, ← hWZ (hGZ ⟨n, w, hw, rfl⟩), hy']
    have h3 : V' y = 0 := inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal h1 h2)
    exact V'.injective (h3.trans (map_zero V').symm)
  refine ⟨LinearIsometryEquiv.ofSurjective W hsurj, fun T T' h1 h2 h3 h4 x ↦ ?_⟩
  have hG {S : K →L[ℂ] K} {S' : L →L[ℂ] L} (hS : ∀ x, V (S x) = S' (V x))
      (hS' : ∀ y, V' (S' y) = S (V' y)) (hS'' : ∀ x, P (S x) = S' (P x)) : ∀ x ∈ G, S x ∈ G := by
    rintro _ ⟨n, w, hw, rfl⟩
    refine ⟨n, S w, by rw [hS'', hw, map_zero], ?_⟩
    have hc : Function.Commute S fun x ↦ V' (V x) := fun x ↦ by
      change S (V' (V x)) = V' (V (S x))
      rw [hS, hS']
    exact (hc.iterate_right n w).symm
  have hPT (x : K) : P (T x) = T' (P x) := ext_inner_right ℂ fun y ↦ by
    rw [hP, ← T.adjoint_inner_right, ← h4, ← hP, T'.adjoint_inner_right]
  have hPT' (x : K) : P (T.adjoint x) = T'.adjoint (P x) := ext_inner_right ℂ fun y ↦ by
    rw [hP, T.adjoint_inner_left, ← h2, ← hP, T'.adjoint_inner_left]
  have heT : e (T x) = T (e x) := Submodule.starProjection_topologicalClosure_apply_comm
    (hUZ (hG h1 h2 hPT)) (hUZ (hG h3 h4 hPT')) x
  change W₀ (T x) = T' (W₀ x)
  rw [hW₀, hW₀, heT, ← map_sub T, h1, hPT, map_add]

end LinearIsometry
