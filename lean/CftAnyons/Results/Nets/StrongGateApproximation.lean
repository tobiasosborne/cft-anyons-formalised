/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FiniteRankStrongConvergence
public import CftAnyons.ForMathlib.NearIdentitySquareRoot
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Finite unitaries on an exhaustion approximate a unitary strongly

Module `strong-gate-approximation`.
-/

@[expose] public section

namespace CftAnyons

open Filter
open scoped InnerProduct Topology

open ContinuousLinearMap

private theorem extend_isometry_to_supported_unitary {D : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    (M N : Submodule ℂ D) [FiniteDimensional ℂ N] (hMN : M ≤ N)
    (W : M →ₗᵢ[ℂ] D) (hW : ∀ x, W x ∈ N) :
    ∃ v : D →L[ℂ] D, v ∈ unitary (D →L[ℂ] D) ∧
      v * N.starProjection = N.starProjection * v ∧
      v * (1 - N.starProjection) = 1 - N.starProjection ∧ ∀ x : M, v x = W x := by
  let inclusion := (N.subtype.comp (M.comap N.subtype).subtype).codRestrict M fun x ↦ x.2
  let L : M.comap N.subtype →ₗᵢ[ℂ] N :=
    { toLinearMap := (W.toLinearMap.comp inclusion).codRestrict N fun x ↦ hW (inclusion x)
      norm_map' := fun x ↦ W.norm_map (inclusion x) }
  let V := L.extend.toLinearIsometryEquiv rfl
  let b := N.subtypeL ∘L (V : N →L[ℂ] N) ∘L N.orthogonalProjectionOnto
  let Q := N.starProjection
  let K := 1 - Q
  have hQ : IsStarProjection Q := isStarProjection_starProjection
  have hK := hQ.one_sub
  have hp : N.orthogonalProjectionOnto ∘L N.subtypeL = 1 := by
    apply ContinuousLinearMap.ext
    exact N.orthogonalProjectionOnto_mem_subspace_eq_self
  have hQV : Q * b = b := by
    change (N.subtypeL ∘L N.orthogonalProjectionOnto) ∘L
      (N.subtypeL ∘L (V : N →L[ℂ] N) ∘L N.orthogonalProjectionOnto) = _
    rw [comp_assoc, ← comp_assoc N.orthogonalProjectionOnto N.subtypeL, hp]
    simp only [b, one_def, id_comp]
  have hVQ : b * Q = b := by
    change (N.subtypeL ∘L (V : N →L[ℂ] N) ∘L N.orthogonalProjectionOnto) ∘L
      (N.subtypeL ∘L N.orthogonalProjectionOnto) = _
    simp only [comp_assoc, ← comp_assoc N.orthogonalProjectionOnto N.subtypeL, hp]
    simp only [b, one_def, id_comp]
  have hkV : K * b = 0 := by simp [K, sub_mul, hQV]
  have hVk : b * K = 0 := by simp [K, mul_sub, hVQ]
  have hVadj : b† = N.subtypeL ∘L (V.symm : N →L[ℂ] N) ∘L N.orthogonalProjectionOnto := by
    simp only [b, adjoint_comp, Submodule.adjoint_subtypeL,
      Submodule.adjoint_orthogonalProjectionOnto,
      LinearIsometryEquiv.adjoint_eq_symm, comp_assoc]
  have hVprod : star b * b = Q ∧ b * star b = Q := by
    simp only [star_eq_adjoint, hVadj]
    constructor <;> ext x
    · change (V.symm (N.orthogonalProjectionOnto (V (N.orthogonalProjectionOnto x))) : D) =
        (N.orthogonalProjectionOnto x : D)
      rw [N.orthogonalProjectionOnto_mem_subspace_eq_self, V.symm_apply_apply]
    · change (V (N.orthogonalProjectionOnto (V.symm (N.orthogonalProjectionOnto x))) : D) =
        (N.orthogonalProjectionOnto x : D)
      rw [N.orthogonalProjectionOnto_mem_subspace_eq_self, V.apply_symm_apply]
  have hk₂ : K * K = K := hK.isIdempotentElem.eq
  have hkadj : star K = K := hK.isSelfAdjoint.star_eq
  have hkVa : K * star b = 0 := by simpa [star_mul, hkadj] using congrArg star hVk
  have hVak : star b * K = 0 := by simpa [star_mul, hkadj] using congrArg star hkV
  refine ⟨b + K, ?_, ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    simp only [star_add, add_mul, mul_add, hkadj, hVprod.1, hVprod.2,
      hkVa, hVak, hkV, hVk, add_zero, zero_add, hk₂]
    exact ⟨add_sub_cancel _ _, add_sub_cancel _ _⟩
  · change (b + K) * Q = Q * (b + K)
    rw [add_mul, mul_add, hVQ, hQV, hQ.mul_one_sub_self, hQ.one_sub_mul_self]
  · change (b + K) * K = K
    rw [add_mul, hVk, zero_add, hk₂]
  · intro x
    let xN : N := ⟨x, hMN x.2⟩
    let xL : M.comap N.subtype := ⟨xN, x.2⟩
    have hVx : V xN = L xL := L.extend_apply xL
    have hpX : N.orthogonalProjectionOnto (x : D) = xN :=
      N.orthogonalProjectionOnto_mem_subspace_eq_self xN
    change b (x : D) + ((1 - Q) : D →L[ℂ] D) x = _
    simp only [b, comp_apply, hpX, Q, Submodule.starProjection, sub_apply, one_apply_eq_self,
      Submodule.subtypeL_apply]
    change (V xN : D) + ((x : D) - (x : D)) = W x
    rw [hVx, sub_self, add_zero]
    rfl

/-- `module: strong-gate-approximation.approx` -/
theorem exists_unitary_tendsto_of_finiteRank {𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace
    ℂ 𝒟] [CompleteSpace 𝒟] (u : 𝒟 →L[ℂ] 𝒟) (hu : u ∈ unitary (𝒟 →L[ℂ] 𝒟)) (F : ℕ → 𝒟 →L[ℂ] 𝒟) (hF :
    ∀ j, IsStarProjection (F j)) (hFd : ∀ j, FiniteDimensional ℂ (LinearMap.range (F
    j).toLinearMap)) (hmono : ∀ j, F (j + 1) ∘L F j = F j) (hlim : ∀ ψ, Tendsto (fun j ↦ F j ψ)
    atTop (𝓝 ψ)) : ∃ v : ℕ → 𝒟 →L[ℂ] 𝒟, (∀ j, v j ∈ unitary (𝒟 →L[ℂ] 𝒟)) ∧ (∀ j, v j ∘L F j = F j
    ∘L v j) ∧ (∀ j, v j ∘L (1 - F j) = 1 - F j) ∧ ∀ ψ, Tendsto (fun j ↦ v j ψ) atTop (𝓝 (u ψ)) := by
  classical
  let E (m : ℕ) := LinearMap.range (F m).toLinearMap
  let instE (m : ℕ) : FiniteDimensional ℂ (E m) := hFd m
  have heq (j : ℕ) : F j = (E j).starProjection := by
    obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp (hF j)
    exact h
  have hfix (m j : ℕ) (hmj : m ≤ j) : F j ∘L F m = F m := by
    induction j, hmj using Nat.le_induction with
    | base => exact (hF m).isIdempotentElem.eq
    | succ j _ ih =>
      calc
        F (j + 1) ∘L F m = F (j + 1) ∘L (F j ∘L F m) :=
          congrArg (fun A ↦ F (j + 1) ∘L A) ih.symm
        _ = F m := by rw [← comp_assoc, hmono j, ih]
  have hle (m j : ℕ) (hmj : m ≤ j) : E m ≤ E j := by
    rintro x ⟨y, rfl⟩
    exact ⟨F m y, DFunLike.congr_fun (hfix m j hmj) y⟩
  let δ (m : ℕ) : ℝ := 1 / (4 * (m + 1))
  have hδpos (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  have hδsmall (m : ℕ) : δ m ≤ 1 / 4 := by
    dsimp [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hδanti : Antitone δ := by
    intro m n hmn
    dsimp [δ]
    gcongr
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have hden : Tendsto (fun m : ℕ ↦ 4 * ((m : ℝ) + 1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    have ht : Tendsto (fun m : ℕ ↦ (4 * ((m : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden
    simpa only [δ, one_div] using ht
  let eligible (j : ℕ) := (Finset.range (j + 1)).filter
    fun m ↦ ‖(1 - F j) ∘L u ∘L F m‖ ≤ δ m
  have htail (m : ℕ) : ∀ᶠ j in atTop, m ∈ eligible j := by
    have ht := ContinuousLinearMap.tendsto_norm_sub_comp_of_finiteDimensional_range
      (fun j ↦ F j ∘L u) u (fun ψ ↦ hlim (u ψ)) (F m)
    have hnorm (j : ℕ) : ‖(1 - F j) ∘L u ∘L F m‖ =
        ‖(F j ∘L u - u) ∘L F m‖ := by
      rw [sub_comp, norm_sub_rev, sub_comp]
      simp only [one_def, id_comp, comp_assoc]
    filter_upwards [eventually_ge_atTop m, ht.eventually_lt_const (hδpos m)] with j hj hj'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      (hnorm j).trans_le hj'.le⟩
  have hwitness (j : ℕ) : ∃ v : 𝒟 →L[ℂ] 𝒟, v ∈ unitary (𝒟 →L[ℂ] 𝒟) ∧
      v * F j = F j * v ∧ v * (1 - F j) = 1 - F j ∧
      ∀ m ∈ eligible j, ∀ x : E m, ‖v x - u x‖ ≤ 2 * δ m * ‖x‖ := by
    by_cases hj : (eligible j).Nonempty
    · let k := (eligible j).max' hj
      have hk := (eligible j).max'_mem hj
      have hk' := Finset.mem_filter.mp hk
      have hkj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'.1)
      let U := u ∘L (E k).subtypeL
      have hU : U† ∘L U = 1 := by
        apply U.norm_map_iff_adjoint_comp_self.mp
        intro x
        exact u.norm_map_of_mem_unitary hu x
      let B := F j ∘L U
      let W := (1 - F j) ∘L U
      have hW : ‖W‖ ≤ δ k := by
        refine W.opNorm_le_bound (hδpos k).le fun x ↦ ?_
        have hx := (E k).starProjection_mem_subspace_eq_self x
        have h := ((1 - F j) ∘L u ∘L F k).le_of_opNorm_le hk'.2 (x : 𝒟)
        change ‖(1 - F j) (u (x : 𝒟))‖ ≤ δ k * ‖(x : 𝒟)‖
        simpa only [comp_apply, heq k, hx] using h
      have hGram : B† ∘L B = 1 - W† ∘L W := by
        rw [eq_sub_iff_add_eq]
        exact (adjoint_comp_projection_gram_add U (F j) (hF j)).trans hU
      obtain ⟨C, hC, -, hclose⟩ := exists_polar_correction B W 1
        ⟨by simp [IsIdempotentElem], star_one _⟩ (comp_id W) hGram (δ k)
        (hδpos k).le ((hδsmall k).trans_lt (by norm_num)) hW
      let Z := B ∘L C
      let X : E k →ₗᵢ[ℂ] 𝒟 :=
        { Z.toLinearMap with norm_map' := Z.norm_map_iff_adjoint_comp_self.mpr hC }
      have hX (x : E k) : X x ∈ E j := ⟨U (C x), rfl⟩
      obtain ⟨v, hv, hvF, hvK, hvx⟩ := extend_isometry_to_supported_unitary
        (E k) (E j) (hle k j hkj) X hX
      refine ⟨v, hv, (heq j).symm ▸ hvF, (heq j).symm ▸ hvK, ?_⟩
      intro m hm x
      have hmk := (eligible j).le_max' m hm
      let y : E k := ⟨x, hle m k hmk x.2⟩
      have hsub : B - U = -W := by
        change F j ∘L U - U = -((1 - F j) ∘L U)
        rw [sub_comp, one_def, id_comp, neg_sub]
      have hdist : ‖Z - U‖ ≤ 2 * δ k := by
        rw [← sub_add_sub_cancel Z B U, hsub]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
        have := hδsmall k
        nlinarith [hclose, hW, hδpos k]
      calc
        ‖v x - u x‖ = ‖(Z - U) y‖ := by
          rw [← show (y : 𝒟) = x from rfl, hvx]
          rfl
        _ ≤ 2 * δ k * ‖y‖ := (Z - U).le_of_opNorm_le hdist y
        _ ≤ 2 * δ m * ‖x‖ := by
          change 2 * δ k * ‖(x : 𝒟)‖ ≤ 2 * δ m * ‖(x : 𝒟)‖
          gcongr
          exact hδanti hmk
    · refine ⟨1, one_mem _, by simp, by simp, ?_⟩
      intro m hm
      exact (hj ⟨m, hm⟩).elim
  choose v hv hvF hvK hvclose using hwitness
  refine ⟨v, hv, hvF, hvK, fun ψ ↦ ?_⟩
  refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
  have hd : Tendsto (fun m ↦ 2 * δ m * ‖ψ‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((hδlim.const_mul (2 : ℝ)).mul (tendsto_const_nhds (x := ‖ψ‖)))
  have hψ := tendsto_iff_norm_sub_tendsto_zero.mp (hlim ψ)
  obtain ⟨m, hm, hm'⟩ := ((hψ.eventually_lt_const (show 0 < η / 4 by positivity)).and
    (hd.eventually_lt_const (show 0 < η / 2 by positivity))).exists
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (htail m)
  refine ⟨J, fun j hj ↦ ?_⟩
  let x : E m := ⟨F m ψ, ⟨ψ, rfl⟩⟩
  have hx : ‖x‖ ≤ ‖ψ‖ := (F m).le_of_opNorm_le ((hF m).norm_le _) ψ |>.trans (one_mul _).le
  have hvx := (hvclose j m (hJ j hj) x).trans
    (mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) (hδpos m).le))
  rw [dist_eq_norm]
  calc
    ‖v j ψ - u ψ‖ = ‖v j (ψ - x) + (v j x - u x) + u (x - ψ)‖ := by
      simp only [map_sub]
      abel_nf
    _ ≤ ‖ψ - x‖ + ‖v j x - u x‖ + ‖x - ψ‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa only [(v j).norm_map_of_mem_unitary (hv j)] using
          norm_add_le (v j (ψ - x)) (v j x - u x)
      · rw [u.norm_map_of_mem_unitary hu]
    _ < η := by
      rw [norm_sub_rev ψ (x : 𝒟)]
      change ‖F m ψ - ψ‖ + ‖v j x - u x‖ + ‖F m ψ - ψ‖ < η
      linarith

/-- `module: strong-gate-approximation.adjoint` -/
theorem tendsto_adjoint_apply_of_unitary {𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] {ι : Type*} {l : Filter ι} (v : ι → 𝒟 →L[ℂ] 𝒟) (hv : ∀ i, v i ∈ unitary (𝒟
    →L[ℂ] 𝒟)) (u : 𝒟 →L[ℂ] 𝒟) (hu : u ∈ unitary (𝒟 →L[ℂ] 𝒟)) (h : ∀ ψ, Tendsto (fun i ↦ v i ψ) l (𝓝
    (u ψ))) (ψ : 𝒟) : Tendsto (fun i ↦ ((v i)†) ψ) l (𝓝 ((u†) ψ)) := by
  have hu₁ : u ((u†) ψ) = ψ := DFunLike.congr_fun (Unitary.mul_star_self_of_mem hu) ψ
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hnorm (i : ι) : ‖((v i)†) ψ - (u†) ψ‖ = ‖v i ((u†) ψ) - ψ‖ := by
    rw [← (v i).norm_map_of_mem_unitary (hv i), map_sub, norm_sub_rev]
    have hv₁ : v i (((v i)†) ψ) = ψ :=
      DFunLike.congr_fun (Unitary.mul_star_self_of_mem (hv i)) ψ
    rw [hv₁]
  simp_rw [hnorm]
  have ht := h ((u†) ψ)
  rw [hu₁] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mp ht

/-- `module: strong-gate-approximation.comp` -/
theorem tendsto_comp_apply_of_bounded {H 𝒟 𝒟' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ
    H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ
    𝒟'] {ι : Type*} {l : Filter ι} (A : ι → 𝒟 →L[ℂ] 𝒟') (A₀ : 𝒟 →L[ℂ] 𝒟') (B : ι → H →L[ℂ] 𝒟) (B₀ :
    H →L[ℂ] 𝒟) (C : ℝ) (hA : ∀ i, ‖A i‖ ≤ C) (hAt : ∀ ψ, Tendsto (fun i ↦ A i ψ) l (𝓝 (A₀ ψ))) (hBt
    : ∀ ξ, Tendsto (fun i ↦ B i ξ) l (𝓝 (B₀ ξ))) (ξ : H) : Tendsto (fun i ↦ (A i ∘L B i) ξ) l (𝓝
    ((A₀ ∘L B₀) ξ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have htB := tendsto_iff_norm_sub_tendsto_zero.mp (hBt ξ)
  have htA := tendsto_iff_norm_sub_tendsto_zero.mp (hAt (B₀ ξ))
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun i ↦ max C 0 * ‖B i ξ - B₀ ξ‖ + ‖A i (B₀ ξ) - A₀ (B₀ ξ)‖) ?_ ?_
  · intro i
    change ‖A i (B i ξ) - A₀ (B₀ ξ)‖ ≤ _
    rw [← sub_add_sub_cancel (A i (B i ξ)) (A i (B₀ ξ)), ← map_sub]
    exact (norm_add_le _ _).trans (add_le_add_left
      ((A i).le_of_opNorm_le ((hA i).trans (le_max_left _ _)) _) _)
  · simpa only [mul_zero, zero_add] using (htB.const_mul (max C 0)).add htA

end CftAnyons
