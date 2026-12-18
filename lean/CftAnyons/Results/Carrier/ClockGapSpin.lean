/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.ClockGap
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The clock gap does not see a spin factor

Module `clock-gap-spin`. The clock of `clock-gap` for the insertions `i ⊗ 1` and `j ⊗ 1` on a spin
space `S`, with the branch in the subspaces `F ⊗ Y k` for shrinking subspaces `Y k` of `S`, has the
gap of the clock of `i` and `j` alone. The spin factor is handled by coefficients in an orthonormal
basis of `S`.

## Main results

* `CftAnyons.ClockGapSpin.comparison`: the insertion comparison passes to `i ⊗ 1` and `j ⊗ 1`.
* `CftAnyons.ClockGapSpin.compatible`: the projection onto `F ⊗ D` is compatible with them.
* `CftAnyons.ClockGapSpin.branch`: the spaces `F ⊗ Y k` shrink, with intersection `F ⊗ ⨅ k, Y k`.
* `CftAnyons.ClockGapSpin.clockForm_eq_zero_iff`: the zeros of the clock form.
* `CftAnyons.ClockGapSpin.le_clockForm_of_orthogonal`: the gap on the orthogonal complement of the
  zeros, with the constant of `clock-gap`.
-/

@[expose] public section

open Module TensorProduct
open scoped InnerProductSpace

namespace CftAnyons.ClockGapSpin

section Coefficients

variable {E E' S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The coefficient of `z ∈ E ⊗ S` along a spin vector `v`: the image of `z` under `1 ⊗ ⟪v, ·⟫`. -/
private noncomputable def coef (v : S) : E ⊗[ℂ] S →ₗ[ℂ] E :=
  (TensorProduct.rid ℂ E).toLinearMap ∘ₗ (innerₛₗ ℂ v).lTensor E

private theorem coef_tmul (v : S) (e : E) (s : S) : coef v (e ⊗ₜ[ℂ] s) = ⟪v, s⟫_ℂ • e := by
  simp [coef]

/-- The coefficients commute with `f ⊗ 1`. -/
private theorem coef_rTensor (f : E →ₗ[ℂ] E') (v : S) (z : E ⊗[ℂ] S) :
    coef v (f.rTensor S z) = f (coef v z) := by
  induction z using TensorProduct.inductionOn with
  | tmul e s => simp [coef_tmul]
  | add x y hx hy => simp [hx, hy]

/-- The coefficients of a vector of `E ⊗ D` for a subspace `D` agree with those in `E ⊗ S`. -/
private theorem coef_lTensor_subtype (D : Submodule ℂ S) (v : D) (z : E ⊗[ℂ] D) :
    coef (v : S) (D.subtype.lTensor E z) = coef v z := by
  induction z using TensorProduct.inductionOn with
  | tmul e s => simp [coef_tmul]
  | add x y hx hy => simp [hx, hy]

/-- The inner product with a coefficient is the inner product with a product vector. -/
private theorem inner_coef (x : E) (v : S) (z : E ⊗[ℂ] S) :
    ⟪x, coef v z⟫_ℂ = ⟪x ⊗ₜ[ℂ] v, z⟫_ℂ := by
  induction z using TensorProduct.inductionOn with
  | tmul e s => simp [coef_tmul, inner_smul_right, mul_comm]
  | add x y hx hy => simp [inner_add_right, hx, hy]

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ S)

/-- A vector of `E ⊗ S` is the sum of its coefficients times the basis vectors. -/
private theorem sum_coef_tmul (z : E ⊗[ℂ] S) : ∑ t, coef (b t) z ⊗ₜ[ℂ] b t = z := by
  induction z using TensorProduct.inductionOn with
  | tmul e s =>
    simp_rw [coef_tmul, smul_tmul, ← tmul_sum, b.sum_repr']
  | add x y hx hy => simp [Finset.sum_add_distrib, hx, hy, add_tmul]

/-- The coefficients of a sum over the basis. -/
private theorem coef_sum_tmul (e : ι → E) (t : ι) : coef (b t) (∑ u, e u ⊗ₜ[ℂ] b u) = e t := by
  classical
  simp [map_sum, coef_tmul, b.inner_eq_ite]

variable [FiniteDimensional ℂ E]

/-- Parseval's identity for the coefficients. -/
private theorem norm_sq_eq_sum (z : E ⊗[ℂ] S) : ‖z‖ ^ 2 = ∑ t, ‖coef (b t) z‖ ^ 2 := by
  let a := stdOrthonormalBasis ℂ E
  rw [← (a.tensorProduct b).sum_sq_norm_inner_right z, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← a.sum_sq_norm_inner_right]
  simp [inner_coef]

end Coefficients

variable {F M G S : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-- The insertion comparison of `clock-gap` for `i` and `j` holds with the same `σ` for `i ⊗ 1` and
`j ⊗ 1`. `module: clock-gap-spin.comparison` -/
theorem comparison (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M) (σ : ℝ)
    (hi : ∀ f g, ∃ f' g', i f' = j g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i f - j g‖ ^ 2)
    (f : F ⊗[ℂ] S) (g : G ⊗[ℂ] S) :
    ∃ f' g', i.rTensor S f' = j.rTensor S g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i.rTensor S f - j.rTensor S g‖ ^ 2 := by
  let b := stdOrthonormalBasis ℂ S
  choose f' g' heq hle using fun t ↦ hi (coef (b t) f) (coef (b t) g)
  refine ⟨∑ t, f' t ⊗ₜ[ℂ] b t, ∑ t, g' t ⊗ₜ[ℂ] b t, ?_, ?_⟩
  · simp [map_sum, heq]
  · have hc (t) : coef (b t) (i.rTensor S f - j.rTensor S g) =
        i (coef (b t) f) - j (coef (b t) g) := by
      simp [coef_rTensor]
    rw [norm_sq_eq_sum b (f - _), norm_sq_eq_sum b (g - _), norm_sq_eq_sum b (_ - _),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [hc, map_sub, map_sub, coef_sum_tmul, coef_sum_tmul]
    exact hle t

/-- The projection onto `F ⊗ D` is `1 ⊗ P_D`. -/
private theorem starProjection_lTensor (D : Submodule ℂ S) (f : F ⊗[ℂ] S) :
    (D.subtype.lTensor F).range.starProjection f =
      (D.starProjection : S →ₗ[ℂ] S).lTensor F f := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (K := (D.subtype.lTensor F).range) ?_ ?_
  · have h : (D.starProjection : S →ₗ[ℂ] S) =
        D.subtype ∘ₗ (D.orthogonalProjectionOnto : S →ₗ[ℂ] D) := rfl
    rw [h, LinearMap.lTensor_comp_apply]
    exact LinearMap.mem_range_self _ _
  · rintro _ ⟨y, rfl⟩
    induction f using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, add_sub_add_comm, inner_add_right, hx, hz, add_zero]
    | tmul e s =>
      induction y using TensorProduct.inductionOn with
      | add x z hx hz => simp only [map_add, inner_add_left, hx, hz, add_zero]
      | tmul e' d =>
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ← tmul_sub, inner_tmul,
          ContinuousLinearMap.coe_coe, Submodule.subtype_apply,
          Submodule.inner_right_of_mem_orthogonal d.2 (D.sub_starProjection_mem_orthogonal s),
          mul_zero]

/-- The infimum of an antitone family on `Fin (m + 1)` is its last member. -/
private theorem iInf_of_antitone {α : Type*} [CompleteLattice α] {m : ℕ} {X : Fin (m + 1) → α}
    (hX : Antitone X) : ⨅ k, X k = X (Fin.last m) :=
  le_antisymm (iInf_le _ _) (le_iInf fun k ↦ hX (Fin.le_last k))

omit [FiniteDimensional ℂ M] [FiniteDimensional ℂ G] in
/-- If `(i ⊗ 1) f` lies in the range of `j ⊗ 1`, so does `(i ⊗ 1)` of the projection of `f` onto
`F ⊗ D`. `module: clock-gap-spin.compatible` -/
theorem compatible (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M) (D : Submodule ℂ S)
    (f : F ⊗[ℂ] S) (g : G ⊗[ℂ] S) (hfg : i.rTensor S f = j.rTensor S g) :
    ∃ g', i.rTensor S ((D.subtype.lTensor F).range.starProjection f) = j.rTensor S g' := by
  refine ⟨(D.starProjection : S →ₗ[ℂ] S).lTensor G g, ?_⟩
  rw [starProjection_lTensor]
  simp only [LinearIsometry.rTensor_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    ← LinearMap.lTensor_comp_rTensor]
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg _ hfg

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ M] [FiniteDimensional ℂ G]
  [FiniteDimensional ℂ S] in
/-- The spaces `F ⊗ Y k` shrink with `k`, and their intersection is `F ⊗ ⨅ k, Y k`.
`module: clock-gap-spin.branch` -/
theorem branch {m : ℕ} (Y : Fin m → Submodule ℂ S) (hY : Antitone Y) :
    Antitone (fun k ↦ ((Y k).subtype.lTensor F).range) ∧
      ⨅ k, ((Y k).subtype.lTensor F).range = ((⨅ k, Y k).subtype.lTensor F).range := by
  have mono {A B : Submodule ℂ S} (h : A ≤ B) :
      (A.subtype.lTensor F).range ≤ (B.subtype.lTensor F).range :=
    TensorProduct.range_map_mono le_rfl (by simpa using h)
  refine ⟨fun k l hkl ↦ mono (hY hkl), ?_⟩
  obtain _ | m := m
  · rw [iInf_of_empty, iInf_of_empty, eq_comm, LinearMap.range_eq_top]
    exact LinearMap.lTensor_surjective _ fun x ↦ ⟨⟨x, Submodule.mem_top⟩, rfl⟩
  · rw [iInf_of_antitone (fun k l hkl ↦ mono (hY hkl)), iInf_of_antitone hY]

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ M] [FiniteDimensional ℂ G]
  [FiniteDimensional ℂ S] in
/-- `F₀ ⊗ D` lies in `F ⊗ D`. -/
private theorem range_mapIncl_le (F₀ : Submodule ℂ F) (D : Submodule ℂ S) :
    (TensorProduct.mapIncl F₀ D).range ≤ (D.subtype.lTensor F).range :=
  TensorProduct.range_map_mono (by simp) le_rfl

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ M] [FiniteDimensional ℂ G] in
/-- A vector of `F ⊗ D` whose image under `i ⊗ 1` lies in the range of `j ⊗ 1` lies in `F₀ ⊗ D`,
where `F₀` is the set of `f` with `i f` in the range of `j`. -/
private theorem mem_range_mapIncl (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M) {δ : ℝ} (hδ : 0 < δ)
    (D : Submodule ℂ S) {f : F ⊗[ℂ] S} (hf : f ∈ (D.subtype.lTensor F).range) {g : G ⊗[ℂ] S}
    (hg : j.rTensor S g = δ • i.rTensor S f) :
    f ∈ (TensorProduct.mapIncl (j.toLinearMap.range.comap i.toLinearMap) D).range := by
  obtain ⟨y, rfl⟩ := hf
  let b := stdOrthonormalBasis ℂ D
  have hmem (t) : coef (b t) y ∈ j.toLinearMap.range.comap i.toLinearMap := by
    refine ⟨coef (b t : S) (δ⁻¹ • g), ?_⟩
    calc j.toLinearMap (coef (b t : S) (δ⁻¹ • g))
        = δ⁻¹ • coef (b t : S) (j.rTensor S g) := by
          rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, ← coef_rTensor]
          rfl
      _ = coef (b t : S) (i.toLinearMap.rTensor S (D.subtype.lTensor F y)) := by
          rw [hg, LinearMap.map_smul_of_tower, inv_smul_smul₀ hδ.ne']
          rfl
      _ = i.toLinearMap (coef (b t) y) := by rw [coef_rTensor, coef_lTensor_subtype]
  refine ⟨∑ t, (⟨coef (b t) y, hmem t⟩ : j.toLinearMap.range.comap i.toLinearMap) ⊗ₜ[ℂ] b t, ?_⟩
  conv_rhs => rw [← sum_coef_tmul b y]
  simp [map_sum]

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ M] [FiniteDimensional ℂ G] in
/-- The clock form of `i ⊗ 1` and `j ⊗ 1` vanishes exactly when `f` lies in `F₀ ⊗ ⨅ k, Y k`, where
`F₀` is the set of `f` with `i f` in the range of `j`, the insertion `(j ⊗ 1) g` is
`δ • (i ⊗ 1) f`, and all other entries are constant along the main path and the branch.
`module: clock-gap-spin.kernel` -/
theorem clockForm_eq_zero_iff (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M) {δ : ℝ} (hδ : 0 < δ) {n m : ℕ}
    (_hn : 1 ≤ n) (Y : Fin m → Submodule ℂ S) (hY : Antitone Y) (f : F ⊗[ℂ] S)
    (u : Fin n → M ⊗[ℂ] S) (g : G ⊗[ℂ] S) (w : ∀ k, ((Y k).subtype.lTensor F).range) :
    clockForm (i.rTensor S) (j.rTensor S) δ f u g (fun k ↦ (w k : F ⊗[ℂ] S)) = 0 ↔
      f ∈ (TensorProduct.mapIncl (j.toLinearMap.range.comap i.toLinearMap) (⨅ k, Y k)).range ∧
        j.rTensor S g = δ • i.rTensor S f ∧ (∀ y, u y = δ • i.rTensor S f) ∧
        ∀ k, (w k : F ⊗[ℂ] S) = δ • f := by
  rw [ClockGap.clockForm_eq_zero_iff (i.rTensor S) (j.rTensor S) hδ f u g w]
  have hX : (∀ k, f ∈ ((Y k).subtype.lTensor F).range) ↔
      f ∈ ((⨅ k, Y k).subtype.lTensor F).range := by
    rw [← (branch Y hY).2, Submodule.mem_iInf]
  rw [hX]
  constructor
  · rintro ⟨hf, hg, hrest⟩
    exact ⟨mem_range_mapIncl i j hδ _ hf hg, hg, hrest⟩
  · rintro ⟨hf, hrest⟩
    exact ⟨range_mapIncl_le _ _ hf, hrest⟩

/-- On vectors orthogonal to all zeros of the clock form of `i ⊗ 1` and `j ⊗ 1`, the form is bounded
below by the gap constant of `clock-gap` for `i` and `j` times the squared norm. The constant does
not depend on `S`. `module: clock-gap-spin.gap` -/
theorem le_clockForm_of_orthogonal (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1) {n m : ℕ} (_hn : 1 ≤ n) (Y : Fin m → Submodule ℂ S) (hY : Antitone Y) {σ : ℝ}
    (hσ : 0 < σ)
    (hi : ∀ f g, ∃ f' g', i f' = j g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i f - j g‖ ^ 2)
    (f : F ⊗[ℂ] S) (u : Fin n → M ⊗[ℂ] S) (g : G ⊗[ℂ] S)
    (w : ∀ k, ((Y k).subtype.lTensor F).range)
    (hx : ∀ f₀ u₀ g₀ (w₀ : ∀ k, ((Y k).subtype.lTensor F).range),
      clockForm (i.rTensor S) (j.rTensor S) δ f₀ u₀ g₀ (fun k ↦ (w₀ k : F ⊗[ℂ] S)) = 0 →
      ⟪f₀, f⟫_ℂ + ∑ y, ⟪u₀ y, u y⟫_ℂ + ⟪g₀, g⟫_ℂ + ∑ k, ⟪(w₀ k : F ⊗[ℂ] S), w k⟫_ℂ = 0) :
    δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + (m : ℝ) + 1) ^ 2) *
        (‖f‖ ^ 2 + ∑ y, ‖u y‖ ^ 2 + ‖g‖ ^ 2 + ∑ k, ‖w k‖ ^ 2) ≤
      clockForm (i.rTensor S) (j.rTensor S) δ f u g (fun k ↦ (w k : F ⊗[ℂ] S)) := by
  have hb := branch (F := F) Y hY
  refine ClockGap.le_clockForm_of_orthogonal (X := fun k ↦ ((Y k).subtype.lTensor F).range)
    (i.rTensor S) (j.rTensor S) hδ hδ' hb.1 hσ (comparison i j σ hi) (fun f' g' hfg ↦ ?_) f u g w hx
  simp only [hb.2]
  exact compatible i j _ f' g' hfg

end CftAnyons.ClockGapSpin
