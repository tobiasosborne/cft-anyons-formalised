/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OperatorTraceEigenbasis
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Mass separation from a small weighted refinement defect

Module `mass-separation`. Let `D` and `D'` be self-adjoint operators on finite-dimensional
spaces, `V` an isometry from the first to the second, and `W_p = (1 + |D|) ^ (-p)` the weight given
by the real functional calculus. If the weighted defect `(D' V - V D) W_p` has norm at most `δ`,
then each eigenvalue `e` of `D` whose eigenvector `V` maps into a `D'`-invariant subspace `S` lies
within `δ * (1 + |e|) ^ p` of an eigenvalue of `D'` on `S`. With a spectral gap above the bottom of
`D'` on `S`, this moves each sector bottom by little, and exact splittings `m * μ` and `n * μ` with
`2 * m ≤ n` then bound `n * |μ|`.

## Main results

* `CftAnyons.norm_apply_eigenvector_le_weighted`: an operator on an eigenvector, by a weighted
  norm.
* `CftAnyons.exists_eigenvalue_abs_sub_le_of_norm_sub_le`: a small residual gives a near eigenvalue.
* `CftAnyons.exists_eigenvalue_abs_sub_le_of_defect`: a small weighted defect gives one.
* `CftAnyons.abs_bottom_sub_le_of_defect`, `CftAnyons.abs_splitting_sub_le_of_defect`: bottoms and
  splittings move by little.
* `CftAnyons.mul_abs_le_of_splittings`, `CftAnyons.mul_abs_mass_le_of_defect`,
  `CftAnyons.mul_abs_mass_le_twentyEight_mul_defect`: the bound on `n * |μ|`.
* `CftAnyons.eq_zero_of_unbounded_mul_abs_le`: a mass bounded along unbounded `n` vanishes.
-/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

/-- An operator `X` on an eigenvector `ξ` of a self-adjoint `D` with eigenvalue `e` is bounded by
the norm of `X` composed with the weight `(1 + |D|) ^ (-p)`, times `(1 + |e|) ^ p`.

`module: mass-separation.weighted` -/
theorem norm_apply_eigenvector_le_weighted {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] (D : K →L[ℂ] K) (hD : IsSelfAdjoint D) (p : ℕ) (X : K →L[ℂ] K')
    (e : ℝ) (ξ : K) (hξ : D ξ = (e : ℂ) • ξ) :
    ‖X ξ‖ ≤ ‖X ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ * (1 + |e|) ^ p * ‖ξ‖ := by
  set W := cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D
  have hW : W ξ = ((((1 + |e|) ^ p)⁻¹ : ℝ) : ℂ) • ξ :=
    ContinuousLinearMap.cfc_real_apply_of_apply_eq_smul _ hD hξ
  have hpos : (0 : ℝ) < (1 + |e|) ^ p := by positivity
  have hX : X ξ = (((1 + |e|) ^ p : ℝ) : ℂ) • (X ∘L W) ξ := by
    rw [ContinuousLinearMap.comp_apply, hW, map_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
  rw [hX, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_comm _ ((1 + |e|) ^ p),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left ((X ∘L W).le_opNorm ξ) hpos.le

/-- If a nonzero vector `ζ` of a subspace `S` invariant under a self-adjoint `D'` satisfies
`‖D' ζ - e ζ‖ ≤ η ‖ζ‖`, then `D'` has an eigenvector in `S` with an eigenvalue within `η` of `e`.

`module: mass-separation.near` -/
theorem exists_eigenvalue_abs_sub_le_of_norm_sub_le {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D' : K' →L[ℂ] K') (hD' : IsSelfAdjoint D')
    (S : Submodule ℂ K') (hS : ∀ ζ ∈ S, D' ζ ∈ S) (e η : ℝ) (ζ : K') (hζS : ζ ∈ S) (hζ : ζ ≠ 0)
    (h : ‖D' ζ - (e : ℂ) • ζ‖ ≤ η * ‖ζ‖) :
    ∃ e' : ℝ, |e' - e| ≤ η ∧ ∃ ζ' ∈ S, ζ' ≠ 0 ∧ D' ζ' = (e' : ℂ) • ζ' := by
  have hζpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hζpos
  let T : S →ₗ[ℂ] S := (D' : K' →ₗ[ℂ] K').restrict hS
  have hT : T.IsSymmetric := hD'.isSymmetric.restrict_invariant hS
  set v := hT.eigenvectorBasis rfl
  set lam := hT.eigenvalues rfl
  by_contra hcon
  push Not at hcon
  have hfar (i) : η ^ 2 < (lam i - e) ^ 2 := by
    rw [← sq_abs (lam i - e)]
    refine pow_lt_pow_left₀ (lt_of_not_ge fun hle ↦ hcon (lam i) hle (v i) (v i).2 ?_ ?_) hη
      two_ne_zero
    · exact fun h0 ↦ v.orthonormal.ne_zero i (Subtype.ext h0)
    · exact congrArg Subtype.val (hT.apply_eigenvectorBasis rfl i)
  let z : S := ⟨ζ, hζS⟩
  have hc (i) : ⟪v i, T z - (e : ℂ) • z⟫_ℂ = ((lam i - e : ℝ) : ℂ) * ⟪v i, z⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, ← hT (v i) z, hT.apply_eigenvectorBasis,
      inner_smul_left]
    simp only [v, lam, RCLike.conj_ofReal, Complex.ofReal_sub]
    change (lam i : ℂ) * _ - _ = _
    ring
  have h1 := v.sum_sq_norm_inner_right z
  have h2 := v.sum_sq_norm_inner_right (T z - (e : ℂ) • z)
  simp only [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h2
  obtain ⟨j, hj⟩ : ∃ j, ⟪v j, z⟫_ℂ ≠ 0 := by
    by_contra hall
    push Not at hall
    simp only [hall, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h1
    exact hζpos.ne' (pow_eq_zero_iff two_ne_zero |>.mp h1.symm)
  have hlt : ∑ i, η ^ 2 * ‖⟪v i, z⟫_ℂ‖ ^ 2 < ∑ i, (lam i - e) ^ 2 * ‖⟪v i, z⟫_ℂ‖ ^ 2 :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hfar i).le (by positivity))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right (hfar j) (pow_pos (norm_pos_iff.mpr hj) 2)⟩
  rw [← Finset.mul_sum, h1, h2] at hlt
  have hsq : ‖D' ζ - (e : ℂ) • ζ‖ ^ 2 ≤ (η * ‖ζ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  change η ^ 2 * ‖ζ‖ ^ 2 < ‖D' ζ - (e : ℂ) • ζ‖ ^ 2 at hlt
  nlinarith

/-- If the weighted defect `(D' V - V D) (1 + |D|) ^ (-p)` has norm at most `δ` and `V` maps an
eigenvector of `D` with eigenvalue `e` into a `D'`-invariant subspace `S`, then `D'` has an
eigenvector in `S` with an eigenvalue within `δ * (1 + |e|) ^ p` of `e`.

`module: mass-separation.step` -/
theorem exists_eigenvalue_abs_sub_le_of_defect {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') (V : K →ₗᵢ[ℂ] K') (p : ℕ) (δ : ℝ)
    (hδ : ‖(D' ∘L V.toContinuousLinearMap - V.toContinuousLinearMap ∘L D) ∘L
      cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ ≤ δ)
    (S : Submodule ℂ K') (hS : ∀ ζ ∈ S, D' ζ ∈ S) (e : ℝ) (ξ : K) (hξ : ξ ≠ 0)
    (he : D ξ = (e : ℂ) • ξ) (hV : V ξ ∈ S) :
    ∃ e' : ℝ, |e' - e| ≤ δ * (1 + |e|) ^ p ∧ ∃ ζ' ∈ S, ζ' ≠ 0 ∧ D' ζ' = (e' : ℂ) • ζ' := by
  set X := D' ∘L V.toContinuousLinearMap - V.toContinuousLinearMap ∘L D
  have hX : X ξ = D' (V ξ) - (e : ℂ) • V ξ := by simp [X, he]
  refine exists_eigenvalue_abs_sub_le_of_norm_sub_le D' hD' S hS e (δ * (1 + |e|) ^ p) (V ξ) hV
    (fun h0 ↦ hξ (V.injective (h0.trans V.map_zero.symm))) ?_
  rw [← hX, V.norm_map]
  exact (norm_apply_eigenvector_le_weighted D hD p X e ξ he).trans (by gcongr)

/-- If every eigenvalue of `D'` on `S` is `b'` or at least `G`, and `e + δ * (1 + |e|) ^ p < G`,
then the bottom `b'` lies within `δ * (1 + |e|) ^ p` of `e`.

`module: mass-separation.bottom` -/
theorem abs_bottom_sub_le_of_defect {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') (V : K →ₗᵢ[ℂ] K') (p : ℕ) (δ : ℝ)
    (hδ : ‖(D' ∘L V.toContinuousLinearMap - V.toContinuousLinearMap ∘L D) ∘L
      cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ ≤ δ)
    (S : Submodule ℂ K') (hS : ∀ ζ ∈ S, D' ζ ∈ S) (e : ℝ) (ξ : K) (hξ : ξ ≠ 0)
    (he : D ξ = (e : ℂ) • ξ) (hV : V ξ ∈ S) (b' G : ℝ)
    (hsep : ∀ e' : ℝ, ∀ ζ ∈ S, ζ ≠ 0 → D' ζ = (e' : ℂ) • ζ → e' = b' ∨ G ≤ e')
    (hG : e + δ * (1 + |e|) ^ p < G) : |b' - e| ≤ δ * (1 + |e|) ^ p := by
  obtain ⟨e', he', ζ', hζ'S, hζ', hD'ζ'⟩ :=
    exists_eigenvalue_abs_sub_le_of_defect D D' hD hD' V p δ hδ S hS e ξ hξ he hV
  rcases hsep e' ζ' hζ'S hζ' hD'ζ' with rfl | hGe
  · exact he'
  · exact absurd ((le_abs_self _).trans he') (by linarith)

/-- The splitting `b'₋ - b'₊` of two fine bottoms differs from the coarse splitting `b₋ - b₊` by at
most `δ * (1 + |b₊|) ^ p + δ * (1 + |b₋|) ^ p`.

`module: mass-separation.difference` -/
theorem abs_splitting_sub_le_of_defect {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') (V : K →ₗᵢ[ℂ] K') (p : ℕ) (δ : ℝ)
    (hδ : ‖(D' ∘L V.toContinuousLinearMap - V.toContinuousLinearMap ∘L D) ∘L
      cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ ≤ δ)
    (Sp Sm : Submodule ℂ K') (hSp : ∀ ζ ∈ Sp, D' ζ ∈ Sp) (hSm : ∀ ζ ∈ Sm, D' ζ ∈ Sm)
    (bp bm bp' bm' : ℝ) (ξp ξm : K) (hξp : ξp ≠ 0) (hξm : ξm ≠ 0)
    (hbp : D ξp = (bp : ℂ) • ξp) (hbm : D ξm = (bm : ℂ) • ξm) (hVp : V ξp ∈ Sp)
    (hVm : V ξm ∈ Sm) (Gp Gm : ℝ)
    (hsepp : ∀ e' : ℝ, ∀ ζ ∈ Sp, ζ ≠ 0 → D' ζ = (e' : ℂ) • ζ → e' = bp' ∨ Gp ≤ e')
    (hsepm : ∀ e' : ℝ, ∀ ζ ∈ Sm, ζ ≠ 0 → D' ζ = (e' : ℂ) • ζ → e' = bm' ∨ Gm ≤ e')
    (hGp : bp + δ * (1 + |bp|) ^ p < Gp) (hGm : bm + δ * (1 + |bm|) ^ p < Gm) :
    |(bm' - bp') - (bm - bp)| ≤ δ * (1 + |bp|) ^ p + δ * (1 + |bm|) ^ p := by
  have hplus := abs_bottom_sub_le_of_defect D D' hD hD' V p δ hδ Sp hSp bp ξp hξp hbp hVp bp' Gp
    hsepp hGp
  have hminus := abs_bottom_sub_le_of_defect D D' hD hD' V p δ hδ Sm hSm bm ξm hξm hbm hVm bm' Gm
    hsepm hGm
  rw [abs_le] at hplus hminus ⊢
  constructor <;> linarith

/-- If the coarse and fine splittings are `m * μ` and `n * μ` with `2 * m ≤ n`, and each fine
bottom lies within `κ` of the coarse one, then `n * |μ| ≤ 4 * κ`.

`module: mass-separation.arithmetic` -/
theorem mul_abs_le_of_splittings (bp bm bp' bm' μ m n κ : ℝ) (hm : bm - bp = m * μ)
    (hn : bm' - bp' = n * μ) (hp : |bp' - bp| ≤ κ) (hm' : |bm' - bm| ≤ κ) (hmn : 2 * m ≤ n) :
    n * |μ| ≤ 4 * κ := by
  have h₁ : |(n - m) * μ| ≤ 2 * κ := by
    have hnm : (n - m) * μ = (bm' - bm) - (bp' - bp) := by linear_combination hm - hn
    rw [hnm]
    rw [abs_le] at hp hm' ⊢
    constructor <;> linarith
  rw [abs_mul] at h₁
  have h₂ : (n - m) * |μ| ≤ |n - m| * |μ| := mul_le_mul_of_nonneg_right (le_abs_self _)
    (abs_nonneg _)
  nlinarith [abs_nonneg μ]

/-- With coarse bottoms bounded by `B` in modulus and the other fine levels at least `G`, where
`B + δ * (1 + B) ^ p < G`, exact splittings `m * μ` and `n * μ` with `2 * m ≤ n` give
`n * |μ| ≤ 4 * (1 + B) ^ p * δ`.

`module: mass-separation.separation` -/
theorem mul_abs_mass_le_of_defect {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') (V : K →ₗᵢ[ℂ] K') (p : ℕ) (δ : ℝ)
    (hδ : ‖(D' ∘L V.toContinuousLinearMap - V.toContinuousLinearMap ∘L D) ∘L
      cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ ≤ δ)
    (Sp Sm : Submodule ℂ K') (hSp : ∀ ζ ∈ Sp, D' ζ ∈ Sp) (hSm : ∀ ζ ∈ Sm, D' ζ ∈ Sm)
    (bp bm bp' bm' : ℝ) (ξp ξm : K) (hξp : ξp ≠ 0) (hξm : ξm ≠ 0)
    (hbp : D ξp = (bp : ℂ) • ξp) (hbm : D ξm = (bm : ℂ) • ξm) (hVp : V ξp ∈ Sp)
    (hVm : V ξm ∈ Sm) (B G : ℝ) (hbpB : |bp| ≤ B) (hbmB : |bm| ≤ B)
    (hG : B + δ * (1 + B) ^ p < G)
    (hsepp : ∀ e' : ℝ, ∀ ζ ∈ Sp, ζ ≠ 0 → D' ζ = (e' : ℂ) • ζ → e' = bp' ∨ G ≤ e')
    (hsepm : ∀ e' : ℝ, ∀ ζ ∈ Sm, ζ ≠ 0 → D' ζ = (e' : ℂ) • ζ → e' = bm' ∨ G ≤ e')
    (μ m n : ℝ) (hm : bm - bp = m * μ) (hn : bm' - bp' = n * μ) (hmn : 2 * m ≤ n) :
    n * |μ| ≤ 4 * (1 + B) ^ p * δ := by
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hle {b : ℝ} (hb : |b| ≤ B) : δ * (1 + |b|) ^ p ≤ δ * (1 + B) ^ p :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p) hδ₀
  have hbot {S : Submodule ℂ K'} (hS : ∀ ζ ∈ S, D' ζ ∈ S) {b b' : ℝ} {ξ : K} (hξ : ξ ≠ 0)
      (hb : D ξ = (b : ℂ) • ξ) (hV : V ξ ∈ S) (hbB : |b| ≤ B)
      (hsep : ∀ e' : ℝ, ∀ ζ ∈ S, ζ ≠ 0 → D' ζ = (e' : ℂ) • ζ → e' = b' ∨ G ≤ e') :
      |b' - b| ≤ δ * (1 + B) ^ p :=
    (abs_bottom_sub_le_of_defect D D' hD hD' V p δ hδ S hS b ξ hξ hb hV b' G hsep
      (by linarith [hle hbB, le_abs_self b])).trans (hle hbB)
  have := mul_abs_le_of_splittings bp bm bp' bm' μ m n _ hm hn
    (hbot hSp hξp hbp hVp hbpB hsepp) (hbot hSm hξm hbm hVm hbmB hsepm) hmn
  linarith

/-- The numbers of PR108.3 (6): at `p = 3`, with `δ ≤ 1 / 2`, coarse bottoms of modulus at most
`9 / 10` and other fine levels at least `28 / 5`, one has `n * |μ| ≤ 28 * δ`.

`module: mass-separation.numbers` -/
theorem mul_abs_mass_le_twentyEight_mul_defect {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') (V : K →ₗᵢ[ℂ] K') (δ : ℝ)
    (hδ : ‖(D' ∘L V.toContinuousLinearMap - V.toContinuousLinearMap ∘L D) ∘L
      cfc (fun x : ℝ ↦ ((1 + |x|) ^ 3)⁻¹) D‖ ≤ δ) (hδ₀ : δ ≤ 1 / 2)
    (Sp Sm : Submodule ℂ K') (hSp : ∀ ζ ∈ Sp, D' ζ ∈ Sp) (hSm : ∀ ζ ∈ Sm, D' ζ ∈ Sm)
    (bp bm bp' bm' : ℝ) (ξp ξm : K) (hξp : ξp ≠ 0) (hξm : ξm ≠ 0)
    (hbp : D ξp = (bp : ℂ) • ξp) (hbm : D ξm = (bm : ℂ) • ξm) (hVp : V ξp ∈ Sp)
    (hVm : V ξm ∈ Sm) (hbp9 : |bp| ≤ 9 / 10) (hbm9 : |bm| ≤ 9 / 10)
    (hsepp : ∀ e' : ℝ, ∀ ζ ∈ Sp, ζ ≠ 0 → D' ζ = (e' : ℂ) • ζ → e' = bp' ∨ 28 / 5 ≤ e')
    (hsepm : ∀ e' : ℝ, ∀ ζ ∈ Sm, ζ ≠ 0 → D' ζ = (e' : ℂ) • ζ → e' = bm' ∨ 28 / 5 ≤ e')
    (μ m n : ℝ) (hm : bm - bp = m * μ) (hn : bm' - bp' = n * μ) (hmn : 2 * m ≤ n) :
    n * |μ| ≤ 28 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have := mul_abs_mass_le_of_defect D D' hD hD' V 3 δ hδ Sp Sm hSp hSm bp bm bp' bm' ξp ξm hξp
    hξm hbp hbm hVp hVm (9 / 10) (28 / 5) hbp9 hbm9 (by norm_num; linarith) hsepp hsepm μ m n hm
    hn hmn
  norm_num at this
  linarith

/-- If `n * |μ| ≤ C` for arbitrarily large `n`, then `μ = 0`.

`module: mass-separation.vanishing` -/
theorem eq_zero_of_unbounded_mul_abs_le (μ C : ℝ) (h : ∀ N : ℝ, ∃ n : ℝ, N ≤ n ∧ n * |μ| ≤ C) :
    μ = 0 := by
  by_contra hμ
  have hpos : 0 < |μ| := abs_pos.mpr hμ
  obtain ⟨n, hn, hnC⟩ := h (C / |μ| + 1)
  have : (C / |μ| + 1) * |μ| ≤ n * |μ| := mul_le_mul_of_nonneg_right hn hpos.le
  rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at this
  linarith

end CftAnyons
