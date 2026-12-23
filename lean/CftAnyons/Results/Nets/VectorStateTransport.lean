/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.IntertwinerFactorization
public import CftAnyons.ForMathlib.IsometrySchroederBernstein
public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Vector states in two representations of a monoid with involution

If a vector `χ` of a second representation is a limit of images of `η` under intertwiners, then the
function `s ↦ ⟪χ, σ s χ⟫` also comes from a vector of the first representation. Two representations
that embed isometrically into each other are unitarily equivalent. -/

@[expose] public section

namespace CftAnyons

variable {S K L : Type*} [Monoid S] [StarMul S]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The images of a vector under the bounded intertwiners, as an additive group. -/
private def intertwinerOrbit (ρ : S →⋆* (K →L[ℂ] K)) (σ : S →⋆* (L →L[ℂ] L)) (η : K) :
    AddSubgroup L where
  carrier := {y | ∃ C : K →L[ℂ] L, (∀ s, C ∘L ρ s = σ s ∘L C) ∧ C η = y}
  add_mem' := by
    rintro _ _ ⟨C, hC, rfl⟩ ⟨D, hD, rfl⟩
    exact ⟨C + D, fun s ↦ by
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hC, hD], rfl⟩
  zero_mem' := ⟨0, fun s ↦ by simp, rfl⟩
  neg_mem' := by
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨-C, fun s ↦ by
      rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, hC], rfl⟩

/-- A limit of images of `η` under bounded intertwiners is the image of some vector under one
bounded intertwiner. -/
private theorem exists_intertwiner_apply_eq (ρ : S →⋆* (K →L[ℂ] K)) (σ : S →⋆* (L →L[ℂ] L))
    {η : K} {χ : L} (h : χ ∈ closure (intertwinerOrbit ρ σ η : Set L)) :
    ∃ (R : K →L[ℂ] L) (z : K), (∀ s, R ∘L ρ s = σ s ∘L R) ∧ R z = χ := by
  obtain ⟨v, hv, hvm, -, hvn⟩ := controlled_sum_of_mem_closure h (b := fun n ↦ (1 / 4 : ℝ) ^ n)
    fun n ↦ by positivity
  choose C hC hCv using hvm
  have hmem : Memℓp (fun n ↦ ((2 : ℂ) ^ n • C n) η) 2 := by
    refine memℓp_gen ((summable_nat_add_iff 1).mp ?_)
    refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)))
    have h1 := (hvn (n + 1) n.succ_pos).le
    rw [smul_apply, hCv, norm_smul, norm_pow, Complex.norm_two,
      ENNReal.toReal_ofNat, Real.rpow_two]
    calc (2 ^ (n + 1) * ‖v (n + 1)‖) ^ 2 ≤ (2 ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 1)) ^ 2 := by gcongr
      _ = (1 / 4 : ℝ) ^ (n + 1) := by
        rw [← mul_pow, ← pow_mul, mul_comm (n + 1), pow_mul]
        norm_num
  obtain ⟨Q, z, hz, hQ, hcomm⟩ := ContinuousLinearMap.exists_regularizer _ η hmem
  have hQC (n : ℕ) : ‖C n ∘L Q‖ ≤ (1 / 2 : ℝ) ^ n := by
    have h1 := hQ n
    rw [ContinuousLinearMap.smul_comp, norm_smul, norm_pow, Complex.norm_two] at h1
    rwa [one_div, inv_pow, ← one_div, le_div_iff₀' (by positivity)]
  have hR := (Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    hQC).hasSum
  set R := ∑' n, C n ∘L Q
  have hRx (x : K) : HasSum (fun n ↦ C n (Q x)) (R x) :=
    hR.mapL (ContinuousLinearMap.apply ℂ L x)
  have hsmul (s : S) (n : ℕ) : ((2 : ℂ) ^ n • C n) ∘L ρ s = σ s ∘L ((2 : ℂ) ^ n • C n) := by
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hC]
  refine ⟨R, z, fun s ↦ ?_, ?_⟩
  · have hQs := hcomm (ρ s) (σ s) (hsmul s) fun n ↦ by
      simpa only [map_star, ContinuousLinearMap.star_eq_adjoint] using hsmul (star s) n
    ext x
    refine (hRx (ρ s x)).unique (?_ : HasSum _ (σ s (R x)))
    convert (hRx x).mapL (σ s) using 2 with n
    exact (congrArg (C n) (DFunLike.congr_fun hQs x)).trans (DFunLike.congr_fun (hC n s) (Q x))
  · have h1 := (hRx z).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    simp only [hz, hCv] at h1
    exact tendsto_nhds_unique h1 hv

/-- A vector state of one representation is a vector state of another one if its vector is a limit
of images of one vector under bounded intertwiners. `module: vector-state-transport.vector` -/
theorem exists_inner_apply_eq_of_mem_closure (ρ : S →⋆* (K →L[ℂ] K)) (σ : S →⋆* (L →L[ℂ] L))
    {η : K} {χ : L}
    (h : χ ∈ closure {y | ∃ C : K →L[ℂ] L, (∀ s, C ∘L ρ s = σ s ∘L C) ∧ C η = y}) :
    ∃ ξ : K, ∀ s, inner ℂ ξ (ρ s ξ) = inner ℂ χ (σ s χ) := by
  obtain ⟨R, z, hR, rfl⟩ := exists_intertwiner_apply_eq ρ σ h
  obtain ⟨ξ, hξ⟩ := R.exists_inner_apply_eq_of_intertwines z
  exact ⟨ξ, fun s ↦ hξ _ _ (hR s) (by
    simpa only [map_star, ContinuousLinearMap.star_eq_adjoint] using hR (star s))⟩

/-- Two representations that embed isometrically into each other are unitarily equivalent.
`module: vector-state-transport.equivalence` -/
theorem exists_equiv_of_isometries (ρ : S →⋆* (K →L[ℂ] K)) (σ : S →⋆* (L →L[ℂ] L))
    (V : K →ₗᵢ[ℂ] L) (hV : ∀ s x, V (ρ s x) = σ s (V x))
    (V' : L →ₗᵢ[ℂ] K) (hV' : ∀ s y, V' (σ s y) = ρ s (V' y)) :
    ∃ W : K ≃ₗᵢ[ℂ] L, ∀ s x, W (ρ s x) = σ s (W x) := by
  obtain ⟨W, hW⟩ := V.exists_linearIsometryEquiv_intertwining V'
  refine ⟨W, fun s ↦ hW _ _ (hV s) (hV' s) ?_ ?_⟩
  · simpa only [map_star, ContinuousLinearMap.star_eq_adjoint] using hV (star s)
  · simpa only [map_star, ContinuousLinearMap.star_eq_adjoint] using hV' (star s)

end CftAnyons
