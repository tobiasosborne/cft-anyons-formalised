/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Reconstruction.EigenvalueCompression
public import CftAnyons.Results.Reconstruction.OrderedEigenbasis
public import CftAnyons.Results.Reconstruction.RefinementGap
public import CftAnyons.Results.Reconstruction.RefinementHeat

/-!
# Refinement inequalities at odd powers

Module `odd-power-refinement`. An odd-power compression inequality compares the bottom
energies at the first power, with the original loss factor replaced by its positive real root.
Realigning the eigenbases gives an isometry that realises this comparison as a first-power
compression inequality. This gives the first-power gap and heat estimates along the chain.
-/

@[expose] public section

open Module
open scoped InnerProduct InnerProductSpace TensorProduct

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- An odd-power compression inequality compares the shifted bottom energies with the
positive real root of the loss factor. `module: odd-power-refinement.step` -/
theorem one_add_bottomEnergy_le_of_pow_compression_le {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (D : K →L[ℂ] K) (hD : IsSelfAdjoint D) (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (W : K →L[ℂ] H) (hW : W† ∘L W = 1) (p : ℕ) (hp : Odd p) (ε : ℝ) (hε : 0 ≤ ε)
    (h : W† ∘L ((1 + B) ^ p) ∘L W ≤ (1 + ε) • (1 + D) ^ p)
    (j : ℕ) (hj : j < finrank ℂ K) :
    1 + bottomEnergy B j ≤ (1 + ε) ^ ((p : ℝ)⁻¹) * (1 + bottomEnergy D j) := by
  have hS : IsSelfAdjoint ((1 + B) ^ p) := ((IsSelfAdjoint.one _).add hB).pow p
  have hT : IsSelfAdjoint ((1 + D) ^ p) := ((IsSelfAdjoint.one _).add hD).pow p
  have hP : IsSelfAdjoint (W† ∘L ((1 + B) ^ p) ∘L W) := hS.adjoint_conj W
  have hR : IsSelfAdjoint ((1 + ε) • (1 + D) ^ p) :=
    ContinuousLinearMap.isSelfAdjoint_real_smul (1 + ε) hT
  have hinj : Function.Injective W :=
    Function.LeftInverse.injective (g := W†) (DFunLike.congr_fun hW)
  have hKH : finrank ℂ K ≤ finrank ℂ H :=
    LinearMap.finrank_le_finrank_of_injective (f := (W : K →ₗ[ℂ] H)) hinj
  have h1 := bottomEnergy_le_bottomEnergy_compression _ hS W hW j hj
  have h2 := bottomEnergy_mono _ _ hP hR h j hj
  have h3 := bottomEnergy_smul_add _ hT (1 + ε) 0 (by linarith) j hj
  simp only [zero_smul, add_zero] at h3
  rw [bottomEnergy_one_add_pow B hB p hp j (hj.trans_le hKH)] at h1
  rw [h3, bottomEnergy_one_add_pow D hD p hp j hj] at h2
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hk : ((1 + ε) ^ ((p : ℝ)⁻¹)) ^ p = 1 + ε :=
    Real.rpow_inv_natCast_pow (by linarith) hp0
  rw [← hp.pow_le_pow, mul_pow, hk]
  exact h1.trans h2

/-- Realigning the ordered eigenbases gives an isometry that satisfies the first-power
compression inequality with the rooted loss factor. `module: odd-power-refinement.first_power` -/
theorem exists_isometry_first_power_of_pow_compression_le {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (D : K →L[ℂ] K) (hD : IsSelfAdjoint D) (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (W : K →L[ℂ] H) (hW : W† ∘L W = 1) (p : ℕ) (hp : Odd p) (ε : ℝ) (hε : 0 ≤ ε)
    (h : W† ∘L ((1 + B) ^ p) ∘L W ≤ (1 + ε) • (1 + D) ^ p) :
    0 ≤ (1 + ε) ^ ((p : ℝ)⁻¹) - 1 ∧
      ∃ W' : K →L[ℂ] H, W'† ∘L W' = 1 ∧
        W'† ∘L (1 + B) ∘L W' ≤ (1 + ((1 + ε) ^ ((p : ℝ)⁻¹) - 1)) • (1 + D) := by
  have hinj : Function.Injective W :=
    Function.LeftInverse.injective (g := W†) (DFunLike.congr_fun hW)
  have hKH : finrank ℂ K ≤ finrank ℂ H :=
    LinearMap.finrank_le_finrank_of_injective (f := (W : K →ₗ[ℂ] H)) hinj
  refine ⟨sub_nonneg.2 (Real.one_le_rpow (by linarith) (by positivity)), ?_⟩
  rw [add_sub_cancel]
  exact exists_isometry_compression_le_of_bottomEnergy_le D hD B hB _ hKH
    fun j hj ↦ one_add_bottomEnergy_le_of_pow_compression_le D hD B hB W hW p hp ε hε h j hj

/-- Realign each step and take the real root of the product bound. -/
private theorem exists_first_power_refinement_chain (L : ℕ) (K F : ℕ → Type*)
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    [∀ k, FiniteDimensional ℂ (F k)]
    (D : ∀ k, K k →L[ℂ] K k) (N : ∀ k, F k →L[ℂ] F k)
    (U : ∀ k, K (k + 1) →L[ℂ] K k ⊗[ℂ] F k) (c ε : ℕ → ℝ) (p : ℕ) (hp : Odd p) (r : ℝ)
    (hD : ∀ k ≤ L, IsSelfAdjoint (D k)) (hN : ∀ k < L, IsSelfAdjoint (N k))
    (hU : ∀ k < L, (U k)† ∘L U k = 1) (hε : ∀ k < L, 0 ≤ ε k)
    (hstep : ∀ k < L,
      (U k)† ∘L ((1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ^ p) ∘L U k ≤
        (1 + ε k) • (1 + D (k + 1)) ^ p)
    (hr0 : 0 < r) (hr : r ^ p * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1) :
    ∃ (U' : ∀ k, K (k + 1) →L[ℂ] K k ⊗[ℂ] F k) (ε' : ℕ → ℝ),
      (∀ k < L, (U' k)† ∘L U' k = 1) ∧ (∀ k < L, 0 ≤ ε' k) ∧
      (∀ k < L, (U' k)† ∘L (1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ∘L U' k ≤
        (1 + ε' k) • (1 + D (k + 1))) ∧ r * ∏ k ∈ Finset.range L, (1 + ε' k) ≤ 1 := by
  have hB : ∀ k < L, IsSelfAdjoint ((D k).rTensor (F k) + c k • (N k).lTensor (K k)) := by
    intro k hk
    refine .add ?_ (ContinuousLinearMap.isSelfAdjoint_real_smul (c k) ?_)
    · rw [ContinuousLinearMap.rTensor_eq_mapL, ContinuousLinearMap.isSelfAdjoint_iff',
        TensorProduct.adjoint_mapL, (hD k hk.le).adjoint_eq, ContinuousLinearMap.adjoint_id]
    · rw [ContinuousLinearMap.lTensor_eq_mapL, ContinuousLinearMap.isSelfAdjoint_iff',
        TensorProduct.adjoint_mapL, (hN k hk).adjoint_eq, ContinuousLinearMap.adjoint_id]
  let ε' (k : ℕ) := (1 + ε k) ^ ((p : ℝ)⁻¹) - 1
  have hex : ∀ k, ∃ W' : K (k + 1) →L[ℂ] K k ⊗[ℂ] F k, k < L →
      W'† ∘L W' = 1 ∧ W'† ∘L (1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ∘L W' ≤
        (1 + ε' k) • (1 + D (k + 1)) := by
    intro k
    by_cases hk : k < L
    · obtain ⟨-, W', hW', hle⟩ := exists_isometry_first_power_of_pow_compression_le
        (D (k + 1)) (hD (k + 1) (Nat.succ_le_of_lt hk)) _ (hB k hk) (U k) (hU k hk)
        p hp (ε k) (hε k hk) (hstep k hk)
      exact ⟨W', fun _ ↦ ⟨hW', hle⟩⟩
    · exact ⟨U k, fun h ↦ absurd h hk⟩
  choose U' hU' using hex
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  refine ⟨U', ε', fun k hk ↦ (hU' k hk).1,
    fun k hk ↦ sub_nonneg.2 (Real.one_le_rpow (by linarith [hε k hk]) (by positivity)),
    fun k hk ↦ (hU' k hk).2, ?_⟩
  simp only [ε', add_sub_cancel]
  have hpos : ∀ k ∈ Finset.range L, 0 ≤ 1 + ε k := fun k hk ↦ by
    linarith [hε k (Finset.mem_range.1 hk)]
  rw [Real.finsetProd_rpow _ _ hpos, ← Real.pow_rpow_inv_natCast hr0.le hp0,
    ← Real.mul_rpow (by positivity) (Finset.prod_nonneg hpos)]
  exact Real.rpow_le_one (mul_nonneg (by positivity) (Finset.prod_nonneg hpos)) hr (by positivity)

/-- Odd-power refinement inequalities give the gap along the chain with the product bound
at the given power. `module: odd-power-refinement.gap_chain` -/
theorem refinement_gap_chain_of_odd_pow (L : ℕ) (K F : ℕ → Type*)
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    [∀ k, FiniteDimensional ℂ (F k)]
    (D : ∀ k, K k →L[ℂ] K k) (Ω : ∀ k, K k) (N : ∀ k, F k →L[ℂ] F k) (ω : ∀ k, F k)
    (U : ∀ k, K (k + 1) →L[ℂ] K k ⊗[ℂ] F k) (c ε : ℕ → ℝ) (p : ℕ) (hp : Odd p)
    (g gstar r : ℝ)
    (hD : ∀ k ≤ L, IsSelfAdjoint (D k)) (hΩ : ∀ k ≤ L, ‖Ω k‖ = 1) (hDΩ : ∀ k ≤ L, D k (Ω k) = 0)
    (hbase : ∀ x, ⟪Ω 0, x⟫_ℂ = 0 → g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D 0 x⟫_ℂ)
    (hN : ∀ k < L, IsSelfAdjoint (N k)) (hω : ∀ k < L, ‖ω k‖ = 1) (hNω : ∀ k < L, N k (ω k) = 0)
    (hN1 : ∀ k < L, ∀ y, ⟪ω k, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N k y⟫_ℂ)
    (hU : ∀ k < L, (U k)† ∘L U k = 1) (hε : ∀ k < L, 0 ≤ ε k)
    (hstep : ∀ k < L,
      (U k)† ∘L ((1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ^ p) ∘L U k ≤
        (1 + ε k) • (1 + D (k + 1)) ^ p)
    (hg : gstar ≤ g) (hc : ∀ k < L, gstar ≤ c k) (hr0 : 0 < r)
    (hr : r ^ p * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1) (hmargin : 1 < r * (1 + gstar)) :
    ∀ k ≤ L, ∀ x, ⟪Ω k, x⟫_ℂ = 0 →
      (r * (1 + gstar) - 1) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D k x⟫_ℂ := by
  obtain ⟨U', ε', hU', hε', hstep', hr'⟩ :=
    exists_first_power_refinement_chain L K F D N U c ε p hp r hD hN hU hε hstep hr0 hr
  exact refinement_gap_chain L K F D Ω N ω U' c ε' g gstar r hD hΩ hDΩ hbase hN hω hNω hN1
    hU' hε' hstep' hg hc hr0 hr' hmargin

/-- Odd-power refinement inequalities bound the heat trace by the product of the heat
traces of the details. `module: odd-power-refinement.heat_chain` -/
theorem refinement_heat_chain_of_odd_pow (L : ℕ) (K F : ℕ → Type*)
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    [∀ k, FiniteDimensional ℂ (F k)]
    (D : ∀ k, K k →L[ℂ] K k) (N : ∀ k, F k →L[ℂ] F k)
    (U : ∀ k, K (k + 1) →L[ℂ] K k ⊗[ℂ] F k) (c ε : ℕ → ℝ) (p : ℕ) (hp : Odd p) (r : ℝ)
    (hD : ∀ k ≤ L, IsSelfAdjoint (D k)) (hD0 : 0 ≤ D 0) (hN : ∀ k < L, 0 ≤ N k)
    (hc : ∀ k < L, 0 ≤ c k) (hU : ∀ k < L, (U k)† ∘L U k = 1) (hε : ∀ k < L, 0 ≤ ε k)
    (hstep : ∀ k < L,
      (U k)† ∘L ((1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ^ p) ∘L U k ≤
        (1 + ε k) • (1 + D (k + 1)) ^ p)
    (hr0 : 0 < r) (hr : r ^ p * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    ∀ k ≤ L,
      (LinearMap.trace ℂ (K k) (NormedSpace.exp (-s • D k) : K k →L[ℂ] K k)).re ≤
        Real.exp s * (Module.finrank ℂ (K 0) : ℝ) *
          ∏ j ∈ Finset.range k, (LinearMap.trace ℂ (F j)
            (NormedSpace.exp (-(r * s * c j) • N j) : F j →L[ℂ] F j)).re := by
  obtain ⟨U', ε', hU', hε', hstep', hr'⟩ :=
    exists_first_power_refinement_chain L K F D N U c ε p hp r hD
      (fun k hk ↦ (hN k hk).isSelfAdjoint) hU hε hstep hr0 hr
  exact refinement_heat_chain L K F D N U' c ε' r hD hD0 hN hc hU' hε' hstep' hr0 hr' s hs

/-- Odd-power refinement inequalities give a heat bound uniform in chain length when the
detail costs grow geometrically and the multiplicities grow at most linearly in the size.
`module: odd-power-refinement.heat_bound` -/
theorem refinement_heat_bound_of_odd_pow (L : ℕ) (K F : ℕ → Type*)
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    [∀ k, FiniteDimensional ℂ (F k)]
    (D : ∀ k, K k →L[ℂ] K k) (N : ∀ k, F k →L[ℂ] F k)
    (U : ∀ k, K (k + 1) →L[ℂ] K k ⊗[ℂ] F k) (c ε : ℕ → ℝ) (p : ℕ) (hp : Odd p) (r : ℝ)
    (hD : ∀ k ≤ L, IsSelfAdjoint (D k)) (hD0 : 0 ≤ D 0) (hN : ∀ k < L, 0 ≤ N k)
    (hU : ∀ k < L, (U k)† ∘L U k = 1) (hε : ∀ k < L, 0 ≤ ε k)
    (hstep : ∀ k < L,
      (U k)† ∘L ((1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ^ p) ∘L U k ≤
        (1 + ε k) • (1 + D (k + 1)) ^ p)
    (hr0 : 0 < r) (hr : r ^ p * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1)
    (n : ℕ → ℝ) (M : ℕ → ℕ) (A C γ β : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hn0 : 1 ≤ n 0) (hn : ∀ k, k + 1 < L → n k ≤ β * n (k + 1))
    (hcn : ∀ k < L, c k = γ * n k) (hM : ∀ k < L, (M k : ℝ) ≤ A * n k + 1)
    (hζ : ∀ k < L, ∀ τ : ℝ, 0 ≤ τ →
      (LinearMap.trace ℂ (F k) (NormedSpace.exp (-τ • N k) : F k →L[ℂ] F k)).re ≤
        (1 + C * Real.exp (-τ)) ^ M k) :
    ∀ k ≤ L, ∀ s : ℝ, 0 < s →
      (LinearMap.trace ℂ (K k) (NormedSpace.exp (-s • D k) : K k →L[ℂ] K k)).re ≤
          Real.exp s * (Module.finrank ℂ (K 0) : ℝ) *
            Real.exp (C * (A + 1) / ((1 - β) * r * γ * s)) ∧
        (s ≤ 1 →
          (LinearMap.trace ℂ (K k) (NormedSpace.exp (-s • D k) : K k →L[ℂ] K k)).re ≤
            Real.exp ((1 + Real.log (Module.finrank ℂ (K 0)) +
              C * (A + 1) / ((1 - β) * r * γ)) / s)) := by
  obtain ⟨U', ε', hU', hε', hstep', hr'⟩ :=
    exists_first_power_refinement_chain L K F D N U c ε p hp r hD
      (fun k hk ↦ (hN k hk).isSelfAdjoint) hU hε hstep hr0 hr
  exact refinement_heat_bound L K F D N U' c ε' r hD hD0 hN hU' hε' hstep' hr0 hr'
    n M A C γ β hA hC hγ hβ0 hβ1 hn0 hn hcn hM hζ

end CftAnyons
