/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Results.Limits.GroundVectorLimit

/-! # Ground-state expectations under full output convergence -/

@[expose] public section

open Filter Topology
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- In a heat limit with a simple largest limit eigenvalue, ground-state expectations of families
in full output convergence converge to the limit ground-state expectations, uniformly in the
parameter. `module: ground-correlations.expectation` -/
theorem HeatLimit.eventually_norm_ground_inner_sub_lt (P : HeatLimit l K G 𝓗) (ν : ℝ)
    (hν : P.limitHeat ≤ ν • (1 : 𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗) (hΩ : ‖Ω‖ = 1)
    (hX : P.limitHeat Ω = (ν : ℂ) • Ω)
    (hsimple : ∀ ξ, P.limitHeat ξ = (ν : ℂ) • ξ → ∃ c : ℂ, ξ = c • Ω)
    (ω : ∀ i, K i) (hω : ∀ i, ‖ω i‖ = 1) (μ : ι → ℝ)
    (hμ : ∀ i, P.heat i ≤ μ i • (1 : K i →L[ℂ] K i))
    (hev : ∀ i, P.heat i (ω i) = (μ i : ℂ) • ω i)
    {Θ : Type*} (B : Θ → ∀ i, K i →L[ℂ] K i) (b : Θ → 𝓗 →L[ℂ] 𝓗) (hB : P.FullOutput B b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ, ‖⟪ω i, B θ i (ω i)⟫_ℂ - ⟪Ω, b θ Ω⟫_ℂ‖ < ε := by
  intro ε hε
  obtain ⟨-, -, z, hz, hzlim⟩ := P.tendsto_ground ν hν Ω hΩ hX hsimple ω hω μ hμ hev
  obtain ⟨M₀, hbound, -⟩ := hB.bound
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right M₀ 1)
  have h2M : 0 < 2 * M := mul_pos two_pos hM
  let u (i : ι) := z i • P.emb i (ω i)
  let w := P.limitEmb Ω
  have hu (i : ι) : ‖u i‖ = 1 := by
    change ‖z i • P.emb i (ω i)‖ = 1
    rw [norm_smul, hz, (P.emb i).norm_map, hω, one_mul]
  have hw : ‖w‖ = 1 := by
    change ‖P.limitEmb Ω‖ = 1
    rw [P.limitEmb.norm_map, hΩ]
  have hlim : Tendsto u l (𝓝 w) := hzlim
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually_lt_const
    (div_pos (half_pos hε) h2M), hB.tendsto Ω (ε / 2) (half_pos hε)] with i hi houtput θ
  let j := (P.emb i).toContinuousLinearMap
  let A := j ∘L B θ i ∘L (j†)
  have hj : ‖j‖ ≤ 1 := (P.emb i).norm_toContinuousLinearMap_le
  have hjAdj : ‖(j†)‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map j).trans_le hj
  have hA : ‖A‖ ≤ M := by
    apply A.opNorm_le_bound hM.le
    intro x
    change ‖P.emb i (B θ i ((j†) x))‖ ≤ M * ‖x‖
    rw [(P.emb i).norm_map]
    exact ((B θ i).le_of_opNorm_le ((hbound θ i).trans (le_max_left M₀ 1)) _).trans
      (mul_le_mul_of_nonneg_left (by simpa using (j†).le_of_opNorm_le hjAdj x) hM.le)
  have hstage : ⟪ω i, B θ i (ω i)⟫_ℂ = ⟪u i, A (u i)⟫_ℂ := by
    have hjω : (j†) (P.emb i (ω i)) = ω i :=
      DFunLike.congr_fun (P.emb i).adjoint_comp_self (ω i)
    have hAu : A (u i) = z i • P.emb i (B θ i (ω i)) := by
      change A (z i • P.emb i (ω i)) = _
      rw [map_smul]
      change z i • P.emb i (B θ i ((j†) (P.emb i (ω i)))) = _
      rw [hjω]
    change _ = ⟪z i • P.emb i (ω i), A (u i)⟫_ℂ
    rw [hAu, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hz,
      (P.emb i).inner_map_map]
    simp
  let v := P.limitEmb (b θ Ω)
  have hlimit : ⟪Ω, b θ Ω⟫_ℂ = ⟪w, v⟫_ℂ := (P.limitEmb.inner_map_map _ _).symm
  have hsplit : ⟪u i, A (u i)⟫_ℂ - ⟪w, v⟫_ℂ =
      ⟪u i - w, A (u i)⟫_ℂ + ⟪w, A (u i - w)⟫_ℂ + ⟪w, A w - v⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right, inner_sub_right]
    ring
  have h₁ : ‖⟪u i - w, A (u i)⟫_ℂ‖ ≤ ‖u i - w‖ * M := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa [hu] using A.le_of_opNorm_le hA (u i)
  have h₂ : ‖⟪w, A (u i - w)⟫_ℂ‖ ≤ M * ‖u i - w‖ := by
    simpa [hw] using (norm_inner_le_norm w (A (u i - w))).trans
      (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hA (u i - w)) (norm_nonneg w))
  have h₃ : ‖⟪w, A w - v⟫_ℂ‖ ≤ ‖A w - v‖ := by
    simpa [hw] using norm_inner_le_norm w (A w - v)
  rw [hstage, hlimit, hsplit]
  calc
    _ ≤ (‖⟪u i - w, A (u i)⟫_ℂ‖ + ‖⟪w, A (u i - w)⟫_ℂ‖) + ‖⟪w, A w - v⟫_ℂ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖u i - w‖ * M + M * ‖u i - w‖) + ‖A w - v‖ := add_le_add (add_le_add h₁ h₂) h₃
    _ = 2 * M * ‖u i - w‖ + ‖A w - v‖ := by ring
    _ < ε / 2 + ε / 2 := add_lt_add ((lt_div_iff₀' h2M).mp hi) (houtput θ)
    _ = ε := add_halves ε

end CftAnyons
