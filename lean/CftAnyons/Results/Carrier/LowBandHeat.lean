/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.EffectiveHeat
public import CftAnyons.Results.Carrier.LowBandCompression
public import CftAnyons.Results.Carrier.SpectralGap

/-!
# Heat and evolution of a perturbed low band

The polar isometry onto the spectral subspace at or below `β` gives heat and evolution bounds in
terms of the perturbation-to-gap ratio and the error of the comparison map.
-/

@[expose] public section

open ContinuousLinearMap Filter NormedSpace
open scoped InnerProductSpace Topology

namespace CftAnyons.LowBand

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {U : K →L[ℂ] H} {A B : H →L[ℂ] H} {β Γ : ℝ}

private theorem threshold_lt (h : LowBand U A B β Γ) : β < Γ - β := by
  linarith [h.nonneg, h.four_mul_lt]

private theorem polarIsometry_reduces (h : LowBand U A B β Γ) :
    let E := spectralSubspaceLE (A + B) β
    let V := polarIsometry U E.starProjection
    V.adjoint ∘L V = 1 ∧ Commute (A + B) (V ∘L V.adjoint) ∧ E ≤ V.range := by
  dsimp only
  obtain ⟨-, hV, hQ⟩ := h.polarIsometry_spec le_rfl h.threshold_lt
  refine ⟨hV, ?_, ?_⟩
  · rw [hQ]
    exact commute_starProjection_spectralSubspaceLE _ h.isSelfAdjoint_add _
  · intro x hx
    rw [← Submodule.range_starProjection (spectralSubspaceLE (A + B) β), ← hQ] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨(polarIsometry U (spectralSubspaceLE (A + B) β).starProjection).adjoint y, rfl⟩

private theorem le_re_inner_polarIsometry (h : LowBand U A B β Γ) :
    let V := polarIsometry U (spectralSubspaceLE (A + B) β).starProjection
    ∀ x ∈ V.rangeᗮ, (Γ - β) * ‖x‖ ^ 2 ≤ (⟪x, (A + B) x⟫_ℂ).re :=
  fun x hx ↦ h.le_re_inner le_rfl h.threshold_lt x
    (Submodule.orthogonal_le h.polarIsometry_reduces.2.2 hx)

private theorem norm_sub_polarIsometry_le (h : LowBand U A B β Γ) (D : K →L[ℂ] H)
    {ζ : ℝ} (hζ : ‖D - U‖ ≤ ζ) :
    ‖D - polarIsometry U (spectralSubspaceLE (A + B) β).starProjection‖ ≤ 4 * β / Γ + ζ := by
  refine (norm_sub_le_norm_sub_add_norm_sub D U _).trans ?_
  rw [norm_sub_rev U, add_comm]
  exact add_le_add (h.norm_polarIsometry_sub_le le_rfl h.threshold_lt) hζ

/-- The heat error is controlled by the gap and the errors of compression and embedding.
`module: low-band-heat.heat_bound` -/
theorem traceNorm_heat_sub_le (h : LowBand U A B β Γ) (κ : ℝ) (hκ : -κ • 1 ≤ U.adjoint ∘L B ∘L U)
    (D : K →L[ℂ] H) (hD : ‖D‖ ≤ 1) (ζ : ℝ) (hζ : ‖D - U‖ ≤ ζ) (t : ℝ) (ht : 0 ≤ t) :
    let K₀ := U.adjoint ∘L B ∘L U
    let ε := 8 * β ^ 2 / Γ
    traceNorm (exp (-t • (A + B)) - D ∘L exp (-t • K₀) ∘L D.adjoint) ≤
      ((Module.finrank ℂ H : ℝ) - Module.finrank ℂ K) * Real.exp (-t * (Γ - β)) +
      (t * ε * Real.exp (t * (κ / 2 + ε)) + 2 * (4 * β / Γ + ζ) * Real.exp (t * κ / 2)) *
        (LinearMap.trace ℂ K (exp (-(t / 2) • K₀) : K →L[ℂ] K)).re :=
  CftAnyons.traceNorm_heat_sub_le _ h.isSelfAdjoint_add _ h.polarIsometry_reduces.1
    h.polarIsometry_reduces.2.1 _ h.le_re_inner_polarIsometry _ (h.isSelfAdjoint.adjoint_conj U)
    _ κ _ (h.norm_compression_sub_le le_rfl h.threshold_lt) hκ D hD
    (h.norm_sub_polarIsometry_le D hζ) t ht

/-- The unitary evolution error grows at most linearly in the elapsed time.
`module: low-band-heat.evolution_bound` -/
theorem norm_evolution_sub_le (h : LowBand U A B β Γ) (D : K →L[ℂ] H) (_hD : ‖D‖ ≤ 1)
    (ζ : ℝ) (hζ : ‖D - U‖ ≤ ζ) (t : ℝ) :
    let K₀ := U.adjoint ∘L B ∘L U
    ‖exp ((-(t : ℂ) * Complex.I) • (A + B)) ∘L D - D ∘L exp ((-(t : ℂ) * Complex.I) • K₀)‖ ≤
      2 * (4 * β / Γ + ζ) + |t| * (8 * β ^ 2 / Γ) :=
  CftAnyons.norm_evolution_sub_le _ h.isSelfAdjoint_add _ h.polarIsometry_reduces.1
    h.polarIsometry_reduces.2.1 _ (h.isSelfAdjoint.adjoint_conj U) _ _
    (h.norm_compression_sub_le le_rfl h.threshold_lt) D (h.norm_sub_polarIsometry_le D hζ) t

/-- Under the trace and gap hypotheses, the heat approximation converges in trace norm at every
positive time. `module: low-band-heat.heat_limit` -/
theorem tendsto_traceNorm_heat_sub
    {K H : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
    [∀ n, FiniteDimensional ℂ (K n)] [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] [∀ n, FiniteDimensional ℂ (H n)]
    {U : ∀ n, K n →L[ℂ] H n} {A B : ∀ n, H n →L[ℂ] H n} {β Γ : ℕ → ℝ}
    (h : ∀ n, LowBand (U n) (A n) (B n) (β n) (Γ n)) (D : ∀ n, K n →L[ℂ] H n) (hD : ∀ n, ‖D n‖ ≤ 1)
    (κ : ℝ) (hκ : ∀ n, -κ • 1 ≤ (U n).adjoint ∘L B n ∘L U n)
    (htr : ∀ s : ℝ, 0 < s → ∃ C, ∀ n,
      (LinearMap.trace ℂ (K n) (exp (-s • ((U n).adjoint ∘L B n ∘L U n)) : K n →L[ℂ] K n)).re ≤ C)
    (hε : Tendsto (fun n ↦ β n ^ 2 / Γ n) atTop (𝓝 0))
    (hη : Tendsto (fun n ↦ β n / Γ n) atTop (𝓝 0))
    (hζ : Tendsto (fun n ↦ ‖D n - U n‖) atTop (𝓝 0))
    (hdim : ∀ t : ℝ, 0 < t → Tendsto
      (fun n ↦ (Module.finrank ℂ (H n) : ℝ) * Real.exp (-t * (Γ n - β n))) atTop (𝓝 0)) :
    ∀ t : ℝ, 0 < t → Tendsto
      (fun n ↦ traceNorm (exp (-t • (A n + B n)) -
        D n ∘L exp (-t • ((U n).adjoint ∘L B n ∘L U n)) ∘L (D n).adjoint)) atTop (𝓝 0) := by
  let V n := polarIsometry (U n) (spectralSubspaceLE (A n + B n) (β n)).starProjection
  let K₀ n := (U n).adjoint ∘L B n ∘L U n
  refine CftAnyons.tendsto_traceNorm_heat_sub (fun n ↦ A n + B n) (fun n ↦ (h n).isSelfAdjoint_add)
    V (fun n ↦ (h n).polarIsometry_reduces.1) (fun n ↦ (h n).polarIsometry_reduces.2.1)
    (fun n ↦ Γ n - β n) (fun n ↦ (h n).le_re_inner_polarIsometry)
    K₀ (fun n ↦ (h n).isSelfAdjoint.adjoint_conj (U n)) D hD κ hκ htr ?_ ?_ hdim
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (h n).norm_compression_sub_le le_rfl
      (h n).threshold_lt) ?_
    simpa only [mul_zero, mul_div_assoc] using hε.const_mul 8
  · refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (h n).norm_sub_polarIsometry_le (D n) le_rfl) ?_
    simpa only [mul_zero, zero_add, mul_div_assoc] using (hη.const_mul 4).add hζ

end CftAnyons.LowBand
