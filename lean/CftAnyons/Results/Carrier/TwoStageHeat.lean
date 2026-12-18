/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.EffectiveHeat
public import CftAnyons.Results.Carrier.TwoStageBand

/-!
# Heat and time evolution of a system with two nested gaps

For `T = C + G + B` with two nested low bands, the isometry `W` of `CftAnyons.exists_twoStageBand`
reduces `T`, and the effective-band estimates of `CftAnyons.Results.Carrier.EffectiveHeat` compare
the heat operator and the unitary evolution of `T` with those of `K₀ = (U₁ U₂)† B (U₁ U₂)` through
any contraction `D` close to `U₁ U₂`.

## Main results

* `CftAnyons.TwoStage.traceNorm_heat_sub_le`: `module: two-stage-heat.heat_bound`.
* `CftAnyons.TwoStage.norm_evolution_sub_le`: `module: two-stage-heat.evolution_bound`.
* `CftAnyons.TwoStage.tendsto_traceNorm_heat_sub`: `module: two-stage-heat.heat_limit`.
-/

@[expose] public section

open ContinuousLinearMap NormedSpace Module Filter
open scoped InnerProduct InnerProductSpace Topology

namespace CftAnyons.TwoStage

variable {K₂ K₁ H : Type*}
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [FiniteDimensional ℂ K₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [FiniteDimensional ℂ K₁]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private theorem isSelfAdjoint_add {U₁ : K₁ →L[ℂ] H} {C G B : H →L[ℂ] H} {β Γ : ℝ}
    (hG : IsSelfAdjoint G) (hB : IsSelfAdjoint B) (h₁ : LowBand U₁ C (G + B) β Γ) :
    IsSelfAdjoint (C + G + B) :=
  add_assoc C G B ▸ h₁.isSelfAdjoint_left.add (hG.add hB)

omit [FiniteDimensional ℂ K₂] [FiniteDimensional ℂ H] in
private theorem norm_sub_le_add {D W U : K₂ →L[ℂ] H} {a ζ : ℝ} (hW : ‖W - U‖ ≤ a)
    (hD : ‖D - U‖ ≤ ζ) : ‖D - W‖ ≤ a + ζ :=
  (norm_sub_le_norm_sub_add_norm_sub D U W).trans <| by
    rw [norm_sub_rev U W, add_comm a]
    exact add_le_add hD hW

/-- For two nested low bands, the heat operator of `T = C + G + B` is close in trace norm to the
heat operator of `K₀ = (U₁ U₂)† B (U₁ U₂)` transported by a contraction `D` close to `U₁ U₂`.
`module: two-stage-heat.heat_bound` -/
theorem traceNorm_heat_sub_le (U₁ : K₁ →L[ℂ] H) (U₂ : K₂ →L[ℂ] K₁) (hU₂ : U₂† ∘L U₂ = 1)
    (C G B : H →L[ℂ] H) (β b Γ γ : ℝ) (hG : IsSelfAdjoint G) (hB : IsSelfAdjoint B)
    (h₁ : LowBand U₁ C (G + B) β Γ) (hG₀ : (U₁† ∘L G ∘L U₁) ∘L (U₂ ∘L U₂†) = 0)
    (hG₁ : γ • (1 - U₂ ∘L U₂†) ≤ U₁† ∘L G ∘L U₁) (hb : ‖B‖ ≤ b)
    (hγ : 4 * (b + 8 * β ^ 2 / Γ) < γ) (κ : ℝ)
    (hκ : -κ • 1 ≤ (U₁ ∘L U₂)† ∘L B ∘L (U₁ ∘L U₂)) (D : K₂ →L[ℂ] H) (hD : ‖D‖ ≤ 1) (ζ : ℝ)
    (hζ : ‖D - U₁ ∘L U₂‖ ≤ ζ) (t : ℝ) (ht : 0 ≤ t) :
    let β' := b + 8 * β ^ 2 / Γ
    let K₀ := (U₁ ∘L U₂)† ∘L B ∘L (U₁ ∘L U₂)
    let ε := 8 * β ^ 2 / Γ + 8 * β' ^ 2 / γ
    let η := 4 * β / Γ + 4 * β' / γ + ζ
    traceNorm (exp (-t • (C + G + B)) - D ∘L exp (-t • K₀) ∘L D†) ≤
      ((finrank ℂ H : ℝ) - finrank ℂ K₂) * Real.exp (-t * min (Γ - β) (γ - β')) +
      (t * ε * Real.exp (t * (κ / 2 + ε)) + 2 * η * Real.exp (t * κ / 2)) *
        (LinearMap.trace ℂ K₂ (exp (-(t / 2) • K₀) : K₂ →L[ℂ] K₂)).re := by
  intro β' K₀ ε η
  obtain ⟨W, hW, hc, hWU, hWT, hlam⟩ :=
    exists_twoStageBand U₁ U₂ hU₂ C G B β b Γ γ hG hB h₁ hG₀ hG₁ hb hγ
  exact _root_.CftAnyons.traceNorm_heat_sub_le (C + G + B) (isSelfAdjoint_add hG hB h₁) W hW hc
    _ hlam K₀ (hB.adjoint_conj _) ε κ η hWT hκ D hD (norm_sub_le_add hWU hζ) t ht

/-- For two nested low bands, the unitary evolution of `T = C + G + B` is close in norm to that of
`K₀ = (U₁ U₂)† B (U₁ U₂)` transported by a map `D` close to `U₁ U₂`. The interface also assumes
that `D` is a contraction, which the proof does not need.
`module: two-stage-heat.evolution_bound` -/
theorem norm_evolution_sub_le (U₁ : K₁ →L[ℂ] H) (U₂ : K₂ →L[ℂ] K₁) (hU₂ : U₂† ∘L U₂ = 1)
    (C G B : H →L[ℂ] H) (β b Γ γ : ℝ) (hG : IsSelfAdjoint G) (hB : IsSelfAdjoint B)
    (h₁ : LowBand U₁ C (G + B) β Γ) (hG₀ : (U₁† ∘L G ∘L U₁) ∘L (U₂ ∘L U₂†) = 0)
    (hG₁ : γ • (1 - U₂ ∘L U₂†) ≤ U₁† ∘L G ∘L U₁) (hb : ‖B‖ ≤ b)
    (hγ : 4 * (b + 8 * β ^ 2 / Γ) < γ) (D : K₂ →L[ℂ] H) (ζ : ℝ)
    (hζ : ‖D - U₁ ∘L U₂‖ ≤ ζ) (t : ℝ) :
    let β' := b + 8 * β ^ 2 / Γ
    let K₀ := (U₁ ∘L U₂)† ∘L B ∘L (U₁ ∘L U₂)
    ‖exp ((-(t : ℂ) * Complex.I) • (C + G + B)) ∘L D - D ∘L exp ((-(t : ℂ) * Complex.I) • K₀)‖ ≤
      2 * (4 * β / Γ + 4 * β' / γ + ζ) + |t| * (8 * β ^ 2 / Γ + 8 * β' ^ 2 / γ) := by
  intro β' K₀
  obtain ⟨W, hW, hc, hWU, hWT, -⟩ :=
    exists_twoStageBand U₁ U₂ hU₂ C G B β b Γ γ hG hB h₁ hG₀ hG₁ hb hγ
  exact _root_.CftAnyons.norm_evolution_sub_le (C + G + B) (isSelfAdjoint_add hG hB h₁) W hW hc
    K₀ (hB.adjoint_conj _) _ _ hWT D (norm_sub_le_add hWU hζ) t

/-- Along a sequence of systems with two nested low bands whose errors vanish, the heat operator
of `T n = C n + G n + B n` converges in trace norm to that of `K₀ n` transported by `D n`.
`module: two-stage-heat.heat_limit` -/
theorem tendsto_traceNorm_heat_sub {K₂ K₁ H : ℕ → Type*} [∀ n, NormedAddCommGroup (K₂ n)]
    [∀ n, InnerProductSpace ℂ (K₂ n)] [∀ n, FiniteDimensional ℂ (K₂ n)]
    [∀ n, NormedAddCommGroup (K₁ n)] [∀ n, InnerProductSpace ℂ (K₁ n)]
    [∀ n, FiniteDimensional ℂ (K₁ n)] [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] [∀ n, FiniteDimensional ℂ (H n)]
    (U₁ : ∀ n, K₁ n →L[ℂ] H n) (U₂ : ∀ n, K₂ n →L[ℂ] K₁ n) (hU₂ : ∀ n, (U₂ n)† ∘L U₂ n = 1)
    (C G B : ∀ n, H n →L[ℂ] H n) (β b Γ γ : ℕ → ℝ) (hG : ∀ n, IsSelfAdjoint (G n))
    (hB : ∀ n, IsSelfAdjoint (B n)) (h₁ : ∀ n, LowBand (U₁ n) (C n) (G n + B n) (β n) (Γ n))
    (hG₀ : ∀ n, ((U₁ n)† ∘L G n ∘L U₁ n) ∘L (U₂ n ∘L (U₂ n)†) = 0)
    (hG₁ : ∀ n, γ n • (1 - U₂ n ∘L (U₂ n)†) ≤ (U₁ n)† ∘L G n ∘L U₁ n) (hb : ∀ n, ‖B n‖ ≤ b n)
    (hγ : ∀ n, 4 * (b n + 8 * β n ^ 2 / Γ n) < γ n) (D : ∀ n, K₂ n →L[ℂ] H n)
    (hD : ∀ n, ‖D n‖ ≤ 1) (κ : ℝ)
    (hκ : ∀ n, -κ • 1 ≤ (U₁ n ∘L U₂ n)† ∘L B n ∘L (U₁ n ∘L U₂ n))
    (htr : ∀ s : ℝ, 0 < s → ∃ M, ∀ n, (LinearMap.trace ℂ (K₂ n)
      (exp (-s • ((U₁ n ∘L U₂ n)† ∘L B n ∘L (U₁ n ∘L U₂ n))) : K₂ n →L[ℂ] K₂ n)).re ≤ M)
    (h₁ε : Tendsto (fun n ↦ β n ^ 2 / Γ n) atTop (𝓝 0))
    (h₁η : Tendsto (fun n ↦ β n / Γ n) atTop (𝓝 0))
    (h₂ε : Tendsto (fun n ↦ (b n + 8 * β n ^ 2 / Γ n) ^ 2 / γ n) atTop (𝓝 0))
    (h₂η : Tendsto (fun n ↦ (b n + 8 * β n ^ 2 / Γ n) / γ n) atTop (𝓝 0))
    (hζ : Tendsto (fun n ↦ ‖D n - U₁ n ∘L U₂ n‖) atTop (𝓝 0))
    (hdim : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (finrank ℂ (H n) : ℝ) *
      Real.exp (-t * min (Γ n - β n) (γ n - (b n + 8 * β n ^ 2 / Γ n)))) atTop (𝓝 0)) :
    ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ traceNorm (exp (-t • (C n + G n + B n)) -
      D n ∘L exp (-t • ((U₁ n ∘L U₂ n)† ∘L B n ∘L (U₁ n ∘L U₂ n))) ∘L (D n)†)) atTop (𝓝 0) := by
  have hex (n : ℕ) := exists_twoStageBand (U₁ n) (U₂ n) (hU₂ n) (C n) (G n) (B n) (β n) (b n)
    (Γ n) (γ n) (hG n) (hB n) (h₁ n) (hG₀ n) (hG₁ n) (hb n) (hγ n)
  dsimp only at hex
  choose W hW hc hWU hWT hlam using hex
  have hε : Tendsto (fun n ↦ 8 * β n ^ 2 / Γ n + 8 * (b n + 8 * β n ^ 2 / Γ n) ^ 2 / γ n) atTop
      (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero, add_zero] using (h₁ε.const_mul 8).add (h₂ε.const_mul 8)
  have hη : Tendsto (fun n ↦ 4 * β n / Γ n + 4 * (b n + 8 * β n ^ 2 / Γ n) / γ n +
      ‖D n - U₁ n ∘L U₂ n‖) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero, add_zero] using
      ((h₁η.const_mul 4).add (h₂η.const_mul 4)).add hζ
  exact _root_.CftAnyons.tendsto_traceNorm_heat_sub (fun n ↦ C n + G n + B n)
    (fun n ↦ isSelfAdjoint_add (hG n) (hB n) (h₁ n)) W hW hc _ hlam _
    (fun n ↦ (hB n).adjoint_conj _) D hD κ hκ htr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hWT hε)
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sub_le_add (hWU n) le_rfl) hη) hdim

end CftAnyons.TwoStage
