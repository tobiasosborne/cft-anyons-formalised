/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SelectorUnitLimit.Asymptotics
public import CftAnyons.Results.Carrier.SelectorUnitLimit.Instance

/-!
# The unit-only selector assembly converges

`module: selector-unit-limit`. For the unit-only code of `module: unit-clock-code` at the powers
of L14 (2), `A₁ = s⁵⁴`, `A₂ = s²⁰`, `δ = n⁻²`, `Z = 1 + (2n - 1) δ²` and
`s = n + log (2 + dim H_n) + ‖K_n‖`, with any self-adjoint programs `K_n` that have a uniform lower
bound and bounded heat traces, the heat `e^{-t𝖪_n}` of the selector assembly converges in trace
norm to `D_n e^{-tK_n} D_n†` for every `t > 0`.

The proof applies `module: selector-assembly` at each size through
`CftAnyons.UnitClock.traceNorm_heat_sub_le` and lets the error tend to zero with
`CftAnyons.UnitClock.eventually_and_tendsto_bound`.

## Main results

* `CftAnyons.UnitClock.tendsto_traceNorm_heat_sub`: the limit, output `unit_limit`.
-/

@[expose] public section

open ContinuousLinearMap Filter Module Topology

namespace CftAnyons.UnitClock

private theorem traceNorm_nonneg' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (X : H →L[ℂ] H) : 0 ≤ traceNorm X := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg X)).toLinearMap
  exact (Complex.nonneg_iff.mp hpos.trace_nonneg).1

/-- The trace norm of `e^{-t𝖪_n} - D_n e^{-tK_n} D_n†` tends to zero.
`module: selector-unit-limit.unit_limit` -/
theorem tendsto_traceNorm_heat_sub
    (S : ℕ → Type*) [∀ n, NormedAddCommGroup (S n)] [∀ n, InnerProductSpace ℂ (S n)]
    [∀ n, FiniteDimensional ℂ (S n)] (K : ∀ n, S n →L[ℂ] S n)
    (hK : ∀ n, IsSelfAdjoint (K n))
    (c₀ : ℝ) (hc₀ : ∀ n, -c₀ • (1 : S n →L[ℂ] S n) ≤ K n)
    (htr : ∀ t : ℝ, 0 < t → ∃ M, ∀ n, (LinearMap.trace ℂ (S n)
      (NormedSpace.exp (-t • K n) : S n →L[ℂ] S n)).re ≤ M) (t : ℝ) (ht : 0 < t) :
    let W := fun n : ℕ ↦ Fin n → ClockLetter Unit n
    let δ := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹
    let Z := fun n : ℕ ↦ 1 + (2 * n - 1 : ℝ) * δ n ^ 2
    let s := fun n : ℕ ↦
      (n : ℝ) + Real.log (2 + finrank ℂ (PiLp 2 (fun _ : W n ↦ S n))) + ‖K n‖
    let C := fun n : ℕ ↦
      clockSelector (F := fun _ : W n ↦ S n) (M := fun _ : MoveEdge Unit n ↦ S n)
      (δ n) (fun _ ↦ ContinuousLinearMap.id ℂ (S n)) (fun _ ↦ ContinuousLinearMap.id ℂ (S n))
    let G := fun n : ℕ ↦
      markHopping (F := fun _ : W n ↦ S n) (fun _ ↦ 1) (fun _ ↦ ContinuousLinearMap.id ℂ (S n))
    let κ := fun n : ℕ ↦ fun w : W n ↦
      if ∃ (j : Fin n) (k : Fin (n - 1)), k.val + 2 = n ∧ w = clockPathWord () j (.branch k)
      then ((Z n / δ n ^ 2 : ℝ) : ℂ) • K n else 0
    let Kn := fun n : ℕ ↦ s n ^ 54 • C n + s n ^ 20 • (G n - (2 * (1 - (Z n)⁻¹)) • 1) +
      blockDiag (F := fun _ : W n ↦ S n) (κ n)
    let D := fun n : ℕ ↦ ∑ j : Fin n, (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : W n ↦ S n)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single ℂ (fun _ : W n ↦ S n) (clockPathWord () j .idle))
    Tendsto (fun n ↦ traceNorm (NormedSpace.exp (-t • Kn n) -
      D n ∘L NormedSpace.exp (-t • K n) ∘L ContinuousLinearMap.adjoint (D n))) atTop (𝓝 0) := by
  intro W δ Z s C G κ Kn D
  obtain ⟨M, hM⟩ := htr (t / 2) (by positivity)
  have hZ (n : ℕ) : 0 ≤ Z n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Z, δ]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : 0 ≤ (2 * n - 1 : ℝ) := by linarith
      simp only [Z]; positivity
  have hbBk (n : ℕ) : ‖blockDiag (F := fun _ : W n ↦ S n) (κ n)‖ ≤
      (1 + (2 * (n : ℝ) - 1) * (((n : ℝ) ^ 2)⁻¹) ^ 2) / (((n : ℝ) ^ 2)⁻¹) ^ 2 * ‖K n‖ := by
    have h0 : 0 ≤ Z n / δ n ^ 2 := div_nonneg (hZ n) (sq_nonneg _)
    refine norm_blockDiag_le (mul_nonneg h0 (norm_nonneg _)) fun w ↦ ?_
    simp only [κ]
    split_ifs
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
    · rw [norm_zero]; exact mul_nonneg h0 (norm_nonneg _)
  obtain ⟨hev, hlim⟩ := eventually_and_tendsto_bound ht c₀ M
    (fun n ↦ (finrank ℂ (PiLp 2 (fun _ : W n ↦ S n)) : ℝ)) (fun n ↦ ‖K n‖)
    (fun n ↦ ‖blockDiag (F := fun _ : W n ↦ S n) (κ n)‖) (fun _ ↦ Nat.cast_nonneg _)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hbBk
  refine squeeze_zero' (Eventually.of_forall fun n ↦ traceNorm_nonneg' _) ?_ hlim
  filter_upwards [hev, eventually_ge_atTop 2] with n ⟨h4₁, h4₂, hpre⟩ hn
  have hs : 0 < s n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + finrank ℂ (PiLp 2 (fun _ : W n ↦ S n)) by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ finrank ℂ (PiLp 2 (fun _ : W n ↦ S n)))])
    simp only [s]
    linarith [norm_nonneg (K n)]
  have h := traceNorm_heat_sub_le hn (S n) (K n) (hK n) c₀ (hc₀ n) (s n ^ 54) (s n ^ 20)
    (by positivity) (by positivity) t ht.le
  beta_reduce at h4₁ h4₂ hpre ⊢
  have h' := h h4₁ h4₂
  refine h'.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (Real.exp_nonneg _)
  · exact mul_le_mul_of_nonneg_left (hM n) hpre

end CftAnyons.UnitClock
