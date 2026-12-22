/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The constants of the ring Hamiltonian at a listed puncture

The estimates of the clock selector are used with `n` sites, the weights `n ^ 108` and `n ^ 40`, the
hop amplitude `δ = n⁻²` and a program of norm at most `2 n ^ 6`. All their error terms are then at
most `C / n` and the gap is at least `n ^ 36 / 4`, where `C` and the first admissible `n` depend on
the constant `σ` of the test only. The heat off the low band and the heat of the unused sparse words
are small by the exponential bounds at the end.

## Main results

* `CftAnyons.Selector.exists_ringConstants`: the constants.
* `CftAnyons.Selector.dim_mul_exp_le`: a dimension at most `exp (n ^ 2)` against the gap.
* `CftAnyons.Selector.heat_error_le`: the error of the heat.
* `CftAnyons.Selector.sparse_excess_le`: the heat of the unused sparse words.
-/

@[expose] public section

namespace CftAnyons.Selector

private theorem ring_ratios {a x β Γ γ : ℝ} (ha : 0 < a) (hx : 8 ≤ x) (hax : 201 ≤ a * x)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ 2 * x ^ 6) (hΓ : a * x ^ 102 ≤ Γ) (hγ : 8 * x ^ 38 ≤ γ) :
    let β₁ := 4 * (x ^ 2) ^ 20 + β
    let β₂ := β + 8 * β₁ ^ 2 / Γ
    4 * β₁ < Γ ∧ 4 * β₂ < γ ∧ x ^ 36 / 4 ≤ min (Γ - β₁) (γ - β₂) ∧
      0 ≤ 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ ∧
      8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ ≤ (200 / a + 1) / x ∧
      0 ≤ 4 * β₁ / Γ + 4 * β₂ / γ ∧ 4 * β₁ / Γ + 4 * β₂ / γ ≤ (20 / a + 1) / x := by
  intro β₁ β₂
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hp (k l : ℕ) (hkl : k ≤ l) : x ^ k ≤ x ^ l := pow_le_pow_right₀ hx₁ hkl
  have h36 : 8 * x ^ 36 ≤ x ^ 38 := calc
    _ ≤ x ^ 2 * x ^ 36 := by gcongr; nlinarith
    _ = _ := by ring
  have h7 : 9 * x ^ 13 ≤ x ^ 38 := calc
    _ ≤ x ^ 2 * x ^ 13 := by gcongr; nlinarith
    _ = x ^ 15 := by ring
    _ ≤ _ := hp _ _ (by decide)
  have h0 : 0 < x ^ 36 := by positivity
  have hΓ₀ : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have hγ₀ : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hΓ' : 201 * x ^ 40 ≤ Γ := calc
    _ ≤ (a * x) * x ^ 101 := by gcongr ?_ * ?_; exact hp _ _ (by decide)
    _ = a * x ^ 102 := by ring
    _ ≤ _ := hΓ
  have hβ₁₀ : 0 ≤ β₁ := by dsimp [β₁]; positivity
  have hβ₁ : β₁ ≤ 5 * x ^ 40 := by
    have h₁ : 2 * x ^ 6 ≤ x ^ 7 := by
      calc _ ≤ x * x ^ 6 := by gcongr; linarith
        _ = _ := by ring
    have h₂ : β₁ = 4 * x ^ 40 + β := by dsimp [β₁]; ring
    linarith [hp 7 40 (by decide)]
  have r₁ : 4 * β₁ / Γ ≤ 20 / (a * x) := by
    rw [div_le_div_iff₀ hΓ₀ (by positivity)]
    calc 4 * β₁ * (a * x) ≤ 4 * (5 * x ^ 40) * (a * x) := by gcongr
      _ = 20 * (a * x ^ 41) := by ring
      _ ≤ 20 * (a * x ^ 102) := by gcongr ?_ * (?_ * ?_); exact hp _ _ (by decide)
      _ ≤ _ := by gcongr
  have r₁' : 8 * β₁ ^ 2 / Γ ≤ 200 / (a * x) := by
    rw [div_le_div_iff₀ hΓ₀ (by positivity)]
    calc 8 * β₁ ^ 2 * (a * x) ≤ 8 * (5 * x ^ 40) ^ 2 * (a * x) := by gcongr
      _ = 200 * (a * x ^ 81) := by ring
      _ ≤ 200 * (a * x ^ 102) := by gcongr ?_ * (?_ * ?_); exact hp _ _ (by decide)
      _ ≤ _ := by gcongr
  have hβ₂₀ : 0 ≤ β₂ := by dsimp [β₂]; positivity
  have hβ₂ : β₂ ≤ 3 * x ^ 6 := by
    have h₁ : 200 / (a * x) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h₂ : 1 ≤ x ^ 6 := one_le_pow₀ hx₁
    dsimp only [β₂]
    linarith
  have r₂ : 4 * β₂ / γ ≤ 1 / x := by
    rw [div_le_div_iff₀ hγ₀ hx₀]
    calc 4 * β₂ * x ≤ 4 * (3 * x ^ 6) * x := by gcongr
      _ = 12 * x ^ 7 := by ring
      _ ≤ 1 * γ := by linarith [hp 7 13 (by decide), pow_pos hx₀ 13]
  have r₂' : 8 * β₂ ^ 2 / γ ≤ 1 / x := by
    rw [div_le_div_iff₀ hγ₀ hx₀]
    calc 8 * β₂ ^ 2 * x ≤ 8 * (3 * x ^ 6) ^ 2 * x := by gcongr
      _ = 72 * x ^ 13 := by ring
      _ ≤ 1 * γ := by linarith
  have h6 : x ^ 6 ≤ x ^ 36 := hp _ _ (by decide)
  have h40 : x ^ 38 ≤ x ^ 40 := hp _ _ (by decide)
  refine ⟨by linarith, by linarith, le_min (by linarith) (by linarith), by positivity, ?_,
    by positivity, ?_⟩
  · calc _ ≤ 200 / (a * x) + 1 / x := add_le_add r₁' r₂'
      _ = _ := by field_simp
  · calc _ ≤ 20 / (a * x) + 1 / x := add_le_add r₁ r₂
      _ = _ := by field_simp

private theorem ring_constants {σ x m β : ℝ} (hσ : 0 < σ) (hx : 8 ≤ x)
    (hax : 201 ≤ σ ^ 2 / (32 * (1 + σ) ^ 2) * x) (hm₀ : 0 ≤ m) (hm : m ≤ x)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ 2 * x ^ 6) :
    let δ := (x ^ 2)⁻¹
    let Z := 1 + (x + m) * δ ^ 2
    let b := 2 * (1 - Z⁻¹)
    let Λ := min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * (x + m) ^ 2))
    let β₁ := 4 * (x ^ 2) ^ 20 + β
    let Γ := (x ^ 2) ^ 54 * Λ
    let γ := 16 * (x ^ 2) ^ 20 / (Z * x ^ 2)
    let β₂ := β + 8 * β₁ ^ 2 / Γ
    let μ := (x ^ 2) ^ 20 * ((x ^ 2)⁻¹ - b) - β
    let E := 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ
    let η := 4 * β₁ / Γ + 4 * β₂ / γ + Real.sqrt (2 * (1 - Z ^ (-(1 / 2 : ℝ))))
    let C := 200 / (σ ^ 2 / (32 * (1 + σ) ^ 2)) + 3
    4 * β₁ < Γ ∧ 4 * β₂ < γ ∧ x ^ 36 / 4 ≤ min (min (Γ - β₁) (γ - β₂)) μ ∧
      0 ≤ E ∧ E ≤ C / x ∧ 0 ≤ η ∧ η ≤ C / x := by
  intro δ Z b Λ β₁ Γ γ β₂ μ E η C
  set a := σ ^ 2 / (32 * (1 + σ) ^ 2) with ha_def
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have ha : 0 < a := by rw [ha_def]; positivity
  have ha₁ : a ≤ 1 := by
    rw [ha_def, div_le_one (by positivity)]
    nlinarith
  have hδ : δ ^ 2 = (x ^ 4)⁻¹ := by simp only [δ]; rw [inv_pow, ← pow_mul]
  have hZ₁ : 1 ≤ Z := le_add_of_nonneg_right (by positivity)
  have hZ₃ : Z - 1 ≤ 2 / x ^ 3 := by
    simp only [Z, add_sub_cancel_left, hδ]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (x + m) * x ^ 3 ≤ (x + x) * x ^ 3 := by gcongr
      _ = _ := by ring
  have h512 : 8 * x ^ 2 ≤ x ^ 3 := by
    calc 8 * x ^ 2 ≤ x * x ^ 2 := by gcongr
      _ = _ := by ring
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx₁
  have hZ₂ : Z ≤ 2 := by
    have : 2 / x ^ 3 ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have hZinv : 2 * (1 - Z⁻¹) ≤ 4 / x ^ 3 := by
    have h : 1 - Z⁻¹ ≤ Z - 1 := by
      rw [show 1 - Z⁻¹ = (Z - 1) / Z by field_simp]
      exact div_le_self (by linarith) hZ₁
    calc _ ≤ 2 * (2 / x ^ 3) := by linarith
      _ = _ := by ring
  have hb : b ≤ (x ^ 2)⁻¹ / 2 := by
    refine hZinv.trans ?_
    rw [inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hΛ : a / x ^ 6 ≤ Λ := by
    refine le_min ?_ ?_
    · rw [div_le_one (by positivity)]
      exact ha₁.trans (one_le_pow₀ hx₁)
    · rw [hδ, inv_mul_eq_div, div_div, div_div]
      refine div_le_div_of_nonneg_left (sq_nonneg σ) (by positivity) ?_
      calc _ ≤ x ^ 4 * (8 * (1 + σ) ^ 2 * (x + x) ^ 2) := by gcongr
        _ = _ := by ring
  have hΓ : a * x ^ 102 ≤ Γ := calc
    _ = (x ^ 2) ^ 54 * (a / x ^ 6) := by field_simp
    _ ≤ (x ^ 2) ^ 54 * Λ := by gcongr
  have hγ : 8 * x ^ 38 ≤ γ := calc
    _ = 16 * (x ^ 2) ^ 20 / (2 * x ^ 2) := by field_simp; ring
    _ ≤ 16 * (x ^ 2) ^ 20 / (Z * x ^ 2) := by gcongr
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ring_ratios ha hx hax hβ₀ hβ hΓ hγ
  have hμ : x ^ 36 / 4 ≤ μ := by
    have e : (x ^ 2) ^ 20 * ((x ^ 2)⁻¹ / 2) = x ^ 38 / 2 := by field_simp
    have h₈ : (x ^ 2) ^ 20 * ((x ^ 2)⁻¹ / 2) ≤ (x ^ 2) ^ 20 * ((x ^ 2)⁻¹ - b) := by
      gcongr
      linarith
    have h₉ : 8 * x ^ 36 ≤ x ^ 38 := calc
      _ ≤ x ^ 2 * x ^ 36 := by gcongr; nlinarith
      _ = _ := by ring
    have h₀ : x ^ 6 ≤ x ^ 36 := pow_le_pow_right₀ hx₁ (by decide)
    have : 0 < x ^ 6 := by positivity
    dsimp only [μ]
    linarith
  have hdist : Real.sqrt (2 * (1 - Z ^ (-(1 / 2 : ℝ)))) ≤ 2 / x := by
    rw [Real.sqrt_le_left (by positivity)]
    have hr : Z⁻¹ ≤ Z ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hZ₁ (by norm_num)
    calc _ ≤ 2 * (1 - Z⁻¹) := by gcongr
      _ ≤ 4 / x ^ 3 := hZinv
      _ ≤ 4 / x ^ 2 := by gcongr 4 / ?_; exact pow_le_pow_right₀ hx₁ (by decide)
      _ = (2 / x) ^ 2 := by ring
  refine ⟨h₁, h₂, le_min h₃ hμ, h₄, h₅.trans ?_, add_nonneg h₆ (Real.sqrt_nonneg _), ?_⟩
  · gcongr
    linarith
  · calc η ≤ (20 / a + 1) / x + 2 / x := add_le_add h₇ hdist
      _ = (20 / a + 3) / x := by ring
      _ ≤ (200 / a + 3) / x := by gcongr; norm_num

/-- The constants of the clock selector with `n` sites, a branch of length `n - 1`, the hop
amplitude `n⁻²`, the weights `n ^ 108` and `n ^ 40` and a program of norm at most `2 n ^ 6`: the
errors are at most `C / n` and the gap is at least `n ^ 36 / 4`. The numbers `n₀` and `C` depend
on the constant `σ` of the test only. `module: sector-word-limit.heat` -/
theorem exists_ringConstants {σ : ℝ} (hσ : 0 < σ) :
    ∃ (n₀ : ℕ) (C : ℝ), 8 ≤ n₀ ∧ 0 ≤ C ∧ ∀ (n : ℕ) (β : ℝ), n₀ ≤ n → 0 ≤ β →
      β ≤ 2 * (n : ℝ) ^ 6 →
      let δ := ((n : ℝ) ^ 2)⁻¹
      let Z := 1 + ((n : ℝ) + (n - 1 : ℕ)) * δ ^ 2
      let b := 2 * (1 - Z⁻¹)
      let Λ := min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + (n - 1 : ℕ)) ^ 2))
      let A₁ := ((n : ℝ) ^ 2) ^ 54
      let A₂ := ((n : ℝ) ^ 2) ^ 20
      let β₁ := 4 * A₂ + β
      let Γ := A₁ * Λ
      let γ := 16 * A₂ / (Z * n ^ 2)
      let β₂ := β + 8 * β₁ ^ 2 / Γ
      let μ := A₂ * (((n : ℝ) ^ 2)⁻¹ - b) - β
      let E := 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ
      let η := 4 * β₁ / Γ + 4 * β₂ / γ + Real.sqrt (2 * (1 - Z ^ (-(1 / 2 : ℝ))))
      4 * β₁ < Γ ∧ 4 * β₂ < γ ∧ (n : ℝ) ^ 36 / 4 ≤ min (min (Γ - β₁) (γ - β₂)) μ ∧
        0 ≤ E ∧ E ≤ C / n ∧ 0 ≤ η ∧ η ≤ C / n := by
  have ha : 0 < σ ^ 2 / (32 * (1 + σ) ^ 2) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (201 / (σ ^ 2 / (32 * (1 + σ) ^ 2)))
  refine ⟨max 8 N, 200 / (σ ^ 2 / (32 * (1 + σ) ^ 2)) + 3, le_max_left _ _, by positivity,
    fun n β hn hβ₀ hβ ↦ ?_⟩
  obtain ⟨h8, hNn⟩ := max_le_iff.1 hn
  refine ring_constants hσ (by exact_mod_cast h8) ?_ (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.sub_le n 1) hβ₀ hβ
  rw [mul_comm]
  exact (div_le_iff₀ ha).1 (hN.trans (by exact_mod_cast hNn))

/-- A dimension of at most `exp (x ^ 2)` against the heat above a gap of `x ^ 36 / 4`.
`module: sector-word-limit.heat` -/
theorem dim_mul_exp_le {x t D gap : ℝ} (hx : 8 ≤ x) (ht : 0 < t) (htx : 8 / t ≤ x)
    (hD : D ≤ Real.exp (x ^ 2)) (hgap : x ^ 36 / 4 ≤ gap) : D * Real.exp (-t * gap) ≤ 1 / x := by
  have hx₁ : 1 ≤ x := by linarith
  have ht8 : 8 ≤ t * x := by simpa [mul_comm] using (div_le_iff₀ ht).1 htx
  have h : 2 * x ^ 2 ≤ t * gap := calc
    _ ≤ 2 * x ^ 35 := by gcongr 2 * ?_; exact pow_le_pow_right₀ hx₁ (by decide)
    _ = 8 * x ^ 35 / 4 := by ring
    _ ≤ (t * x) * x ^ 35 / 4 := by gcongr
    _ = t * (x ^ 36 / 4) := by ring
    _ ≤ _ := by gcongr
  calc _ ≤ Real.exp (x ^ 2) * Real.exp (-t * gap) := by gcongr
    _ = Real.exp (x ^ 2 - t * gap) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-x) := Real.exp_le_exp.2 (by nlinarith)
    _ = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / x := one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

/-- The error of the heat of the clock selector, with the errors `E` and `η` and the trace at half
the time. `module: sector-word-limit.heat` -/
theorem heat_error_le {t r x C E η tail trace τ : ℝ} (ht : 0 < t) (hx : 0 < x) (hC : C ≤ x)
    (hE₀ : 0 ≤ E) (hE : E ≤ C / x) (hη₀ : 0 ≤ η) (hη : η ≤ C / x) (htail : tail ≤ 1 / x)
    (htrace : trace ≤ τ) (hτ : 0 ≤ τ) :
    tail + (t * E * Real.exp (t * (r / 2 + E)) + 2 * η * Real.exp (t * r / 2)) * trace ≤
      (1 + C * (t * Real.exp (t * (r / 2 + 1)) + 2 * Real.exp (t * r / 2)) * τ) / x := by
  have hE₁ : E ≤ 1 := hE.trans ((div_le_one hx).2 hC)
  have hCx : 0 ≤ C / x := hE₀.trans hE
  calc _ ≤ 1 / x + (t * E * Real.exp (t * (r / 2 + E)) + 2 * η * Real.exp (t * r / 2)) * τ := by
        gcongr
    _ ≤ 1 / x + (t * (C / x) * Real.exp (t * (r / 2 + 1)) +
        2 * (C / x) * Real.exp (t * r / 2)) * τ := by gcongr
    _ = _ := by ring

/-- The heat of the energy `N = n * R` on the `(R - 1) * d ^ n` sparse words with another offset.
`module: sector-word-limit.heat` -/
theorem sparse_excess_le {n R d : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) (hd : d ^ n ≤ n * R) {t : ℝ}
    (ht : 0 < t) :
    ((R : ℝ) - 1) * d ^ n * Real.exp (-(t / 2) * (n * R : ℕ)) ≤ 48 / (t ^ 3 * (n * R : ℕ)) := by
  have h₁ : (d : ℝ) ^ n ≤ (n * R : ℕ) := by exact_mod_cast hd
  have h₂ : (R : ℝ) - 1 ≤ (n * R : ℕ) := by
    have : (R : ℝ) ≤ (n * R : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left R hn
    linarith
  have hN : (0 : ℝ) < (n * R : ℕ) := by exact_mod_cast Nat.mul_pos hn hR
  generalize ((n * R : ℕ) : ℝ) = N at *
  have hy : (t * N / 2) ^ 3 / 6 ≤ Real.exp (t * N / 2) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (t * N / 2) (by positivity) 3
  calc _ ≤ N * N * Real.exp (-(t / 2) * N) := by gcongr
    _ = N * N / Real.exp (t * N / 2) := by
      rw [show -(t / 2) * N = -(t * N / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    _ ≤ N * N / ((t * N / 2) ^ 3 / 6) := by gcongr
    _ = _ := by field_simp; norm_num

end CftAnyons.Selector
