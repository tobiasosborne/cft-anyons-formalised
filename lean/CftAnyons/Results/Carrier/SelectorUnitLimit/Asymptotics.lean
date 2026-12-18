/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The constants of the unit-only selector assembly

At the powers `A₁ = s⁵⁴` and `A₂ = s²⁰` of L14 (2), with `δ = n⁻²`, `Z = 1 + (2n - 1) δ²` and
`s = n + log (2 + d) + k`, the constants of `module: selector-assembly` satisfy the gap conditions
for all large `n`, and the error of the heat bound tends to zero.

This is a part of `module: selector-unit-limit`, steps ⟨1⟩3 to ⟨1⟩16.
-/

@[expose] public section

open Filter Topology

namespace CftAnyons.UnitClock

/-- Step ⟨1⟩3: `1 ≤ Z ≤ 2`, the shift `b = 2 (1 - Z⁻¹)` is at most `n⁻² / 2`, and the program
blocks have norm at most `2 s⁵`. -/
private theorem Z_bounds {n s k bB : ℝ} (hn : 8 ≤ n) (hns : n ≤ s) (hks : k ≤ s) (hk : 0 ≤ k)
    (hbBk : bB ≤ (1 + (2 * n - 1) * ((n ^ 2)⁻¹) ^ 2) / ((n ^ 2)⁻¹) ^ 2 * k) :
    1 ≤ 1 + (2 * n - 1) * ((n ^ 2)⁻¹) ^ 2 ∧ 1 + (2 * n - 1) * ((n ^ 2)⁻¹) ^ 2 ≤ 2 ∧
      2 * (1 - (1 + (2 * n - 1) * ((n ^ 2)⁻¹) ^ 2)⁻¹) ≤ (n ^ 2)⁻¹ / 2 ∧ bB ≤ 2 * s ^ 5 ∧
      (2 * n - 1) * ((n ^ 2)⁻¹) ^ 2 ≤ (n ^ 2)⁻¹ / 4 := by
  set Z := 1 + (2 * n - 1) * ((n ^ 2)⁻¹) ^ 2 with hZd
  have hn0 : 0 < n := by linarith
  have hδ : ((n ^ 2)⁻¹ : ℝ) ^ 2 = (n ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hZ1 : Z - 1 = (2 * n - 1) / n ^ 4 := by rw [hZd, hδ]; ring
  have hZ1' : Z - 1 ≤ (n ^ 2)⁻¹ / 4 := by
    rw [hZ1, inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hn0 2, pow_pos hn0 3]
  have hZ0 : 0 ≤ Z - 1 := by rw [hZ1]; apply div_nonneg <;> nlinarith
  have hZge : 1 ≤ Z := by linarith
  have hZle : Z ≤ 2 := by
    have : (n ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  refine ⟨hZge, hZle, ?_, ?_, by linarith⟩
  · have : 1 - Z⁻¹ = (Z - 1) / Z := by field_simp
    rw [this]
    calc 2 * ((Z - 1) / Z) ≤ 2 * (Z - 1) := by
          gcongr; exact div_le_self hZ0 hZge
      _ ≤ (n ^ 2)⁻¹ / 2 := by linarith
  · calc bB ≤ Z / (n ^ 4)⁻¹ * k := by rw [← hδ]; exact hbBk
      _ = Z * n ^ 4 * k := by rw [div_inv_eq_mul]
      _ ≤ 2 * s ^ 4 * s := by gcongr
      _ = 2 * s ^ 5 := by ring

/-- Step ⟨1⟩4: the first gap is at least `s⁴⁸ / 144`. -/
private theorem gap_bound {n s : ℝ} (hn : 8 ≤ n) (hns : n ≤ s) :
    s ^ 48 / 144 ≤ s ^ 54 * min 1 (((n ^ 2)⁻¹) ^ 2 * Real.sqrt 2 ^ 2 /
      (8 * (1 + Real.sqrt 2) ^ 2 * (2 * n - 1) ^ 2)) := by
  have hn0 : 0 < n := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hδ : ((n ^ 2)⁻¹ : ℝ) ^ 2 = (n ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hsq : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2 : (0 : ℝ) < 2 * n - 1 := by linarith
  have hΛ : 1 / (144 * s ^ 6) ≤ min 1 (((n ^ 2)⁻¹) ^ 2 * Real.sqrt 2 ^ 2 /
      (8 * (1 + Real.sqrt 2) ^ 2 * (2 * n - 1) ^ 2)) := by
    refine le_min ?_ ?_
    · rw [div_le_one (by positivity)]
      nlinarith [one_le_pow₀ (n := 6) hs1]
    · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hδ]
      have hden : n ^ 4 * (8 * (1 + Real.sqrt 2) ^ 2 * (2 * n - 1) ^ 2) ≤ 288 * s ^ 6 := by
        calc n ^ 4 * (8 * (1 + Real.sqrt 2) ^ 2 * (2 * n - 1) ^ 2)
            ≤ n ^ 4 * (8 * 3 ^ 2 * (2 * n) ^ 2) := by gcongr <;> linarith
          _ = 288 * n ^ 6 := by ring
          _ ≤ 288 * s ^ 6 := by gcongr
      calc 1 / (144 * s ^ 6) = 2 / (288 * s ^ 6) := by field_simp; norm_num
        _ ≤ 2 / (n ^ 4 * (8 * (1 + Real.sqrt 2) ^ 2 * (2 * n - 1) ^ 2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        _ = (n ^ 4)⁻¹ * 2 / (8 * (1 + Real.sqrt 2) ^ 2 * (2 * n - 1) ^ 2) := by
          field_simp
  calc s ^ 48 / 144 = s ^ 54 * (1 / (144 * s ^ 6)) := by field_simp
    _ ≤ _ := by gcongr

/-- Steps ⟨1⟩5 to ⟨1⟩11: the couplings are small against the gaps. -/
private theorem ratio_bounds {s bB Γ γ : ℝ} (hs : 100000 ≤ s) (hbB : 0 ≤ bB)
    (hBs : bB ≤ 2 * s ^ 5) (hΓ : s ^ 48 / 144 ≤ Γ) (hγ : 8 * s ^ 18 ≤ γ) :
    let β₁ := 4 * s ^ 20 + bB
    let β₂ := bB + 8 * β₁ ^ 2 / Γ
    4 * β₁ < Γ ∧ 4 * β₂ < γ ∧
      0 ≤ 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ ∧ 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ ≤ 10 ^ 10 / s ∧
      0 ≤ 4 * β₁ / Γ + 4 * β₂ / γ ∧ 4 * β₁ / Γ + 4 * β₂ / γ ≤ 10 ^ 5 / s := by
  intro β₁ β₂
  have hβ₂d : β₂ = bB + 8 * β₁ ^ 2 / Γ := rfl
  have hβ₁d : β₁ = 4 * s ^ 20 + bB := rfl
  clear_value β₂ β₁
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hΓ0 : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hβ₁0 : 0 ≤ β₁ := by rw [hβ₁d]; positivity
  have hβ₁ : β₁ ≤ 6 * s ^ 20 := by
    have : s ^ 5 ≤ s ^ 20 := pow_le_pow_right₀ hs1 (by norm_num)
    rw [hβ₁d]; linarith
  have hr₁ : β₁ / Γ ≤ 864 / s := by
    calc β₁ / Γ ≤ 6 * s ^ 20 / (s ^ 48 / 144) :=
          div_le_div₀ (by positivity) hβ₁ (by positivity) hΓ
      _ = 864 / s ^ 28 := by field_simp; ring
      _ ≤ 864 / s :=
          div_le_div_of_nonneg_left (by norm_num) hs0 (le_self_pow₀ hs1 (by norm_num))
  have hr₁' : β₁ ^ 2 / Γ ≤ 5184 / s := by
    calc β₁ ^ 2 / Γ ≤ (6 * s ^ 20) ^ 2 / (s ^ 48 / 144) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ hβ₁0 hβ₁ 2) (by positivity) hΓ
      _ = 5184 / s ^ 8 := by field_simp; ring
      _ ≤ 5184 / s :=
          div_le_div_of_nonneg_left (by norm_num) hs0 (le_self_pow₀ hs1 (by norm_num))
  have hβ₂0 : 0 ≤ β₂ := by rw [hβ₂d]; positivity
  have hβ₂ : β₂ ≤ 41474 * s ^ 5 := by
    have h1 : 5184 / s ≤ 5184 := div_le_self (by norm_num) hs1
    have h2 : (1 : ℝ) ≤ s ^ 5 := one_le_pow₀ hs1
    have h3 : 8 * β₁ ^ 2 / Γ = 8 * (β₁ ^ 2 / Γ) := by ring
    rw [hβ₂d, h3]; linarith
  have hr₂ : β₂ / γ ≤ 5185 / s := by
    calc β₂ / γ ≤ 41474 * s ^ 5 / (8 * s ^ 18) :=
          div_le_div₀ (by positivity) hβ₂ (by positivity) hγ
      _ = 41474 / 8 / s ^ 13 := by field_simp
      _ ≤ 41474 / 8 / s :=
          div_le_div_of_nonneg_left (by norm_num) hs0 (le_self_pow₀ hs1 (by norm_num))
      _ ≤ 5185 / s := by gcongr; norm_num
  have hr₂' : β₂ ^ 2 / γ ≤ 300000000 / s := by
    calc β₂ ^ 2 / γ ≤ (41474 * s ^ 5) ^ 2 / (8 * s ^ 18) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ hβ₂0 hβ₂ 2) (by positivity) hγ
      _ = 41474 ^ 2 / 8 / s ^ 8 := by field_simp
      _ ≤ 41474 ^ 2 / 8 / s :=
          div_le_div_of_nonneg_left (by norm_num) hs0 (le_self_pow₀ hs1 (by norm_num))
      _ ≤ 300000000 / s := by gcongr; norm_num
  have hq : 864 / s ≤ 1 / 100 := by rw [div_le_div_iff₀ hs0 (by norm_num)]; linarith
  have hq' : 5185 / s ≤ 1 / 10 := by rw [div_le_div_iff₀ hs0 (by norm_num)]; linarith
  have h4₁ : 4 * β₁ < Γ := by
    have := (div_le_iff₀ hΓ0).mp (hr₁.trans hq); linarith
  have h4₂ : 4 * β₂ < γ := by
    have := (div_le_iff₀ hγ0).mp (hr₂.trans hq'); linarith
  refine ⟨h4₁, h4₂, by positivity, ?_, by positivity, ?_⟩
  · calc 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ = 8 * (β₁ ^ 2 / Γ) + 8 * (β₂ ^ 2 / γ) := by ring
      _ ≤ 8 * (5184 / s) + 8 * (300000000 / s) := by gcongr
      _ ≤ 10 ^ 10 / s := by
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]; gcongr; norm_num
  · calc 4 * β₁ / Γ + 4 * β₂ / γ = 4 * (β₁ / Γ) + 4 * (β₂ / γ) := by ring
      _ ≤ 4 * (864 / s) + 4 * (5185 / s) := by gcongr
      _ ≤ 10 ^ 5 / s := by
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]; gcongr; norm_num

/-- Steps ⟨1⟩14 and ⟨1⟩15: the high-energy term is at most `e^{-s}`. -/
private theorem exp_bound {s d t Γ γ β₁ β₂ μ : ℝ} (hs : 100000 ≤ s) (hds : d ≤ Real.exp s)
    (ht : 0 < t) (hts : 8 ≤ t * s) (hΓ : s ^ 48 / 144 ≤ Γ)
    (hγ : 8 * s ^ 18 ≤ γ) (h4₁ : 4 * β₁ < Γ) (h4₂ : 4 * β₂ < γ) (hμ : s ^ 18 / 4 ≤ μ) :
    d * Real.exp (-t * min (min (Γ - β₁) (γ - β₂)) μ) ≤ Real.exp (-s) := by
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have h18 := pow_pos hs0 18
  have hlam : s ^ 18 / 4 ≤ min (min (Γ - β₁) (γ - β₂)) μ := by
    have h48 : s ^ 18 / 4 ≤ 3 * (s ^ 48 / 144) / 4 := by
      have h30 : (48 : ℝ) ≤ s ^ 30 := by
        nlinarith [le_self_pow₀ hs1 (show 30 ≠ 0 by norm_num)]
      rw [show 3 * (s ^ 48 / 144) / 4 = s ^ 18 * s ^ 30 / 192 by ring,
        div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    refine le_min (le_min ?_ ?_) hμ
    · linarith
    · linarith
  have hts' : 2 * s ≤ t * (s ^ 18 / 4) := by
    have h17 : s ≤ s ^ 17 := le_self_pow₀ hs1 (by norm_num)
    have : 8 * s ≤ t * s * s ^ 17 := by
      calc 8 * s ≤ t * s * s := by gcongr
        _ ≤ t * s * s ^ 17 := by gcongr
    have e : t * (s ^ 18 / 4) = t * s * s ^ 17 / 4 := by ring
    rw [e]; linarith
  calc d * Real.exp (-t * min (min (Γ - β₁) (γ - β₂)) μ)
      ≤ Real.exp s * Real.exp (-t * (s ^ 18 / 4)) := by
        have := mul_le_mul_of_nonneg_left hlam ht.le
        exact mul_le_mul hds (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
          (Real.exp_nonneg _)
    _ = Real.exp (s - t * (s ^ 18 / 4)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-s) := by gcongr; linarith

/-- The bounds of steps ⟨1⟩3 to ⟨1⟩15 at one large `n`. -/
private theorem bounds_of_large {n s k d bB t : ℝ} (hn : 8 ≤ n) (hns : n ≤ s) (hks : k ≤ s)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hds : d ≤ Real.exp s) (hbB : 0 ≤ bB)
    (hbBk : bB ≤ (1 + (2 * n - 1) * ((n ^ 2)⁻¹) ^ 2) / ((n ^ 2)⁻¹) ^ 2 * k)
    (hs : 100000 ≤ s) (ht : 0 < t) (hts : 8 ≤ t * s) :
    let Z := 1 + (2 * n - 1) * ((n ^ 2)⁻¹) ^ 2
    let Λ := min 1 (((n ^ 2)⁻¹) ^ 2 * Real.sqrt 2 ^ 2 /
      (8 * (1 + Real.sqrt 2) ^ 2 * (2 * n - 1) ^ 2))
    let β₁ := 4 * s ^ 20 + bB
    let Γ := s ^ 54 * Λ
    let γ := 16 * s ^ 20 / (Z * n ^ 2)
    let β₂ := bB + 8 * β₁ ^ 2 / Γ
    let μ := s ^ 20 * ((n ^ 2)⁻¹ - 2 * (1 - Z⁻¹)) - bB
    4 * β₁ < Γ ∧ 4 * β₂ < γ ∧
      0 ≤ 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ ∧ 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ ≤ 10 ^ 10 / s ∧
      0 ≤ 4 * β₁ / Γ + 4 * β₂ / γ ∧ 4 * β₁ / Γ + 4 * β₂ / γ ≤ 10 ^ 5 / s ∧
      0 ≤ d * Real.exp (-t * min (min (Γ - β₁) (γ - β₂)) μ) ∧
      d * Real.exp (-t * min (min (Γ - β₁) (γ - β₂)) μ) ≤ Real.exp (-s) := by
  intro Z Λ β₁ Γ γ β₂ μ
  obtain ⟨hZge, hZle, hb, hBs, -⟩ := Z_bounds hn hns hks hk hbBk
  have hΓ : s ^ 48 / 144 ≤ Γ := gap_bound hn hns
  have hn0 : 0 < n := by linarith
  have hs0 : 0 < s := by linarith
  have hγ : 8 * s ^ 18 ≤ γ := by
    calc 8 * s ^ 18 = 16 * s ^ 20 / (2 * s ^ 2) := by field_simp; ring
      _ ≤ 16 * s ^ 20 / (Z * n ^ 2) := by gcongr
  obtain ⟨h4₁, h4₂, hε0, hε, hη0, hη⟩ := ratio_bounds hs hbB hBs hΓ hγ
  have hμ : s ^ 18 / 4 ≤ μ := by
    have hs1 : 1 ≤ s := by linarith
    have hn2 : (s ^ 2)⁻¹ ≤ (n ^ 2)⁻¹ := by gcongr
    have h13 : 8 * s ^ 5 ≤ s ^ 18 := by
      have : (8 : ℝ) ≤ s ^ 13 := by nlinarith [le_self_pow₀ hs1 (show 13 ≠ 0 by norm_num)]
      calc 8 * s ^ 5 ≤ s ^ 13 * s ^ 5 := by gcongr
        _ = s ^ 18 := by ring
    calc s ^ 18 / 4 ≤ s ^ 20 * ((s ^ 2)⁻¹ / 2) - 2 * s ^ 5 := by
          rw [show s ^ 20 * ((s ^ 2)⁻¹ / 2) = s ^ 18 / 2 by field_simp]; linarith
      _ ≤ s ^ 20 * ((n ^ 2)⁻¹ / 2) - bB := by gcongr
      _ ≤ s ^ 20 * ((n ^ 2)⁻¹ - 2 * (1 - Z⁻¹)) - bB := by gcongr; linarith
  exact ⟨h4₁, h4₂, hε0, hε, hη0, hη, by positivity,
    exp_bound hs hds ht hts hΓ hγ h4₁ h4₂ hμ⟩

/-- Step ⟨1⟩12: the distance term `√(2 (1 - Z^{-1/2}))` tends to zero. -/
private theorem tendsto_sqrt_distance :
    Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (1 - (1 + (2 * (n : ℝ) - 1) * (((n : ℝ) ^ 2)⁻¹) ^ 2) ^
      (-(1 / 2 : ℝ))))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) - 1) * (((n : ℝ) ^ 2)⁻¹) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ tendsto_inv_atTop_nhds_zero_nat
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact mul_nonneg (by linarith) (by positivity)
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 : ℝ)] with n hn
      have h := (Z_bounds (s := n) (k := 0) (bB := 0) hn le_rfl (by linarith) le_rfl
        (by simp)).2.2.2.2
      refine h.trans ?_
      rw [← one_div, ← one_div, div_div]
      exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hZ := h0.const_add 1
  rw [add_zero] at hZ
  have := (((hZ.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl one_ne_zero)).const_sub 1).const_mul 2).sqrt
  simpa using this

/-- Steps ⟨1⟩3 to ⟨1⟩15 for all large `n`. -/
private theorem eventually_bounds {t : ℝ} (ht : 0 < t) (d k bB : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hk : ∀ n, 0 ≤ k n) (hbB : ∀ n, 0 ≤ bB n)
    (hbBk : ∀ n : ℕ, bB n ≤ (1 + (2 * (n : ℝ) - 1) * (((n : ℝ) ^ 2)⁻¹) ^ 2) /
      (((n : ℝ) ^ 2)⁻¹) ^ 2 * k n) :
    let s := fun n : ℕ ↦ (n : ℝ) + Real.log (2 + d n) + k n
    let Z := fun n : ℕ ↦ 1 + (2 * (n : ℝ) - 1) * (((n : ℝ) ^ 2)⁻¹) ^ 2
    let Λ := fun n : ℕ ↦ min 1 ((((n : ℝ) ^ 2)⁻¹) ^ 2 * Real.sqrt 2 ^ 2 /
      (8 * (1 + Real.sqrt 2) ^ 2 * (2 * (n : ℝ) - 1) ^ 2))
    let β₁ := fun n : ℕ ↦ 4 * s n ^ 20 + bB n
    let Γ := fun n : ℕ ↦ s n ^ 54 * Λ n
    let γ := fun n : ℕ ↦ 16 * s n ^ 20 / (Z n * (n : ℝ) ^ 2)
    let β₂ := fun n : ℕ ↦ bB n + 8 * β₁ n ^ 2 / Γ n
    let μ := fun n : ℕ ↦ s n ^ 20 * (((n : ℝ) ^ 2)⁻¹ - 2 * (1 - (Z n)⁻¹)) - bB n
    Tendsto s atTop atTop ∧ ∀ᶠ n : ℕ in atTop, 4 * β₁ n < Γ n ∧ 4 * β₂ n < γ n ∧
      0 ≤ 8 * β₁ n ^ 2 / Γ n + 8 * β₂ n ^ 2 / γ n ∧
      8 * β₁ n ^ 2 / Γ n + 8 * β₂ n ^ 2 / γ n ≤ 10 ^ 10 / s n ∧
      0 ≤ 4 * β₁ n / Γ n + 4 * β₂ n / γ n ∧ 4 * β₁ n / Γ n + 4 * β₂ n / γ n ≤ 10 ^ 5 / s n ∧
      0 ≤ d n * Real.exp (-t * min (min (Γ n - β₁ n) (γ n - β₂ n)) (μ n)) ∧
      d n * Real.exp (-t * min (min (Γ n - β₁ n) (γ n - β₂ n)) (μ n)) ≤ Real.exp (-s n) := by
  intro s Z Λ β₁ Γ γ β₂ μ
  have hlog (n : ℕ) : 0 ≤ Real.log (2 + d n) :=
    Real.log_nonneg (by linarith [hd n])
  have hns (n : ℕ) : (n : ℝ) ≤ s n := by
    simp only [s]; linarith [hlog n, hk n]
  have hks (n : ℕ) : k n ≤ s n := by
    simp only [s]; linarith [hlog n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hds (n : ℕ) : d n ≤ Real.exp (s n) := by
    calc d n ≤ 2 + d n := by linarith
      _ = Real.exp (Real.log (2 + d n)) := (Real.exp_log (by linarith [hd n])).symm
      _ ≤ Real.exp (s n) := by
        gcongr; simp only [s]; linarith [hk n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨tendsto_atTop_mono hns tendsto_natCast_atTop_atTop, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (max 8 100000) (8 / t))]
    with n hn
  have h8 : (8 : ℝ) ≤ n := le_trans (by simp) hn
  have h5 : (100000 : ℝ) ≤ n := le_trans (by simp) hn
  have ht8 : 8 / t ≤ n := le_trans (le_max_right _ _) hn
  have hts : 8 ≤ t * s n := by
    rw [div_le_iff₀ ht] at ht8; nlinarith [hns n]
  exact bounds_of_large h8 (hns n) (hks n) (hk n) (hd n) (hds n) (hbB n) (hbBk n)
    (h5.trans (hns n)) ht hts

/-- `module: selector-unit-limit`, steps ⟨1⟩11 to ⟨1⟩16: at the powers `A₁ = s⁵⁴` and `A₂ = s²⁰`,
the gap conditions of `module: selector-assembly` hold for all large `n`, the prefactor of the
trace term is eventually nonnegative, and the error of the heat bound tends to zero, for any
dimensions `d`, program norms `k`, block norms `bB ≤ (Z / δ²) k` and trace bound `M`. -/
theorem eventually_and_tendsto_bound {t : ℝ} (ht : 0 < t) (c₀ M : ℝ) (d k bB : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hk : ∀ n, 0 ≤ k n) (hbB : ∀ n, 0 ≤ bB n)
    (hbBk : ∀ n : ℕ, bB n ≤ (1 + (2 * (n : ℝ) - 1) * (((n : ℝ) ^ 2)⁻¹) ^ 2) /
      (((n : ℝ) ^ 2)⁻¹) ^ 2 * k n) :
    let s := fun n : ℕ ↦ (n : ℝ) + Real.log (2 + d n) + k n
    let Z := fun n : ℕ ↦ 1 + (2 * (n : ℝ) - 1) * (((n : ℝ) ^ 2)⁻¹) ^ 2
    let Λ := fun n : ℕ ↦ min 1 ((((n : ℝ) ^ 2)⁻¹) ^ 2 * Real.sqrt 2 ^ 2 /
      (8 * (1 + Real.sqrt 2) ^ 2 * (2 * (n : ℝ) - 1) ^ 2))
    let β₁ := fun n : ℕ ↦ 4 * s n ^ 20 + bB n
    let Γ := fun n : ℕ ↦ s n ^ 54 * Λ n
    let γ := fun n : ℕ ↦ 16 * s n ^ 20 / (Z n * (n : ℝ) ^ 2)
    let β₂ := fun n : ℕ ↦ bB n + 8 * β₁ n ^ 2 / Γ n
    let μ := fun n : ℕ ↦ s n ^ 20 * (((n : ℝ) ^ 2)⁻¹ - 2 * (1 - (Z n)⁻¹)) - bB n
    let ε := fun n : ℕ ↦ 8 * β₁ n ^ 2 / Γ n + 8 * β₂ n ^ 2 / γ n
    let η := fun n : ℕ ↦ 4 * β₁ n / Γ n + 4 * β₂ n / γ n +
      Real.sqrt (2 * (1 - Z n ^ (-(1 / 2 : ℝ))))
    (∀ᶠ n in atTop, 4 * β₁ n < Γ n ∧ 4 * β₂ n < γ n ∧
      0 ≤ t * ε n * Real.exp (t * (c₀ / 2 + ε n)) + 2 * η n * Real.exp (t * c₀ / 2)) ∧
    Tendsto (fun n ↦ d n * Real.exp (-t * min (min (Γ n - β₁ n) (γ n - β₂ n)) (μ n)) +
      (t * ε n * Real.exp (t * (c₀ / 2 + ε n)) + 2 * η n * Real.exp (t * c₀ / 2)) * M)
      atTop (𝓝 0) := by
  intro s Z Λ β₁ Γ γ β₂ μ ε η
  obtain ⟨hsTop, hbd⟩ := eventually_bounds ht d k bB hd hk hbB hbBk
  have hinv (C : ℝ) : Tendsto (fun n ↦ C / s n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsTop
  -- ⟨1⟩13: the errors tend to zero
  have hε : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero' (hbd.mono fun n h ↦ h.2.2.1) (hbd.mono fun n h ↦ h.2.2.2.1) (hinv _)
  have hη : Tendsto η atTop (𝓝 0) := by
    have hq : Tendsto (fun n ↦ 4 * β₁ n / Γ n + 4 * β₂ n / γ n) atTop (𝓝 0) :=
      squeeze_zero' (hbd.mono fun n h ↦ h.2.2.2.2.1) (hbd.mono fun n h ↦ h.2.2.2.2.2.1)
        (hinv _)
    have h := hq.add tendsto_sqrt_distance
    rw [add_zero] at h
    exact h
  -- ⟨1⟩15: the high-energy term tends to zero
  have hexp : Tendsto (fun n ↦ d n * Real.exp (-t * min (min (Γ n - β₁ n) (γ n - β₂ n)) (μ n)))
      atTop (𝓝 0) :=
    squeeze_zero' (hbd.mono fun n h ↦ h.2.2.2.2.2.2.1) (hbd.mono fun n h ↦ h.2.2.2.2.2.2.2)
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsTop)
  -- ⟨1⟩16: the prefactor of the trace term tends to zero
  have hpre : Tendsto (fun n ↦ t * ε n * Real.exp (t * (c₀ / 2 + ε n)) +
      2 * η n * Real.exp (t * c₀ / 2)) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := t)).mul hε).mul
      (((tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := c₀ / 2)).add hε)).rexp)
    have h2 := ((tendsto_const_nhds (x := (2 : ℝ))).mul hη).mul
      (tendsto_const_nhds (x := Real.exp (t * c₀ / 2)))
    simpa using this.add h2
  refine ⟨hbd.mono fun n h ↦ ?_, ?_⟩
  · have hη0 : 0 ≤ η n := add_nonneg h.2.2.2.2.1 (Real.sqrt_nonneg _)
    exact ⟨h.1, h.2.1, add_nonneg (mul_nonneg (mul_nonneg ht.le h.2.2.1) (Real.exp_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two hη0) (Real.exp_nonneg _))⟩
  · simpa using hexp.add (hpre.mul_const M)

end CftAnyons.UnitClock
