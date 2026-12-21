/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SelectorAssembly
public import CftAnyons.Results.Carrier.SelectorBand
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Uniform sparse-selector estimates -/

@[expose] public section

open ContinuousLinearMap NormedSpace Module
open scoped InnerProduct InnerProductSpace TensorProduct

namespace CftAnyons.Selector

private noncomputable def gapConstant (σ : ℝ) : ℝ := σ ^ 2 / (32 * (1 + σ) ^ 2)

private theorem exists_sparseThreshold {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    ∃ n₀ : ℕ, 8 ≤ n₀ ∧ 201 ≤ gapConstant σ * (n₀ : ℝ) ∧ r ≤ (n₀ : ℝ) := by
  have ha : 0 < gapConstant σ := by unfold gapConstant; positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max 8 (max (201 / gapConstant σ) r))
  have h8 : (8 : ℝ) ≤ n₀ := (le_max_left _ _).trans hn₀
  have haN := (le_max_left (201 / gapConstant σ) r).trans ((le_max_right 8 _).trans hn₀)
  exact ⟨n₀, by exact_mod_cast h8, by
    simpa [mul_comm] using (div_le_iff₀ ha).mp haN,
    (le_max_right _ _).trans ((le_max_right _ _).trans hn₀)⟩

private theorem scale_bounds {n d s : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) (hs : n + Real.log (2 + d) ≤ s) :
    n ≤ s ∧ d ≤ Real.exp s := by
  have hlog := Real.log_nonneg (show 1 ≤ 2 + d by linarith)
  refine ⟨by linarith, ?_⟩
  calc
    d ≤ 2 + d := by linarith
    _ = Real.exp (Real.log (2 + d)) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)

private theorem sparse_ratios {a s bB Γ γ : ℝ} (ha : 0 < a) (hs : 8 ≤ s) (haN : 201 ≤ a * s)
    (hB₀ : 0 ≤ bB) (hB : bB ≤ s ^ 6) (hΓ : a * s ^ 48 ≤ Γ) (hγ : 8 * s ^ 18 ≤ γ) :
    let β₁ := 4 * s ^ 20 + bB
    let β₂ := bB + 8 * β₁ ^ 2 / Γ
    4 * β₁ < Γ ∧ 4 * β₂ < γ ∧ s ^ 18 / 4 ≤ min (Γ - β₁) (γ - β₂) ∧
    0 ≤ 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ ∧
    8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ ≤ (200 / a + 4) / s ∧
    0 ≤ 4 * β₁ / Γ + 4 * β₂ / γ ∧ 4 * β₁ / Γ + 4 * β₂ / γ ≤ (20 / a + 1) / s := by
  intro β₁ β₂
  have hs₁ : 1 ≤ s := by linarith
  have hs₀ : 0 < s := by positivity
  have hp (k l : ℕ) (hkl : k ≤ l) : s ^ k ≤ s ^ l := pow_le_pow_right₀ hs₁ hkl
  have hp' (k : ℕ) (hk : k ≠ 0) : s ≤ s ^ k := le_self_pow₀ hs₁ hk
  have hΓ₀ : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have hγ₀ : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hβ₁₀ : 0 ≤ β₁ := by dsimp [β₁]; positivity
  have hβ₁ : β₁ ≤ 5 * s ^ 20 := by dsimp [β₁]; linarith [hp 6 20 (by decide)]
  have hr₁ : β₁ / Γ ≤ 5 / (a * s ^ 28) := calc
    _ ≤ (5 * s ^ 20) / (a * s ^ 48) := div_le_div₀ (by positivity) hβ₁ (by positivity) hΓ
    _ = _ := by field_simp
  have hr₁' : β₁ ^ 2 / Γ ≤ 25 / (a * s ^ 8) := calc
    _ ≤ (5 * s ^ 20) ^ 2 / (a * s ^ 48) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hβ₁₀ hβ₁ 2) (by positivity) hΓ
    _ = _ := by field_simp; ring
  have ha14 : 201 ≤ a * s ^ 14 := haN.trans (by gcongr; exact hp' 14 (by decide))
  have hβ₂₀ : 0 ≤ β₂ := by dsimp [β₂]; positivity
  have hβ₂ : β₂ ≤ 2 * s ^ 6 := by
    have h200 : 200 ≤ a * s ^ 8 * s ^ 6 := by
      rw [mul_assoc, ← pow_add]
      exact (by norm_num : (200 : ℝ) ≤ 201).trans ha14
    have hsmall : 8 * (25 / (a * s ^ 8)) ≤ s ^ 6 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [h200]
    dsimp [β₂]
    rw [mul_div_assoc]
    linarith only [hB, hsmall, mul_le_mul_of_nonneg_left hr₁' (by norm_num : (0 : ℝ) ≤ 8)]
  have hr₂ : β₂ / γ ≤ 1 / (4 * s ^ 12) := calc
    _ ≤ (2 * s ^ 6) / (8 * s ^ 18) := div_le_div₀ (by positivity) hβ₂ (by positivity) hγ
    _ = _ := by field_simp; ring
  have hr₂' : β₂ ^ 2 / γ ≤ 1 / (2 * s ^ 6) := calc
    _ ≤ (2 * s ^ 6) ^ 2 / (8 * s ^ 18) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hβ₂₀ hβ₂ 2) (by positivity) hγ
    _ = _ := by field_simp; ring
  have hΓ' : 201 * s ^ 20 ≤ Γ := calc
    _ ≤ (a * s ^ 28) * s ^ 20 :=
      mul_le_mul_of_nonneg_right (haN.trans (by gcongr; exact hp' 28 (by decide))) (by positivity)
    _ = a * s ^ 48 := by ring
    _ ≤ _ := hΓ
  have h18 : 0 < s ^ 18 := by positivity
  have h20 : 0 < s ^ 20 := by positivity
  have h6 : s ^ 6 ≤ s ^ 18 := hp 6 18 (by decide)
  have h18_20 : s ^ 18 ≤ s ^ 20 := hp 18 20 (by decide)
  have h4₂ : 4 * β₂ < γ := by
    have h6' : s ^ 6 < s ^ 18 := pow_lt_pow_right₀ (by linarith) (by decide)
    linarith
  refine ⟨by linarith, h4₂, le_min (by linarith) (by linarith),
    by positivity, ?_, by positivity, ?_⟩
  · have h₁ : β₁ ^ 2 / Γ ≤ 25 / (a * s) :=
      hr₁'.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hp' 8 (by decide)) ha.le))
    have h₂ : β₂ ^ 2 / γ ≤ 1 / (2 * s) :=
      hr₂'.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hp' 6 (by decide)) (by norm_num)))
    calc _ ≤ 8 * (25 / (a * s)) + 8 * (1 / (2 * s)) := by
          simp only [mul_div_assoc] at *; gcongr
      _ = _ := by field_simp; ring
  · have h₁ : β₁ / Γ ≤ 5 / (a * s) :=
      hr₁.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hp' 28 (by decide)) ha.le))
    have h₂ : β₂ / γ ≤ 1 / (4 * s) :=
      hr₂.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hp' 12 (by decide)) (by norm_num)))
    calc _ ≤ 4 * (5 / (a * s)) + 4 * (1 / (4 * s)) := by
          simp only [mul_div_assoc] at *; gcongr
      _ = _ := by field_simp; ring

private theorem sparse_constants {σ n m s bB : ℝ} (hσ : 0 < σ) (hn : 8 ≤ n) (hm₀ : 0 ≤ m)
    (hm : m ≤ n) (hns : n ≤ s) (hN : 201 ≤ gapConstant σ * n)
    (hB₀ : 0 ≤ bB) (hB : bB ≤ s ^ 6) :
    let δ := (n ^ 2)⁻¹
    let Z := 1 + (n + m) * δ ^ 2
    let b := 2 * (1 - Z⁻¹)
    let Λ := min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * (n + m) ^ 2))
    let β₁ := 4 * s ^ 20 + bB
    let Γ := s ^ 54 * Λ
    let γ := 16 * s ^ 20 / (Z * n ^ 2)
    let β₂ := bB + 8 * β₁ ^ 2 / Γ
    let μ := s ^ 20 * ((n ^ 2)⁻¹ - b) - bB
    let E := 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ
    let η := 4 * β₁ / Γ + 4 * β₂ / γ + Real.sqrt (2 * (1 - Z ^ (-(1 / 2 : ℝ))))
    0 < δ ∧ δ ≤ 1 ∧ 0 < s ∧ 4 * β₁ < Γ ∧ 4 * β₂ < γ ∧
      s ^ 18 / 4 ≤ min (min (Γ - β₁) (γ - β₂)) μ ∧
      0 ≤ E ∧ E ≤ (200 / gapConstant σ + 4) / n ∧
      0 ≤ η ∧ η ≤ (20 / gapConstant σ + 3) / n := by
  intro δ Z b Λ β₁ Γ γ β₂ μ E η
  let a := gapConstant σ
  have hn₀ : 0 < n := by linarith
  have hn₁ : 1 ≤ n := by linarith
  have hs₀ : 0 < s := hn₀.trans_le hns
  have hs₁ : 1 ≤ s := hn₁.trans hns
  have ha : 0 < a := by dsimp [a, gapConstant]; positivity
  have ha₁ : a ≤ 1 := by
    dsimp [a, gapConstant]
    rw [div_le_one (by positivity)]
    nlinarith
  have hδ₀ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn₁)
  have hδ₂ : δ ^ 2 = (n ^ 4)⁻¹ := by dsimp [δ]; rw [inv_pow, ← pow_mul]
  have hZ₁ : 1 ≤ Z := by dsimp [Z]; exact le_add_of_nonneg_right (by positivity)
  have hZ3 : Z - 1 ≤ 2 / n ^ 3 := by
    dsimp [Z]
    rw [add_sub_cancel_left, hδ₂, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ n ^ 3 by positivity)]
  have hn3 : n ≤ n ^ 3 := le_self_pow₀ hn₁ (by decide)
  have hZ₂ : Z ≤ 2 := by
    have : 2 / n ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hb : b ≤ (n ^ 2)⁻¹ / 2 := by
    have he : 1 - Z⁻¹ = (Z - 1) / Z := by field_simp
    calc b = 2 * ((Z - 1) / Z) := congrArg (2 * ·) he
      _ ≤ 2 * (Z - 1) := by gcongr; exact div_le_self (by linarith) hZ₁
      _ ≤ 4 / n ^ 3 := by linarith [hZ3, show 2 * (2 / n ^ 3) = 4 / n ^ 3 by ring]
      _ ≤ _ := by
        rw [inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg n)]
  have hΛ : a / s ^ 6 ≤ Λ := by
    refine le_min ?_ ?_
    · rw [div_le_one (by positivity)]
      exact ha₁.trans (one_le_pow₀ hs₁)
    · rw [hδ₂, inv_mul_eq_div, div_div]
      have hden : n ^ 4 * (8 * (1 + σ) ^ 2 * (n + m) ^ 2) ≤ 32 * (1 + σ) ^ 2 * s ^ 6 := calc
        _ ≤ n ^ 4 * (8 * (1 + σ) ^ 2 * (2 * n) ^ 2) := by gcongr; linarith
        _ = 32 * (1 + σ) ^ 2 * n ^ 6 := by ring
        _ ≤ _ := by gcongr
      rw [show a / s ^ 6 = σ ^ 2 / (32 * (1 + σ) ^ 2 * s ^ 6) by
        dsimp [a, gapConstant]; rw [div_div]]
      exact div_le_div_of_nonneg_left (sq_nonneg σ) (by positivity) hden
  have hΓ : a * s ^ 48 ≤ Γ := calc
    _ = s ^ 54 * (a / s ^ 6) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hΛ (by positivity)
  have hγ : 8 * s ^ 18 ≤ γ := calc
    _ = 16 * s ^ 20 / (2 * s ^ 2) := by field_simp; ring
    _ ≤ _ := by dsimp [γ]; gcongr
  obtain ⟨h4₁, h4₂, hgap, hE₀, hE, hη₀, hη⟩ :=
    sparse_ratios ha (hn.trans hns) (hN.trans (by gcongr)) hB₀ hB hΓ hγ
  have hμ : s ^ 18 / 4 ≤ μ := by
    have h6 : 4 * s ^ 6 ≤ s ^ 18 := calc
      _ ≤ s ^ 12 * s ^ 6 :=
        mul_le_mul_of_nonneg_right
          (by linarith [le_self_pow₀ hs₁ (show 12 ≠ 0 by decide)]) (by positivity)
      _ = _ := by ring
    calc
      _ ≤ s ^ 18 / 2 - bB := by linarith
      _ = s ^ 20 * ((s ^ 2)⁻¹ / 2) - bB := by field_simp
      _ ≤ s ^ 20 * ((n ^ 2)⁻¹ / 2) - bB := by gcongr
      _ ≤ μ := by dsimp [μ, δ]; gcongr; linarith
  have hdist : Real.sqrt (2 * (1 - Z ^ (-(1 / 2 : ℝ)))) ≤ 2 / n := by
    rw [Real.sqrt_le_left (by positivity)]
    have hr : Z⁻¹ ≤ Z ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hZ₁ (by norm_num)
    have hsmall : 2 * (1 - Z⁻¹) ≤ 4 / n ^ 3 := by
      rw [show 1 - Z⁻¹ = (Z - 1) / Z by field_simp]
      calc
        _ ≤ 2 * (Z - 1) := mul_le_mul_of_nonneg_left
          (div_le_self (by linarith) hZ₁) (by norm_num)
        _ ≤ _ := by linarith [hZ3, show 2 * (2 / n ^ 3) = 4 / n ^ 3 by ring]
    calc
      _ ≤ 4 / n ^ 3 := by linarith
      _ ≤ (2 / n) ^ 2 := by
        rw [div_pow]
        norm_num
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ hn₁ (by decide))
  exact ⟨hδ₀, hδ₁, hs₀, h4₁, h4₂, le_min hgap hμ, hE₀,
    hE.trans (by gcongr), add_nonneg hη₀ (Real.sqrt_nonneg _), by
      calc η ≤ (20 / a + 1) / s + 2 / n := add_le_add hη hdist
        _ ≤ (20 / a + 1) / n + 2 / n := by gcongr
        _ = _ := by ring⟩

private theorem sparse_heat_tail {n s d d' t gap : ℝ} (hn : 8 ≤ n) (hns : n ≤ s)
    (ht : 0 < t) (htn : 8 / t ≤ n) (hd : d ≤ Real.exp s) (hd' : 0 ≤ d')
    (hgap : s ^ 18 / 4 ≤ gap) :
    (d - d') * Real.exp (-t * gap) ≤ 1 / n := by
  have hs₁ : 1 ≤ s := by linarith
  have ht8 : 8 ≤ t * s := by simpa [mul_comm] using (div_le_iff₀ ht).mp (htn.trans hns)
  have hts : 2 * s ≤ t * gap := by
    have h17 : s ≤ s ^ 17 := le_self_pow₀ hs₁ (by decide)
    have hh : 8 * s ≤ (t * s) * s ^ 17 := calc
      _ ≤ (t * s) * s := by gcongr
      _ ≤ _ := by gcongr
    have he : (t * s) * s ^ 17 = 4 * (t * (s ^ 18 / 4)) := by ring
    rw [he] at hh
    linarith [mul_le_mul_of_nonneg_left hgap ht.le]
  calc
    _ ≤ Real.exp s * Real.exp (-t * gap) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    _ = Real.exp (s - t * gap) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / Real.exp s := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / n := one_div_le_one_div_of_le (by linarith)
      (hns.trans (by linarith [Real.add_one_le_exp s]))

private theorem sparse_heat_error {t ε n CE Cη c₀ M E η tail trace : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hn : 0 < n) (hCE : CE ≤ n)
    (hC : (1 + (t * CE * Real.exp (t * (c₀ / 2 + 1)) +
      2 * Cη * Real.exp (t * c₀ / 2)) * max M 0) / ε ≤ n)
    (hE₀ : 0 ≤ E) (hE : E ≤ CE / n) (hη₀ : 0 ≤ η) (hη : η ≤ Cη / n)
    (htail : tail ≤ 1 / n) (htrace : trace ≤ M) :
    tail + (t * E * Real.exp (t * (c₀ / 2 + E)) + 2 * η * Real.exp (t * c₀ / 2)) * trace ≤ ε := by
  let pref := t * E * Real.exp (t * (c₀ / 2 + E)) + 2 * η * Real.exp (t * c₀ / 2)
  have hE₁ : E ≤ 1 := hE.trans ((div_le_one hn).mpr hCE)
  have hp₀ : 0 ≤ pref := by dsimp [pref]; positivity
  have hp : pref ≤ t * (CE / n) * Real.exp (t * (c₀ / 2 + 1)) +
      2 * (Cη / n) * Real.exp (t * c₀ / 2) := by
    have hCE₀ : 0 ≤ CE / n := hE₀.trans hE
    dsimp [pref]
    gcongr
  calc
    _ ≤ 1 / n + pref * max M 0 :=
      add_le_add htail (mul_le_mul_of_nonneg_left (htrace.trans (le_max_left _ _)) hp₀)
    _ ≤ 1 / n + (t * (CE / n) * Real.exp (t * (c₀ / 2 + 1)) +
        2 * (Cη / n) * Real.exp (t * c₀ / 2)) * max M 0 := by gcongr
    _ = (1 + (t * CE * Real.exp (t * (c₀ / 2 + 1)) +
        2 * Cη * Real.exp (t * c₀ / 2)) * max M 0) / n := by ring
    _ ≤ ε := (div_le_iff₀ hn).mpr (by simpa [mul_comm] using (div_le_iff₀ hε).mp hC)

/-- Uniform trace-norm heat approximation for sparse selectors.
`module: sparse-selector-limit.heat` -/
theorem tendsto_selector_heat
    {σ : ℝ} (hσ : 0 < σ) {c₀ Mtr t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
      {F : (Fin n → ClockLetter Q n) → Type*}
      [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
      [∀ w, FiniteDimensional ℂ (F w)]
      [∀ w, CompleteSpace (F w)]
      {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
      [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
      (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
      {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
      [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
      [∀ q, InnerProductSpace ℂ (M₀ q)]
      [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)]
      [∀ q, InnerProductSpace ℂ (G₀ q)]
      [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S]
      (hn : n₀ ≤ n) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q) (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
      (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
      (c : ∀ q, ClockPathChart ((n : ℝ) ^ 2)⁻¹ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
      (hi : ∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
        σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2)
      (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ z g₀ = i₀ z f₀)
      (hz : ∀ f g, i₀ z f = j₀ z g → ∃ a : ℂ, f = a • f₀)
      (hq : ∀ q, q ≠ z → ∀ f g, i₀ q f = j₀ q g → f = 0)
      (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
      (hh : ∀ e, ‖h e‖ ≤ 1) (θ : ℂ) (hpθ : p z ^ n * θ = 1)
      (hhop : ∀ (e : HopEdge Q n) (j : Fin n), e.src = clockPathWord z j .idle → ∀ v : ↥(⨅ k, Y k),
        (blockOp e.src e.tgt (h e)
          (PiLp.single 2 (clockPathWord z j .idle) ((c z).idle j |>.symm (f₀ ⊗ₜ (v : S)))))
            (clockPathWord z (finRotate n j) .idle) =
          ((c z).idle (finRotate n j)).symm ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ (v : S))))
      (κ : ∀ w, F w →L[ℂ] F w) (hκsa : ∀ w, IsSelfAdjoint (κ w)) (Kpos : Fin n → S →L[ℂ] S)
      (hκ : ∀ j v v', ⟪(c z).kernelVec f₀ g₀ j v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
        ⟪(v' : S), Kpos j v⟫_ℂ)
      (s : ℝ),
      let δ : ℝ := ((n : ℝ) ^ 2)⁻¹
      let Z := 1 + ((n : ℝ) + m) * δ ^ 2
      let B := blockDiag κ
      let Ksel := s ^ 54 • clockSelector δ α β +
        s ^ 20 • (markHopping p h - (2 * (1 - Z⁻¹)) • 1) + B
      let J := (⨅ k, Y k).subtypeL
      let D := (c z).idleEmbedding f₀ (p z) ∘L ContinuousLinearMap.adjoint J
      let K₀ : S →L[ℂ] S := (n : ℂ)⁻¹ • ∑ j, J ∘L ContinuousLinearMap.adjoint J ∘L Kpos j ∘L J ∘L
        ContinuousLinearMap.adjoint J
      (n : ℝ) + Real.log (2 + finrank ℂ (PiLp 2 F)) ≤ s → ‖B‖ ≤ s ^ 6 →
      -c₀ • (J ∘L ContinuousLinearMap.adjoint J) ≤ K₀ →
      (LinearMap.trace ℂ S (NormedSpace.exp (-(t / 2) • K₀) : S →L[ℂ] S)).re -
        ((finrank ℂ S : ℝ) - finrank ℂ ↥(⨅ k, Y k)) ≤ Mtr →
      traceNorm ((NormedSpace.exp (-t • Ksel) : PiLp 2 F →L[ℂ] PiLp 2 F) -
        D ∘L NormedSpace.exp (-t • K₀) ∘L ContinuousLinearMap.adjoint D) ≤ ε := by
  let a := gapConstant σ
  let CE := 200 / a + 4
  let Cη := 20 / a + 3
  let Ct := 1 + (t * CE * Real.exp (t * (c₀ / 2 + 1)) +
    2 * Cη * Real.exp (t * c₀ / 2)) * max Mtr 0
  obtain ⟨n₀, h8, hN, hr⟩ := exists_sparseThreshold hσ (max (8 / t) (max CE (Ct / ε)))
  refine ⟨n₀, ?_⟩
  intro Q _ _ n F _ _ _ _ M _ _ _ _ α β F₀ M₀ G₀ _ _ _ _ _ _ _ _ _ S _ _ _
    hn i₀ j₀ m hm Y c hi z f₀ g₀ hf₀ hg₀ hz hq p hp h hh θ hpθ hhop κ hκsa Kpos hκ s
    δ Z B Ksel J D K₀ hs hB hK₀ htr
  have hn₂ : 2 ≤ n := by omega
  have hn₈ : (8 : ℝ) ≤ n := by exact_mod_cast h8.trans hn
  have hn₀ : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hns, hd⟩ := scale_bounds (Nat.cast_nonneg n) (Nat.cast_nonneg (finrank ℂ (PiLp 2 F))) hs
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  obtain ⟨hδ₀, hδ₁, hs₀, h4₁, h4₂, hgap, hE₀, hE, hη₀, hη⟩ :=
    sparse_constants hσ hn₈ (Nat.cast_nonneg m) hm' hns (hN.trans (mul_le_mul_of_nonneg_left hn₀
      (show 0 ≤ a by dsimp [a, gapConstant]; positivity))) (norm_nonneg B) hB
  have hheat := traceNorm_heat_sub_le δ α β hn₂ hδ₀ hδ₁ i₀ j₀ m hm Y c σ hσ hi z f₀ g₀
    hf₀ hg₀ hz hq p hp h hh θ hpθ hhop κ hκsa Kpos hκ (s ^ 54) (s ^ 20)
    (pow_pos hs₀ _) (pow_pos hs₀ _) c₀ t ht.le h4₁ h4₂ hK₀
  refine hheat.trans ?_
  have htail := sparse_heat_tail hn₈ hns ht ((le_max_left _ _).trans (hr.trans hn₀)) hd
    (Nat.cast_nonneg (finrank ℂ ↥(⨅ k, Y k))) hgap
  exact sparse_heat_error ht hε (by linarith : 0 < (n : ℝ))
    ((le_max_left CE (Ct / ε)).trans ((le_max_right _ _).trans (hr.trans hn₀)))
    ((le_max_right CE (Ct / ε)).trans ((le_max_right _ _).trans (hr.trans hn₀)))
    hE₀ hE hη₀ hη htail htr

/-- Uniform norm approximation of the sparse-selector evolutions on a bounded time interval.
`module: sparse-selector-limit.evolution` -/
theorem tendsto_selector_evolution
    {σ : ℝ} (hσ : 0 < σ) {T₀ ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
      {F : (Fin n → ClockLetter Q n) → Type*}
      [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
      [∀ w, FiniteDimensional ℂ (F w)]
      [∀ w, CompleteSpace (F w)]
      {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
      [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
      (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
      {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
      [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
      [∀ q, InnerProductSpace ℂ (M₀ q)]
      [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)]
      [∀ q, InnerProductSpace ℂ (G₀ q)]
      [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S]
      (hn : n₀ ≤ n) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q) (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
      (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
      (c : ∀ q, ClockPathChart ((n : ℝ) ^ 2)⁻¹ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
      (hi : ∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
        σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2)
      (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ z g₀ = i₀ z f₀)
      (hz : ∀ f g, i₀ z f = j₀ z g → ∃ a : ℂ, f = a • f₀)
      (hq : ∀ q, q ≠ z → ∀ f g, i₀ q f = j₀ q g → f = 0)
      (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
      (hh : ∀ e, ‖h e‖ ≤ 1) (θ : ℂ) (hpθ : p z ^ n * θ = 1)
      (hhop : ∀ (e : HopEdge Q n) (j : Fin n), e.src = clockPathWord z j .idle → ∀ v : ↥(⨅ k, Y k),
        (blockOp e.src e.tgt (h e)
          (PiLp.single 2 (clockPathWord z j .idle) ((c z).idle j |>.symm (f₀ ⊗ₜ (v : S)))))
            (clockPathWord z (finRotate n j) .idle) =
          ((c z).idle (finRotate n j)).symm ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ (v : S))))
      (κ : ∀ w, F w →L[ℂ] F w) (hκsa : ∀ w, IsSelfAdjoint (κ w)) (Kpos : Fin n → S →L[ℂ] S)
      (hκ : ∀ j v v', ⟪(c z).kernelVec f₀ g₀ j v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
        ⟪(v' : S), Kpos j v⟫_ℂ)
      (s : ℝ),
      let δ : ℝ := ((n : ℝ) ^ 2)⁻¹
      let Z := 1 + ((n : ℝ) + m) * δ ^ 2
      let B := blockDiag κ
      let Ksel := s ^ 54 • clockSelector δ α β +
        s ^ 20 • (markHopping p h - (2 * (1 - Z⁻¹)) • 1) + B
      let J := (⨅ k, Y k).subtypeL
      let D := (c z).idleEmbedding f₀ (p z) ∘L ContinuousLinearMap.adjoint J
      let K₀ : S →L[ℂ] S := (n : ℂ)⁻¹ • ∑ j, J ∘L ContinuousLinearMap.adjoint J ∘L Kpos j ∘L J ∘L
        ContinuousLinearMap.adjoint J
      (n : ℝ) + Real.log (2 + finrank ℂ (PiLp 2 F)) ≤ s → ‖B‖ ≤ s ^ 6 →
      ∀ t : ℝ, |t| ≤ T₀ →
      ‖NormedSpace.exp ((-(t : ℂ) * Complex.I) • Ksel) ∘L D -
        D ∘L NormedSpace.exp ((-(t : ℂ) * Complex.I) • K₀)‖ ≤ ε := by
  let a := gapConstant σ
  let CE := 200 / a + 4
  let Cη := 20 / a + 3
  obtain ⟨n₀, h8, hN, hr⟩ := exists_sparseThreshold hσ ((2 * Cη + max T₀ 0 * CE) / ε)
  refine ⟨n₀, ?_⟩
  intro Q _ _ n F _ _ _ _ M _ _ _ _ α β F₀ M₀ G₀ _ _ _ _ _ _ _ _ _ S _ _ _
    hn i₀ j₀ m hm Y c hi z f₀ g₀ hf₀ hg₀ hz hq p hp h hh θ hpθ hhop κ hκsa Kpos hκ s
    δ Z B Ksel J D K₀ hs hB t ht
  have hn₂ : 2 ≤ n := by omega
  have hn₈ : (8 : ℝ) ≤ n := by exact_mod_cast h8.trans hn
  have hn₀ : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hns, -⟩ := scale_bounds (Nat.cast_nonneg n) (Nat.cast_nonneg (finrank ℂ (PiLp 2 F))) hs
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  obtain ⟨hδ₀, hδ₁, hs₀, h4₁, h4₂, -, hE₀, hE, -, hη⟩ :=
    sparse_constants hσ hn₈ (Nat.cast_nonneg m) hm' hns (hN.trans (mul_le_mul_of_nonneg_left hn₀
      (show 0 ≤ a by dsimp [a, gapConstant]; positivity))) (norm_nonneg B) hB
  refine (norm_evolution_sub_le δ α β hn₂ hδ₀ hδ₁ i₀ j₀ m hm Y c σ hσ hi z f₀ g₀
    hf₀ hg₀ hz hq p hp h hh θ hpθ hhop κ hκsa Kpos hκ (s ^ 54) (s ^ 20)
    (pow_pos hs₀ _) (pow_pos hs₀ _) t h4₁ h4₂).trans ?_
  have hnpos : 0 < (n : ℝ) := by linarith
  calc
    _ ≤ 2 * (Cη / n) + max T₀ 0 * (CE / n) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hη (by norm_num))
        (mul_le_mul (ht.trans (le_max_left _ _)) hE hE₀ (le_max_right _ _))
    _ = (2 * Cη + max T₀ 0 * CE) / n := by ring
    _ ≤ ε := (div_le_iff₀ hnpos).mpr (by simpa [mul_comm] using (div_le_iff₀ hε).mp (hr.trans hn₀))

/-- Uniform sparse-selector band with growing complementary gap.
`module: sparse-selector-limit.band` -/
theorem exists_selector_band
    {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
      {F : (Fin n → ClockLetter Q n) → Type*}
      [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
      [∀ w, FiniteDimensional ℂ (F w)]
      [∀ w, CompleteSpace (F w)]
      {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
      [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
      (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
      {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
      [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
      [∀ q, InnerProductSpace ℂ (M₀ q)]
      [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)]
      [∀ q, InnerProductSpace ℂ (G₀ q)]
      [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S]
      (hn : n₀ ≤ n) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q) (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
      (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
      (c : ∀ q, ClockPathChart ((n : ℝ) ^ 2)⁻¹ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
      (hi : ∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
        σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2)
      (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ z g₀ = i₀ z f₀)
      (hz : ∀ f g, i₀ z f = j₀ z g → ∃ a : ℂ, f = a • f₀)
      (hq : ∀ q, q ≠ z → ∀ f g, i₀ q f = j₀ q g → f = 0)
      (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
      (hh : ∀ e, ‖h e‖ ≤ 1) (θ : ℂ) (hpθ : p z ^ n * θ = 1)
      (hhop : ∀ (e : HopEdge Q n) (j : Fin n), e.src = clockPathWord z j .idle → ∀ v : ↥(⨅ k, Y k),
        (blockOp e.src e.tgt (h e)
          (PiLp.single 2 (clockPathWord z j .idle) ((c z).idle j |>.symm (f₀ ⊗ₜ (v : S)))))
            (clockPathWord z (finRotate n j) .idle) =
          ((c z).idle (finRotate n j)).symm ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ (v : S))))
      (κ : ∀ w, F w →L[ℂ] F w) (hκsa : ∀ w, IsSelfAdjoint (κ w)) (Kpos : Fin n → S →L[ℂ] S)
      (hκ : ∀ j v v', ⟪(c z).kernelVec f₀ g₀ j v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
        ⟪(v' : S), Kpos j v⟫_ℂ)
      (s : ℝ),
      let δ : ℝ := ((n : ℝ) ^ 2)⁻¹
      let Z := 1 + ((n : ℝ) + m) * δ ^ 2
      let B := blockDiag κ
      let Ksel := s ^ 54 • clockSelector δ α β +
        s ^ 20 • (markHopping p h - (2 * (1 - Z⁻¹)) • 1) + B
      let J := (⨅ k, Y k).subtypeL
      let D := (c z).idleEmbedding f₀ (p z) ∘L ContinuousLinearMap.adjoint J
      let K₀ : S →L[ℂ] S := (n : ℂ)⁻¹ • ∑ j, J ∘L ContinuousLinearMap.adjoint J ∘L Kpos j ∘L J ∘L
        ContinuousLinearMap.adjoint J
      (n : ℝ) + Real.log (2 + finrank ℂ (PiLp 2 F)) ≤ s → ‖B‖ ≤ s ^ 6 →
      ∃ W : ↥(⨅ k, Y k) →L[ℂ] PiLp 2 F, ContinuousLinearMap.adjoint W ∘L W = 1 ∧
        Commute Ksel (W ∘L ContinuousLinearMap.adjoint W) ∧ ‖W - D ∘L J‖ ≤ ε ∧
        ‖ContinuousLinearMap.adjoint W ∘L Ksel ∘L W -
          ContinuousLinearMap.adjoint J ∘L K₀ ∘L J‖ ≤ ε ∧
        ∀ x ∈ W.rangeᗮ, s ^ 18 / 4 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Ksel x⟫_ℂ := by
  let a := gapConstant σ
  let CE := 200 / a + 4
  let Cη := 20 / a + 3
  obtain ⟨n₀, h8, hN, hr⟩ := exists_sparseThreshold hσ (max CE Cη / ε)
  refine ⟨n₀, ?_⟩
  intro Q _ _ n F _ _ _ _ M _ _ _ _ α β F₀ M₀ G₀ _ _ _ _ _ _ _ _ _ S _ _ _
    hn i₀ j₀ m hm Y c hi z f₀ g₀ hf₀ hg₀ hz hq p hp h hh θ hpθ hhop κ hκsa Kpos hκ s
    δ Z B Ksel J D K₀ hs hB
  have hn₂ : 2 ≤ n := by omega
  have hn₈ : (8 : ℝ) ≤ n := by exact_mod_cast h8.trans hn
  have hn₀ : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hns, -⟩ := scale_bounds (Nat.cast_nonneg n) (Nat.cast_nonneg (finrank ℂ (PiLp 2 F))) hs
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  obtain ⟨hδ₀, hδ₁, hs₀, h4₁, h4₂, hgap, -, hE, -, hη⟩ :=
    sparse_constants hσ hn₈ (Nat.cast_nonneg m) hm' hns (hN.trans (mul_le_mul_of_nonneg_left hn₀
      (show 0 ≤ a by dsimp [a, gapConstant]; positivity))) (norm_nonneg B) hB
  obtain ⟨W, hW, hc, hdist, hcomp, hoff⟩ :=
    exists_band δ α β hn₂ hδ₀ hδ₁ i₀ j₀ m hm Y c σ hσ hi z f₀ g₀ hf₀ hg₀ hz hq p hp h hh
      θ hpθ hhop κ hκsa Kpos hκ (s ^ 54) (s ^ 20) (pow_pos hs₀ _) (pow_pos hs₀ _) h4₁ h4₂
  have hJ : J† ∘L J = 1 := by
    ext x : 1
    simp [J, Submodule.adjoint_subtypeL]
  have hDJ : D ∘L J = (c z).idleEmbedding f₀ (p z) := by
    change ((c z).idleEmbedding f₀ (p z) ∘L J†) ∘L J = (c z).idleEmbedding f₀ (p z)
    rw [comp_assoc, hJ, one_def, comp_id]
  have hnpos : 0 < (n : ℝ) := by linarith
  have hmax : max CE Cη ≤ ε * (n : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hε).mp (hr.trans hn₀)
  rw [hDJ]
  exact ⟨W, hW, hc,
    hdist.trans (hη.trans ((div_le_iff₀ hnpos).mpr ((le_max_right _ _).trans hmax))),
    hcomp.trans (hE.trans ((div_le_iff₀ hnpos).mpr ((le_max_left _ _).trans hmax))),
    fun x hx ↦ (mul_le_mul_of_nonneg_right hgap (sq_nonneg _)).trans (hoff x hx)⟩

end CftAnyons.Selector
