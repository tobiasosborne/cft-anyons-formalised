/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Modes.RatioBankRules

/-! # The bank of any ratio is unitary at every twist and fills each run

For ratio bank data `d` and every real twist `α`, in particular for `0 < α ≤ 1`, the bank
`d.map α` sends the orthonormal basis of input plane waves of (B1)–(B3) to an orthonormal
family of fine plane waves and their two-term mixing combinations. Hence it is unitary
(`RatioBank.map_isometryEquiv`). In each run `δ` it is a direct sum of entries `1` and of
the displayed two-by-two blocks (`RatioBank.map_blocks`), and it maps the coarse waves of
the run together with detail ring `δ` onto the fine waves of the run (`RatioBank.map_run`).
-/

@[expose] public section

open scoped InnerProductSpace Real ComplexConjugate Matrix

namespace CftAnyons.RatioBank
variable (d : RatioBank) {α : ℝ}

/-- The numerical facts on ratio bank data used in this file. -/
private theorem basic_facts :
    (0 : ℝ) < d.a ∧ (0 : ℝ) < d.b ∧ (0 : ℝ) < d.shift ∧ (d.a : ℝ) + d.shift = d.b ∧
      (0 : ℝ) < d.width ∧ d.width < d.a ∧ d.width < d.shift ∧ (d.a : ℝ) < d.b := by
  have ha : (0 : ℝ) < d.a := by exact_mod_cast NeZero.pos d.a
  have hb : (0 : ℝ) < d.b := by exact_mod_cast NeZero.pos d.b
  have hD : (0 : ℝ) < d.shift := by exact_mod_cast NeZero.pos d.shift
  have hab : (d.a : ℝ) < d.b := by exact_mod_cast d.a_lt_b
  refine ⟨ha, hb, hD, by rw [d.cast_shift]; linarith, d.width_pos, ?_, ?_, hab⟩
  · have := d.width_lt_a; linarith
  · have := d.width_lt_shift; linarith

/-- Translating a label in `ℤ + α` by an integer stays in `ℤ + α`. -/
private theorem grid_add {x : ℝ} (hx : ∃ k : ℤ, x = k + α) {y : ℝ} {m : ℤ}
    (h : y = x + m) : ∃ k : ℤ, y = k + α := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k + m, by rw [h]; push_cast; ring⟩

/-- Fine plane waves whose labels lie in `ℤ + α` in the window `(-b, 3b]` are orthonormal,
by equality of labels. -/
private theorem inner_fine {x y : ℝ} (hx : ∃ k : ℤ, x = k + α) (hy : ∃ k : ℤ, y = k + α)
    (hx1 : -(d.b : ℝ) < x) (hx2 : x ≤ 3 * d.b) (hy1 : -(d.b : ℝ) < y) (hy2 : y ≤ 3 * d.b) :
    ⟪planeWaveVec (4 * d.b) x, planeWaveVec (4 * d.b) y⟫_ℂ = if x = y then 1 else 0 := by
  obtain ⟨ha, hb, -, -, -, -, -, -⟩ := d.basic_facts
  refine Modes.inner_planeWaveVec_of_abs_sub_lt _ hx hy ?_
  rw [abs_lt]; push_cast; constructor <;> linarith

/-- The product of `sin` of the mixing angle at `x` and `cos` of the mixing angle at
`x + 2D` vanishes, since `x ≤ -h` or `x + 2D ≥ h`. -/
private theorem sin_mul_cos_add_eq_zero {x : ℝ} :
    (Real.sin (d.angle x) : ℂ) * (Real.cos (d.angle (x + 2 * d.shift)) : ℂ) = 0 := by
  obtain ⟨-, -, hD, -, hw0, -, hwD, -⟩ := d.basic_facts
  by_cases hx : x ≤ -d.width
  · simp [d.angle_of_le hx]
  · have h : d.width ≤ x + 2 * d.shift := by linarith
    simp [d.angle_of_ge h]

/-- The product of `cos` of the mixing angle at `x + 2D` and `sin` of the mixing angle
at `x` vanishes. -/
private theorem cos_add_mul_sin_eq_zero {x : ℝ} :
    (Real.cos (d.angle (x + 2 * d.shift)) : ℂ) * (Real.sin (d.angle x) : ℂ) = 0 := by
  rw [mul_comm]; exact d.sin_mul_cos_add_eq_zero

/-- The images of two coarse input plane waves of (B1) are orthonormal. -/
private theorem inner_map_coarse {δ ε : Fin 2} {j k : ℝ} (hj : ∃ m : ℤ, j = m + α)
    (hj1 : -d.a < j) (hj2 : j ≤ d.a) (hk : ∃ m : ℤ, k = m + α)
    (hk1 : -d.a < k) (hk2 : k ≤ d.a) :
    ⟪d.map α (d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))),
      d.map α (d.coarse (planeWaveVec (4 * d.a) (k + 2 * (ε : ℕ) * d.a)))⟫_ℂ =
      if δ = ε ∧ j = k then 1 else 0 := by
  obtain ⟨ha, hb, hD, habD, hw0, hwa, hwD, hab⟩ := d.basic_facts
  rw [d.map_coarse_planeWave δ hj hj1 hj2, d.map_coarse_planeWave ε hk hk1 hk2]
  have hδ : ((δ : ℕ):ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ δ.2
  have hε : ((ε : ℕ):ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ε.2
  have hg1 : ∃ m : ℤ, (j - d.shift + 2 * (δ : ℕ) * d.b : ℝ) = m + α :=
    grid_add hj (m := -(d.shift : ℤ) + 2 * ((δ : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
  have hg2 : ∃ m : ℤ, (j + d.shift + 2 * (δ : ℕ) * d.b : ℝ) = m + α :=
    grid_add hj (m := (d.shift : ℤ) + 2 * ((δ : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
  have hg3 : ∃ m : ℤ, (k - d.shift + 2 * (ε : ℕ) * d.b : ℝ) = m + α :=
    grid_add hk (m := -(d.shift : ℤ) + 2 * ((ε : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
  have hg4 : ∃ m : ℤ, (k + d.shift + 2 * (ε : ℕ) * d.b : ℝ) = m + α :=
    grid_add hk (m := (d.shift : ℤ) + 2 * ((ε : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
  have hb1 : -(d.b : ℝ) < j - d.shift + 2 * (δ : ℕ) * d.b ∧
      j - d.shift + 2 * (δ : ℕ) * d.b ≤ 3 * d.b := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (δ : ℕ)]
  have hb2 : -(d.b : ℝ) < j + d.shift + 2 * (δ : ℕ) * d.b ∧
      j + d.shift + 2 * (δ : ℕ) * d.b ≤ 3 * d.b := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (δ : ℕ)]
  have hb3 : -(d.b : ℝ) < k - d.shift + 2 * (ε : ℕ) * d.b ∧
      k - d.shift + 2 * (ε : ℕ) * d.b ≤ 3 * d.b := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ε : ℕ)]
  have hb4 : -(d.b : ℝ) < k + d.shift + 2 * (ε : ℕ) * d.b ∧
      k + d.shift + 2 * (ε : ℕ) * d.b ≤ 3 * d.b := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ε : ℕ)]
  have h11 := d.inner_fine hg1 hg3 hb1.1 hb1.2 hb3.1 hb3.2
  have h12 := d.inner_fine hg1 hg4 hb1.1 hb1.2 hb4.1 hb4.2
  have h21 := d.inner_fine hg2 hg3 hb2.1 hb2.2 hb3.1 hb3.2
  have h22 := d.inner_fine hg2 hg4 hb2.1 hb2.2 hb4.1 hb4.2
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h11, h12, h21, h22,
    Complex.conj_ofReal]
  by_cases hδε : δ = ε
  · subst hδε
    have e1 : (j - d.shift + 2 * (δ : ℕ) * d.b = k - d.shift + 2 * (δ : ℕ) * d.b) ↔ j = k := by
      constructor <;> intro h <;> linarith
    have e2 : (j + d.shift + 2 * (δ : ℕ) * d.b = k + d.shift + 2 * (δ : ℕ) * d.b) ↔ j = k := by
      constructor <;> intro h <;> linarith
    have e3 : (j - d.shift + 2 * (δ : ℕ) * d.b = k + d.shift + 2 * (δ : ℕ) * d.b) ↔
        j = k + 2 * d.shift := by
      constructor <;> intro h <;> linarith
    have e4 : (j + d.shift + 2 * (δ : ℕ) * d.b = k - d.shift + 2 * (δ : ℕ) * d.b) ↔
        k = j + 2 * d.shift := by
      constructor <;> intro h <;> linarith
    simp only [e1, e2, e3, e4, true_and]
    by_cases hjk : j = k
    · subst hjk
      have hn : ¬ (j = j + 2 * d.shift) := by intro h; linarith
      simp only [ite_true, hn, ite_false, mul_one, mul_zero, add_zero, zero_add,
        ← Complex.ofReal_mul, ← Complex.ofReal_add]
      rw [show Real.cos (d.angle j) * Real.cos (d.angle j) +
          Real.sin (d.angle j) * Real.sin (d.angle j) = 1 by
        have h := Real.cos_sq_add_sin_sq (d.angle j); rw [pow_two, pow_two] at h; exact h]
      simp
    · simp only [hjk, ite_false, mul_zero, zero_add, add_zero]
      by_cases hc1 : j = k + 2 * d.shift
      · have hn : ¬ (k = j + 2 * d.shift) := by rw [hc1]; intro h; linarith
        rw [ite_eq_left hc1, ite_eq_right hn]
        simp only [mul_zero, mul_one, zero_add]
        rw [hc1]; exact d.sin_mul_cos_add_eq_zero
      · by_cases hc2 : k = j + 2 * d.shift
        · rw [ite_eq_right hc1, ite_eq_left hc2]
          simp only [mul_zero, mul_one, add_zero]
          rw [hc2]; exact d.cos_add_mul_sin_eq_zero
        · simp [hc1, hc2]
  · have hrw : ¬ (δ = ε ∧ j = k) := fun h ↦ hδε h.1
    rw [ite_eq_right hrw]
    fin_cases δ <;> fin_cases ε
    · exact absurd rfl hδε
    · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, add_zero]
      split_ifs with h1 h2 h3 h4 <;>
        simp only [mul_zero, mul_one, add_zero, zero_add] <;> (exfalso; linarith)
    · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, add_zero]
      split_ifs with h1 h2 h3 h4 <;>
        simp only [mul_zero, mul_one, add_zero, zero_add] <;> (exfalso; linarith)
    · exact absurd rfl hδε
/-- The image of a detail plane wave of (B2) is orthogonal to the image of a mixing
detail plane wave of (B3). -/
private theorem inner_map_detail_b2_mix {δ ε : Fin 2} {q r : ℝ} (hq : ∃ m : ℤ, q = m + α)
    (hq1 : -d.shift + d.width ≤ q) (hqB : q ≤ d.shift - d.width) (hr : ∃ m : ℤ, r = m + α)
    (hrB : d.shift - d.width < r) (hr2 : r < d.shift + d.width) :
    ⟪d.map α (d.detail δ (planeWaveVec (2 * d.shift) q)),
      d.map α (d.detail ε (planeWaveVec (2 * d.shift) r))⟫_ℂ = 0 := by
  obtain ⟨ha, hb, hD, habD, hw0, hwa, hwD, hab⟩ := d.basic_facts
  have hδ : ((δ : ℕ):ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ δ.2
  have hε : ((ε : ℕ):ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ε.2
  rw [d.map_detail_planeWave δ hq hq1 hqB, d.map_detail_planeWave_of_mixing ε hr hrB hr2]
  have hg0 : ∃ m : ℤ, (q + 2 * (δ : ℕ) * d.b : ℝ) = m + α :=
    grid_add hq (m := 2 * ((δ : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
  have hg1 : ∃ m : ℤ, (r - 2 * d.shift + 2 * (ε : ℕ) * d.b : ℝ) = m + α :=
    grid_add hr (m := -2 * (d.shift : ℤ) + 2 * ((ε : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
  have hg2 : ∃ m : ℤ, (r + 2 * (ε : ℕ) * d.b : ℝ) = m + α :=
    grid_add hr (m := 2 * ((ε : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
  have hb0 : -(d.b : ℝ) < q + 2 * (δ : ℕ) * d.b ∧ q + 2 * (δ : ℕ) * d.b ≤ 3 * d.b := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (δ : ℕ)]
  have hb1 : -(d.b : ℝ) < r - 2 * d.shift + 2 * (ε : ℕ) * d.b ∧
      r - 2 * d.shift + 2 * (ε : ℕ) * d.b ≤ 3 * d.b := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ε : ℕ)]
  have hb2 : -(d.b : ℝ) < r + 2 * (ε : ℕ) * d.b ∧ r + 2 * (ε : ℕ) * d.b ≤ 3 * d.b := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ε : ℕ)]
  have h1 := d.inner_fine hg0 hg1 hb0.1 hb0.2 hb1.1 hb1.2
  have h2 := d.inner_fine hg0 hg2 hb0.1 hb0.2 hb2.1 hb2.2
  simp only [smul_add, smul_smul, inner_add_right, inner_smul_right, h1, h2]
  fin_cases δ <;> fin_cases ε <;>
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] <;>
    split_ifs with hh1 hh2 <;> simp only [mul_zero, mul_one, add_zero] <;> (exfalso; linarith)

/-- The images of two detail input plane waves of (B2) and (B3) are orthonormal. -/
private theorem inner_map_detail {δ ε : Fin 2} {q r : ℝ} (hq : ∃ m : ℤ, q = m + α)
    (hq1 : -d.shift + d.width ≤ q) (hq2 : q < d.shift + d.width) (hr : ∃ m : ℤ, r = m + α)
    (hr1 : -d.shift + d.width ≤ r) (hr2 : r < d.shift + d.width) :
    ⟪d.map α (d.detail δ (planeWaveVec (2 * d.shift) q)),
      d.map α (d.detail ε (planeWaveVec (2 * d.shift) r))⟫_ℂ =
      if δ = ε ∧ q = r then 1 else 0 := by
  obtain ⟨ha, hb, hD, habD, hw0, hwa, hwD, hab⟩ := d.basic_facts
  have hδ : ((δ : ℕ):ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ δ.2
  have hε : ((ε : ℕ):ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ε.2
  by_cases hqB : q ≤ d.shift - d.width <;> by_cases hrB : r ≤ d.shift - d.width
  · -- B2 / B2
    rw [d.map_detail_planeWave δ hq hq1 hqB, d.map_detail_planeWave ε hr hr1 hrB]
    have hg1 : ∃ m : ℤ, (q + 2 * (δ : ℕ) * d.b : ℝ) = m + α :=
      grid_add hq (m := 2 * ((δ : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
    have hg2 : ∃ m : ℤ, (r + 2 * (ε : ℕ) * d.b : ℝ) = m + α :=
      grid_add hr (m := 2 * ((ε : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
    have hb1 : -(d.b : ℝ) < q + 2 * (δ : ℕ) * d.b ∧ q + 2 * (δ : ℕ) * d.b ≤ 3 * d.b := by
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (δ : ℕ)]
    have hb2 : -(d.b : ℝ) < r + 2 * (ε : ℕ) * d.b ∧ r + 2 * (ε : ℕ) * d.b ≤ 3 * d.b := by
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ε : ℕ)]
    rw [d.inner_fine hg1 hg2 hb1.1 hb1.2 hb2.1 hb2.2]
    by_cases hδε : δ = ε
    · subst hδε
      have e : (q + 2 * (δ : ℕ) * d.b = r + 2 * (δ : ℕ) * d.b) ↔ q = r := by
        constructor <;> intro h <;> linarith
      simp only [e, true_and]
    · have hn : (q + 2 * (δ : ℕ) * d.b : ℝ) ≠ r + 2 * (ε : ℕ) * d.b := by
        fin_cases δ <;> fin_cases ε
        · exact absurd rfl hδε
        · intro h; simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] at h; linarith
        · intro h; simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] at h; linarith
        · exact absurd rfl hδε
      rw [ite_eq_right hn, ite_eq_right (fun h ↦ hδε h.1)]
  · push Not at hrB
    have hqr : q ≠ r := by intro h; linarith
    rw [ite_eq_right (fun h ↦ hqr h.2)]
    exact d.inner_map_detail_b2_mix hq hq1 hqB hr hrB hr2
  · push Not at hqB
    have hqr : q ≠ r := by intro h; linarith
    rw [ite_eq_right (fun h ↦ hqr h.2)]
    exact inner_eq_zero_symm.mp (d.inner_map_detail_b2_mix hr hr1 hrB hq hqB hq2)
  · push Not at hqB hrB
    rw [d.map_detail_planeWave_of_mixing δ hq hqB hq2,
      d.map_detail_planeWave_of_mixing ε hr hrB hr2]
    have hg1 : ∃ m : ℤ, (q - 2 * d.shift + 2 * (δ : ℕ) * d.b : ℝ) = m + α :=
      grid_add hq (m := -2 * (d.shift : ℤ) + 2 * ((δ : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
    have hg2 : ∃ m : ℤ, (q + 2 * (δ : ℕ) * d.b : ℝ) = m + α :=
      grid_add hq (m := 2 * ((δ : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
    have hg3 : ∃ m : ℤ, (r - 2 * d.shift + 2 * (ε : ℕ) * d.b : ℝ) = m + α :=
      grid_add hr (m := -2 * (d.shift : ℤ) + 2 * ((ε : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
    have hg4 : ∃ m : ℤ, (r + 2 * (ε : ℕ) * d.b : ℝ) = m + α :=
      grid_add hr (m := 2 * ((ε : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
    have hb1 : -(d.b : ℝ) < q - 2 * d.shift + 2 * (δ : ℕ) * d.b ∧
        q - 2 * d.shift + 2 * (δ : ℕ) * d.b ≤ 3 * d.b := by
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (δ : ℕ)]
    have hb2 : -(d.b : ℝ) < q + 2 * (δ : ℕ) * d.b ∧ q + 2 * (δ : ℕ) * d.b ≤ 3 * d.b := by
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (δ : ℕ)]
    have hb3 : -(d.b : ℝ) < r - 2 * d.shift + 2 * (ε : ℕ) * d.b ∧
        r - 2 * d.shift + 2 * (ε : ℕ) * d.b ≤ 3 * d.b := by
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ε : ℕ)]
    have hb4 : -(d.b : ℝ) < r + 2 * (ε : ℕ) * d.b ∧ r + 2 * (ε : ℕ) * d.b ≤ 3 * d.b := by
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ε : ℕ)]
    have h11 := d.inner_fine hg1 hg3 hb1.1 hb1.2 hb3.1 hb3.2
    have h12 := d.inner_fine hg1 hg4 hb1.1 hb1.2 hb4.1 hb4.2
    have h21 := d.inner_fine hg2 hg3 hb2.1 hb2.2 hb3.1 hb3.2
    have h22 := d.inner_fine hg2 hg4 hb2.1 hb2.2 hb4.1 hb4.2
    simp only [smul_add, smul_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, h11, h12, h21, h22, map_mul, map_neg, Complex.conj_ofReal]
    by_cases hδε : δ = ε
    · subst hδε
      have e1 : (q - 2 * d.shift + 2 * (δ : ℕ) * d.b = r - 2 * d.shift + 2 * (δ : ℕ) * d.b) ↔
          q = r := by constructor <;> intro h <;> linarith
      have e2 : (q + 2 * (δ : ℕ) * d.b = r + 2 * (δ : ℕ) * d.b) ↔ q = r := by
        constructor <;> intro h <;> linarith
      have hn1 : (q - 2 * d.shift + 2 * (δ : ℕ) * d.b : ℝ) ≠ r + 2 * (δ : ℕ) * d.b := by
        intro h; linarith
      have hn2 : (q + 2 * (δ : ℕ) * d.b : ℝ) ≠ r - 2 * d.shift + 2 * (δ : ℕ) * d.b := by
        intro h; linarith
      simp only [e1, e2, hn1, hn2, ite_false, true_and, mul_zero, add_zero, zero_add]
      by_cases hqr : q = r
      · subst hqr
        simp only [ite_true, mul_one]
        have hE : conj (Complex.exp (↑(d.detailPhase (q - d.shift)) * Complex.I)) *
            Complex.exp (↑(d.detailPhase (q - d.shift)) * Complex.I) = 1 := by
          rw [Complex.conj_mul',
            show ‖Complex.exp (↑(d.detailPhase (q - d.shift)) * Complex.I)‖ = 1 from
              Complex.norm_exp_ofReal_mul_I _]
          simp
        have ht : (Real.sin (d.angle (q - d.shift)) : ℂ) * (Real.sin (d.angle (q - d.shift)) : ℂ) +
            (Real.cos (d.angle (q - d.shift)) : ℂ) *
              (Real.cos (d.angle (q - d.shift)) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
            show Real.sin (d.angle (q - d.shift)) * Real.sin (d.angle (q - d.shift)) +
              Real.cos (d.angle (q - d.shift)) * Real.cos (d.angle (q - d.shift)) = 1 by
              have h := Real.sin_sq_add_cos_sq (d.angle (q - d.shift))
              rwa [pow_two, pow_two] at h]
          simp
        have hring : (Complex.exp (↑(d.detailPhase (q - d.shift)) * Complex.I) *
              -(Real.sin (d.angle (q - d.shift)) : ℂ)) *
              (conj (Complex.exp (↑(d.detailPhase (q - d.shift)) * Complex.I)) *
                -(Real.sin (d.angle (q - d.shift)) : ℂ)) +
            (Complex.exp (↑(d.detailPhase (q - d.shift)) * Complex.I) *
              (Real.cos (d.angle (q - d.shift)) : ℂ)) *
              (conj (Complex.exp (↑(d.detailPhase (q - d.shift)) * Complex.I)) *
                (Real.cos (d.angle (q - d.shift)) : ℂ)) =
            (conj (Complex.exp (↑(d.detailPhase (q - d.shift)) * Complex.I)) *
              Complex.exp (↑(d.detailPhase (q - d.shift)) * Complex.I)) *
              ((Real.sin (d.angle (q - d.shift)) : ℂ) * (Real.sin (d.angle (q - d.shift)) : ℂ) +
                (Real.cos (d.angle (q - d.shift)) : ℂ) *
                  (Real.cos (d.angle (q - d.shift)) : ℂ)) := by ring
        rw [hring, hE, ht, mul_one]
      · simp only [hqr, ite_false, mul_zero, add_zero]
    · have hrw : ¬ (δ = ε ∧ q = r) := fun h ↦ hδε h.1
      rw [ite_eq_right hrw]
      fin_cases δ <;> fin_cases ε
      · exact absurd rfl hδε
      · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]
        split_ifs with hh1 hh2 hh3 hh4 <;>
          simp only [mul_zero, mul_one, add_zero, zero_add] <;> (exfalso; linarith)
      · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]
        split_ifs with hh1 hh2 hh3 hh4 <;>
          simp only [mul_zero, mul_one, add_zero, zero_add] <;> (exfalso; linarith)
      · exact absurd rfl hδε

/-- The image of a coarse input plane wave is orthogonal to the image of a detail input
plane wave. -/
private theorem inner_map_coarse_detail {δ ε : Fin 2} {j q : ℝ} (hj : ∃ m : ℤ, j = m + α)
    (hj1 : -d.a < j) (hj2 : j ≤ d.a) (hq : ∃ m : ℤ, q = m + α)
    (hq1 : -d.shift + d.width ≤ q) (hq2 : q < d.shift + d.width) :
    ⟪d.map α (d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))),
      d.map α (d.detail ε (planeWaveVec (2 * d.shift) q))⟫_ℂ = 0 := by
  obtain ⟨ha, hb, hD, habD, hw0, hwa, hwD, hab⟩ := d.basic_facts
  have hδ : ((δ : ℕ):ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ δ.2
  have hε : ((ε : ℕ):ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ε.2
  have hg1 : ∃ m : ℤ, (j - d.shift + 2 * (δ : ℕ) * d.b : ℝ) = m + α :=
    grid_add hj (m := -(d.shift : ℤ) + 2 * ((δ : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
  have hg2 : ∃ m : ℤ, (j + d.shift + 2 * (δ : ℕ) * d.b : ℝ) = m + α :=
    grid_add hj (m := (d.shift : ℤ) + 2 * ((δ : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
  have hb1 : -(d.b : ℝ) < j - d.shift + 2 * (δ : ℕ) * d.b ∧
      j - d.shift + 2 * (δ : ℕ) * d.b ≤ 3 * d.b := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (δ : ℕ)]
  have hb2 : -(d.b : ℝ) < j + d.shift + 2 * (δ : ℕ) * d.b ∧
      j + d.shift + 2 * (δ : ℕ) * d.b ≤ 3 * d.b := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (δ : ℕ)]
  by_cases hqB : q ≤ d.shift - d.width
  · rw [d.map_coarse_planeWave δ hj hj1 hj2, d.map_detail_planeWave ε hq hq1 hqB]
    have hgq : ∃ m : ℤ, (q + 2 * (ε : ℕ) * d.b : ℝ) = m + α :=
      grid_add hq (m := 2 * ((ε : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
    have hbq : -(d.b : ℝ) < q + 2 * (ε : ℕ) * d.b ∧ q + 2 * (ε : ℕ) * d.b ≤ 3 * d.b := by
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ε : ℕ)]
    have h1 := d.inner_fine hg1 hgq hb1.1 hb1.2 hbq.1 hbq.2
    have h2 := d.inner_fine hg2 hgq hb2.1 hb2.2 hbq.1 hbq.2
    simp only [inner_add_left, inner_smul_left, h1, h2, Complex.conj_ofReal]
    by_cases hδε : δ = ε
    · subst hδε
      have e1 : (j - d.shift + 2 * (δ : ℕ) * d.b = q + 2 * (δ : ℕ) * d.b) ↔ j = q + d.shift := by
        constructor <;> intro h <;> linarith
      have e2 : (j + d.shift + 2 * (δ : ℕ) * d.b = q + 2 * (δ : ℕ) * d.b) ↔ j + d.shift = q := by
        constructor <;> intro h <;> linarith
      simp only [e1, e2]
      by_cases hc1 : j = q + d.shift
      · have hn2 : ¬ (j + d.shift = q) := by rw [hc1]; intro h; linarith
        rw [ite_eq_left hc1, ite_eq_right hn2]
        simp only [mul_one, mul_zero, add_zero]
        have hge : d.width ≤ j := by rw [hc1]; linarith
        simp [d.angle_of_ge hge]
      · by_cases hc2 : j + d.shift = q
        · rw [ite_eq_right hc1, ite_eq_left hc2]
          simp only [mul_zero, mul_one, zero_add]
          have hle : j ≤ -d.width := by linarith
          simp [d.angle_of_le hle]
        · rw [ite_eq_right hc1, ite_eq_right hc2]; simp
    · fin_cases δ <;> fin_cases ε
      · exact absurd rfl hδε
      · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]
        split_ifs with hh1 hh2 <;> simp only [mul_zero, mul_one, add_zero] <;> (exfalso; linarith)
      · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]
        split_ifs with hh1 hh2 <;> simp only [mul_zero, mul_one, add_zero] <;> (exfalso; linarith)
      · exact absurd rfl hδε
  · push Not at hqB
    rw [d.map_coarse_planeWave δ hj hj1 hj2, d.map_detail_planeWave_of_mixing ε hq hqB hq2]
    have hg3 : ∃ m : ℤ, (q - 2 * d.shift + 2 * (ε : ℕ) * d.b : ℝ) = m + α :=
      grid_add hq (m := -2 * (d.shift : ℤ) + 2 * ((ε : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
    have hg4 : ∃ m : ℤ, (q + 2 * (ε : ℕ) * d.b : ℝ) = m + α :=
      grid_add hq (m := 2 * ((ε : ℕ):ℤ) * (d.b : ℤ)) (by push_cast; ring)
    have hb3 : -(d.b : ℝ) < q - 2 * d.shift + 2 * (ε : ℕ) * d.b ∧
        q - 2 * d.shift + 2 * (ε : ℕ) * d.b ≤ 3 * d.b := by
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ε : ℕ)]
    have hb4 : -(d.b : ℝ) < q + 2 * (ε : ℕ) * d.b ∧ q + 2 * (ε : ℕ) * d.b ≤ 3 * d.b := by
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ε : ℕ)]
    have h11 := d.inner_fine hg1 hg3 hb1.1 hb1.2 hb3.1 hb3.2
    have h12 := d.inner_fine hg1 hg4 hb1.1 hb1.2 hb4.1 hb4.2
    have h21 := d.inner_fine hg2 hg3 hb2.1 hb2.2 hb3.1 hb3.2
    have h22 := d.inner_fine hg2 hg4 hb2.1 hb2.2 hb4.1 hb4.2
    simp only [smul_add, smul_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, h11, h12, h21, h22, Complex.conj_ofReal]
    by_cases hδε : δ = ε
    · subst hδε
      have e11 : (j - d.shift + 2 * (δ : ℕ) * d.b = q - 2 * d.shift + 2 * (δ : ℕ) * d.b) ↔
          j = q - d.shift := by constructor <;> intro h <;> linarith
      have e22 : (j + d.shift + 2 * (δ : ℕ) * d.b = q + 2 * (δ : ℕ) * d.b) ↔ j = q - d.shift := by
        constructor <;> intro h <;> linarith
      have e12 : (j - d.shift + 2 * (δ : ℕ) * d.b = q + 2 * (δ : ℕ) * d.b) ↔ j = q + d.shift := by
        constructor <;> intro h <;> linarith
      have e21 : (j + d.shift + 2 * (δ : ℕ) * d.b = q - 2 * d.shift + 2 * (δ : ℕ) * d.b) ↔
          j = q - 3 * d.shift := by constructor <;> intro h <;> linarith
      simp only [e11, e12, e21, e22]
      by_cases hc : j = q - d.shift
      · subst hc
        have hn1 : ¬ (q - d.shift = q + d.shift) := by intro h; linarith
        have hn2 : ¬ (q - d.shift = q - 3 * d.shift) := by intro h; linarith
        simp only [ite_true, hn1, hn2, ite_false, mul_one, mul_zero, add_zero, zero_add]
        ring
      · by_cases hc1 : j = q + d.shift
        · have hn2 : ¬ (j = q - 3 * d.shift) := by rw [hc1]; intro h; linarith
          rw [ite_eq_right hc, ite_eq_left hc1, ite_eq_right hn2]
          simp only [mul_zero, mul_one, add_zero, zero_add]
          rw [hc1]
          simp [d.angle_of_ge (by linarith : d.width ≤ q + d.shift)]
        · by_cases hc2 : j = q - 3 * d.shift
          · rw [ite_eq_right hc, ite_eq_right hc1, ite_eq_left hc2]
            simp only [mul_zero, mul_one, add_zero, zero_add]
            rw [hc2]
            simp [d.angle_of_le (by linarith : q - 3 * d.shift ≤ -d.width)]
          · rw [ite_eq_right hc, ite_eq_right hc1, ite_eq_right hc2]; simp
    · fin_cases δ <;> fin_cases ε
      · exact absurd rfl hδε
      · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]
        split_ifs with hh1 hh2 hh3 hh4 <;>
          simp only [mul_zero, mul_one, add_zero, zero_add] <;> (exfalso; linarith)
      · simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]
        split_ifs with hh1 hh2 hh3 hh4 <;>
          simp only [mul_zero, mul_one, add_zero, zero_add] <;> (exfalso; linarith)
      · exact absurd rfl hδε

/-- In run `δ`, the fine labels of the single entries `1` and of the two rows of the mixing
blocks partition the labels in `ℤ + α` with `x - 2δb ∈ (-b, b]`: each occurs once. -/
private theorem fine_labels_partition (α : ℝ) (δ : Fin 2) :
    (⋃ i, ![
      {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.a < j ∧ j ≤ -d.width ∧
        x = j - d.shift + 2 * (δ : ℕ) * d.b},
      {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.width < j ∧ j < d.width ∧
        x = j - d.shift + 2 * (δ : ℕ) * d.b},
      {x : ℝ | ∃ q, (∃ m : ℤ, q = m + α) ∧ -d.shift + d.width ≤ q ∧ q ≤ d.shift - d.width ∧
        x = q + 2 * (δ : ℕ) * d.b},
      {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.width < j ∧ j < d.width ∧
        x = j + d.shift + 2 * (δ : ℕ) * d.b},
      {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ d.width ≤ j ∧ j ≤ d.a ∧
        x = j + d.shift + 2 * (δ : ℕ) * d.b}] i =
      {x : ℝ | (∃ m : ℤ, x = m + α) ∧ -d.b < x - 2 * (δ : ℕ) * d.b ∧
        x - 2 * (δ : ℕ) * d.b ≤ d.b}) ∧
    Set.PairwiseDisjoint Set.univ ![
      {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.a < j ∧ j ≤ -d.width ∧
        x = j - d.shift + 2 * (δ : ℕ) * d.b},
      {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.width < j ∧ j < d.width ∧
        x = j - d.shift + 2 * (δ : ℕ) * d.b},
      {x : ℝ | ∃ q, (∃ m : ℤ, q = m + α) ∧ -d.shift + d.width ≤ q ∧ q ≤ d.shift - d.width ∧
        x = q + 2 * (δ : ℕ) * d.b},
      {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.width < j ∧ j < d.width ∧
        x = j + d.shift + 2 * (δ : ℕ) * d.b},
      {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ d.width ≤ j ∧ j ≤ d.a ∧
        x = j + d.shift + 2 * (δ : ℕ) * d.b}] := by
  obtain ⟨ha, hb, hD, habD, hw0, hwa, hwD, hab⟩ := d.basic_facts
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      fin_cases i
      · obtain ⟨j, ⟨m, hm⟩, h1, h2, rfl⟩ := hi
        exact ⟨⟨m - d.shift + 2 * (δ : ℕ) * d.b, by rw [hm]; push_cast; ring⟩, by linarith,
          by linarith⟩
      · obtain ⟨j, ⟨m, hm⟩, h1, h2, rfl⟩ := hi
        exact ⟨⟨m - d.shift + 2 * (δ : ℕ) * d.b, by rw [hm]; push_cast; ring⟩, by linarith,
          by linarith⟩
      · obtain ⟨q, ⟨m, hm⟩, h1, h2, rfl⟩ := hi
        exact ⟨⟨m + 2 * (δ : ℕ) * d.b, by rw [hm]; push_cast; ring⟩, by linarith, by linarith⟩
      · obtain ⟨j, ⟨m, hm⟩, h1, h2, rfl⟩ := hi
        exact ⟨⟨m + d.shift + 2 * (δ : ℕ) * d.b, by rw [hm]; push_cast; ring⟩, by linarith,
          by linarith⟩
      · obtain ⟨j, ⟨m, hm⟩, h1, h2, rfl⟩ := hi
        exact ⟨⟨m + d.shift + 2 * (δ : ℕ) * d.b, by rw [hm]; push_cast; ring⟩, by linarith,
          by linarith⟩
    · rintro ⟨⟨m, hm⟩, hx1, hx2⟩
      have hqg : ∃ k : ℤ, x - 2 * (δ : ℕ) * d.b = k + α :=
        ⟨m - 2 * (δ : ℕ) * d.b, by rw [hm]; push_cast; ring⟩
      by_cases h1 : x - 2 * (δ : ℕ) * d.b ≤ -d.shift - d.width
      · exact Set.mem_iUnion.mpr ⟨0, x - 2 * (δ : ℕ) * d.b + d.shift,
          grid_add hqg (m := (d.shift : ℤ)) (by push_cast; ring), by linarith, by linarith, by ring⟩
      · by_cases h2 : x - 2 * (δ : ℕ) * d.b < -d.shift + d.width
        · exact Set.mem_iUnion.mpr ⟨1, x - 2 * (δ : ℕ) * d.b + d.shift,
            grid_add hqg (m := (d.shift : ℤ)) (by push_cast; ring), by push Not at h1; linarith,
            by linarith, by ring⟩
        · by_cases h3 : x - 2 * (δ : ℕ) * d.b ≤ d.shift - d.width
          · exact Set.mem_iUnion.mpr ⟨2, x - 2 * (δ : ℕ) * d.b, hqg,
              by push Not at h2; linarith, h3, by ring⟩
          · by_cases h4 : x - 2 * (δ : ℕ) * d.b < d.shift + d.width
            · exact Set.mem_iUnion.mpr ⟨3, x - 2 * (δ : ℕ) * d.b - d.shift,
                grid_add hqg (m := -(d.shift : ℤ)) (by push_cast; ring),
                by push Not at h3; linarith, by linarith, by ring⟩
            · exact Set.mem_iUnion.mpr ⟨4, x - 2 * (δ : ℕ) * d.b - d.shift,
                grid_add hqg (m := -(d.shift : ℤ)) (by push_cast; ring),
                by push Not at h4; linarith, by linarith, by ring⟩
  · intro i _ j _ hij
    refine Set.disjoint_left.mpr ?_
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | (rintro x ⟨j1, -, h11, h12, rfl⟩ ⟨j2, -, h21, h22, hx2⟩; linarith)

/-- In the plane-wave bases of (B1)–(B3), each run of the bank is a direct sum of entries
`1` and of one block with columns the coarse wave of label `j + 2δa` and the detail wave
of label `j + D` in detail ring `δ`, and rows the fine waves of labels `j ∓ D + 2δb`,
for each `j ∈ ℤ + α` with `|j| < h`; the determinant of the block is `exp (iφ(j))`.
The last clause says that the fine labels of the single entries and of the blocks run
through the labels of `(-b, b]` in `ℤ + α`, each exactly once.
`module: ratio-bank-unitary.blocks` -/
theorem map_blocks (α : ℝ) :
    (∀ (δ : Fin 2) (j : ℝ), (∃ m : ℤ, j = m + α) → |j| < d.width →
      d.map α (d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))) =
          (Real.cos (d.angle j) : ℂ) •
            planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) +
          (Real.sin (d.angle j) : ℂ) •
            planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b) ∧
      d.map α (d.detail δ (planeWaveVec (2 * d.shift) (j + d.shift))) =
        Complex.exp (↑(d.detailPhase j) * Complex.I) •
          (-(Real.sin (d.angle j) : ℂ) •
              planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) +
            (Real.cos (d.angle j) : ℂ) •
              planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b)) ∧
      Matrix.det !![(Real.cos (d.angle j) : ℂ),
          -(Complex.exp (↑(d.detailPhase j) * Complex.I) * (Real.sin (d.angle j) : ℂ));
          (Real.sin (d.angle j) : ℂ),
          Complex.exp (↑(d.detailPhase j) * Complex.I) * (Real.cos (d.angle j) : ℂ)] =
        Complex.exp (↑(d.detailPhase j) * Complex.I)) ∧
    (∀ (δ : Fin 2) (j : ℝ), (∃ m : ℤ, j = m + α) → -d.a < j → j ≤ -d.width →
      d.map α (d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))) =
        planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b)) ∧
    (∀ (δ : Fin 2) (j : ℝ), (∃ m : ℤ, j = m + α) → d.width ≤ j → j ≤ d.a →
      d.map α (d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))) =
        planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b)) ∧
    (∀ (δ : Fin 2) (q : ℝ), (∃ m : ℤ, q = m + α) → -d.shift + d.width ≤ q →
      q ≤ d.shift - d.width →
      d.map α (d.detail δ (planeWaveVec (2 * d.shift) q)) =
        planeWaveVec (4 * d.b) (q + 2 * (δ : ℕ) * d.b)) ∧
    ∀ δ : Fin 2,
      (⋃ i, ![
        {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.a < j ∧ j ≤ -d.width ∧
          x = j - d.shift + 2 * (δ : ℕ) * d.b},
        {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.width < j ∧ j < d.width ∧
          x = j - d.shift + 2 * (δ : ℕ) * d.b},
        {x : ℝ | ∃ q, (∃ m : ℤ, q = m + α) ∧ -d.shift + d.width ≤ q ∧ q ≤ d.shift - d.width ∧
          x = q + 2 * (δ : ℕ) * d.b},
        {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.width < j ∧ j < d.width ∧
          x = j + d.shift + 2 * (δ : ℕ) * d.b},
        {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ d.width ≤ j ∧ j ≤ d.a ∧
          x = j + d.shift + 2 * (δ : ℕ) * d.b}] i =
        {x : ℝ | (∃ m : ℤ, x = m + α) ∧ -d.b < x - 2 * (δ : ℕ) * d.b ∧
          x - 2 * (δ : ℕ) * d.b ≤ d.b}) ∧
      Set.PairwiseDisjoint Set.univ ![
        {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.a < j ∧ j ≤ -d.width ∧
          x = j - d.shift + 2 * (δ : ℕ) * d.b},
        {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.width < j ∧ j < d.width ∧
          x = j - d.shift + 2 * (δ : ℕ) * d.b},
        {x : ℝ | ∃ q, (∃ m : ℤ, q = m + α) ∧ -d.shift + d.width ≤ q ∧ q ≤ d.shift - d.width ∧
          x = q + 2 * (δ : ℕ) * d.b},
        {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.width < j ∧ j < d.width ∧
          x = j + d.shift + 2 * (δ : ℕ) * d.b},
        {x : ℝ | ∃ j, (∃ m : ℤ, j = m + α) ∧ d.width ≤ j ∧ j ≤ d.a ∧
          x = j + d.shift + 2 * (δ : ℕ) * d.b}] := by
  obtain ⟨ha, hb, hD, habD, hw0, hwa, hwD, hab⟩ := d.basic_facts
  refine ⟨?_, fun δ j hj h1 h2 ↦ d.map_coarse_planeWave_of_le δ hj h1 h2,
    fun δ j hj h1 h2 ↦ d.map_coarse_planeWave_of_ge δ hj h1 h2,
    fun δ q hq h1 h2 ↦ d.map_detail_planeWave δ hq h1 h2,
    fun δ ↦ d.fine_labels_partition α δ⟩
  intro δ j hj hjh
  rw [abs_lt] at hjh
  have ht : (Real.cos (d.angle j) : ℂ) * (Real.cos (d.angle j) : ℂ) +
      (Real.sin (d.angle j) : ℂ) * (Real.sin (d.angle j) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      show Real.cos (d.angle j) * Real.cos (d.angle j) +
        Real.sin (d.angle j) * Real.sin (d.angle j) = 1 by
        have h := Real.cos_sq_add_sin_sq (d.angle j); rwa [pow_two, pow_two] at h]
    simp
  refine ⟨d.map_coarse_planeWave δ hj (by linarith) (by linarith), ?_, ?_⟩
  · have hq : ∃ m : ℤ, (j + d.shift : ℝ) = m + α :=
      grid_add hj (m := (d.shift : ℤ)) (by push_cast; ring)
    have h := d.map_detail_planeWave_of_mixing δ hq (by linarith) (by linarith)
    rwa [show (j + (d.shift : ℝ) - 2 * (d.shift : ℝ) + 2 * (δ : ℕ) * d.b) =
        j - d.shift + 2 * (δ : ℕ) * d.b by ring, add_sub_cancel_right] at h
  · rw [Matrix.det_fin_two_of,
      show (Real.cos (d.angle j) : ℂ) *
          (Complex.exp (↑(d.detailPhase j) * Complex.I) * (Real.cos (d.angle j) : ℂ)) -
        -(Complex.exp (↑(d.detailPhase j) * Complex.I) * (Real.sin (d.angle j) : ℂ)) *
          (Real.sin (d.angle j) : ℂ) =
        Complex.exp (↑(d.detailPhase j) * Complex.I) *
          ((Real.cos (d.angle j) : ℂ) * (Real.cos (d.angle j) : ℂ) +
            (Real.sin (d.angle j) : ℂ) * (Real.sin (d.angle j) : ℂ)) by ring, ht, mul_one]

/-- The bank of any ratio is unitary at every twist: it is the underlying linear map of a
linear isometry equivalence from the input space onto the fine ring.
`module: ratio-bank-unitary.unitary` -/
theorem map_isometryEquiv (α : ℝ) :
    ∃ e : EuclideanSpace ℂ (Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (4 * d.b)),
      (e : EuclideanSpace ℂ (Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift)) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (4 * d.b))) = d.map α := by
  obtain ⟨j, q, hj, hq, e, he1, he2⟩ := d.exists_inputBasis α
  have hjf : ∀ i, (∃ m : ℤ, j i = m + α) ∧ -d.a < j i ∧ j i ≤ d.a := by
    intro i
    have hi : j i ∈ Set.range j := ⟨i, rfl⟩
    rwa [hj.2] at hi
  have hqf : ∀ i, (∃ m : ℤ, q i = m + α) ∧ -d.shift + d.width ≤ q i ∧
      q i < d.shift + d.width := by
    intro i
    have hi : q i ∈ Set.range q := ⟨i, rfl⟩
    rwa [hq.2] at hi
  let w : Fin 2 × Fin (2 * d.a) ⊕ Fin 2 × Fin (2 * d.shift) → EuclideanSpace ℂ (Fin (4 * d.b)) :=
    fun i ↦ d.map α (e i)
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    rintro (⟨δ, i⟩ | ⟨δ, i⟩) (⟨ε, k⟩ | ⟨ε, k⟩)
    · simp only [w, he1, d.inner_map_coarse (hjf i).1 (hjf i).2.1 (hjf i).2.2 (hjf k).1
        (hjf k).2.1 (hjf k).2.2, hj.1.eq_iff, Sum.inl.injEq, Prod.mk.injEq]
    · simp only [w, he1, he2, d.inner_map_coarse_detail (hjf i).1 (hjf i).2.1 (hjf i).2.2
        (hqf k).1 (hqf k).2.1 (hqf k).2.2]
      simp
    · simp only [w, he1, he2]
      rw [inner_eq_zero_symm.mpr (d.inner_map_coarse_detail (hjf k).1 (hjf k).2.1 (hjf k).2.2
        (hqf i).1 (hqf i).2.1 (hqf i).2.2)]
      simp
    · simp only [w, he2, d.inner_map_detail (hqf i).1 (hqf i).2.1 (hqf i).2.2 (hqf k).1
        (hqf k).2.1 (hqf k).2.2, hq.1.eq_iff, Sum.inr.injEq, Prod.mk.injEq]
  obtain ⟨f, hf⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (v := w)
    (s := Set.univ) (by
      simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h := d.a_lt_b
      unfold RatioBank.shift
      omega) (hw.comp Subtype.val Subtype.val_injective)
  refine ⟨e.equiv f (Equiv.refl _), e.toBasis.ext fun i ↦ ?_⟩
  have h1 : (e.equiv f (Equiv.refl _)) (e i) = f i := by
    rw [OrthonormalBasis.equiv_apply]
    simp
  have h2 : f i = d.map α (e i) := hf i (Set.mem_univ i)
  rw [h2] at h1
  exact h1

/-- The detail plane waves with labels in `ℤ + α` in the window `[-D + h, D + h)` span
the detail ring. -/
private theorem span_detailWaves (α : ℝ) :
    Submodule.span ℂ {x : EuclideanSpace ℂ (Fin (2 * d.shift)) | ∃ q, (∃ m : ℤ, q = m + α) ∧
      -d.shift + d.width ≤ q ∧ q < d.shift + d.width ∧ x = planeWaveVec (2 * d.shift) q} = ⊤ := by
  obtain ⟨j, q, hj, hq, e, he1, he2⟩ := d.exists_inputBasis α
  have hqf : ∀ i, (∃ m : ℤ, q i = m + α) ∧ -d.shift + d.width ≤ q i ∧
      q i < d.shift + d.width := by
    intro i
    have hi : q i ∈ Set.range q := ⟨i, rfl⟩
    rwa [hq.2] at hi
  have hv : Orthonormal ℂ (fun i ↦ planeWaveVec (2 * d.shift) (q i)) := by
    rw [orthonormal_iff_ite]
    intro i k
    rw [Modes.inner_planeWaveVec_of_abs_sub_lt _ (hqf i).1 (hqf k).1 (by
      rw [abs_lt]; push_cast
      constructor <;> linarith [(hqf i).2.1, (hqf i).2.2, (hqf k).2.1, (hqf k).2.2])]
    simp only [hq.1.eq_iff]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (v := fun i ↦ planeWaveVec (2 * d.shift) (q i)) (s := Set.univ)
    (by simp [finrank_euclideanSpace]) (hv.comp Subtype.val Subtype.val_injective)
  rw [Submodule.eq_top_iff']
  intro x
  have hx : x ∈ Submodule.span ℂ (Set.range fun i ↦ planeWaveVec (2 * d.shift) (q i)) := by
    have hrange : Set.range (fun i ↦ planeWaveVec (2 * d.shift) (q i)) = Set.range b := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, hb i (Set.mem_univ i)⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, (hb i (Set.mem_univ i)).symm⟩
    have htop : Submodule.span ℂ (Set.range b) = ⊤ := b.toBasis.span_eq
    rw [hrange, htop]; exact Submodule.mem_top
  refine Submodule.span_mono (fun y hy ↦ ?_) hx
  obtain ⟨i, rfl⟩ := hy
  exact ⟨q i, (hqf i).1, (hqf i).2.1, (hqf i).2.2, rfl⟩

/-- The bank maps the span of the coarse plane waves of run `δ`, together with the whole
detail summand `δ`, onto the span of the fine plane waves of run `δ`.
`module: ratio-bank-unitary.fills` -/
theorem map_run (α : ℝ) (δ : Fin 2) :
    (Submodule.span ℂ {x | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.a < j ∧ j ≤ d.a ∧
        x = d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))} ⊔
      LinearMap.range (d.detail δ).toLinearMap).map (d.map α) =
    Submodule.span ℂ {x | ∃ q, (∃ m : ℤ, q = m + α) ∧ -d.b < q ∧ q ≤ d.b ∧
      x = planeWaveVec (4 * d.b) (q + 2 * (δ : ℕ) * d.b)} := by
  obtain ⟨ha, hb, hD, habD, hw0, hwa, hwD, hab⟩ := d.basic_facts
  have memT : ∀ {q : ℝ}, (∃ m : ℤ, q = m + α) → -d.b < q → q ≤ d.b →
      planeWaveVec (4 * d.b) (q + 2 * (δ : ℕ) * d.b) ∈
        Submodule.span ℂ {x | ∃ q, (∃ m : ℤ, q = m + α) ∧ -d.b < q ∧ q ≤ d.b ∧
          x = planeWaveVec (4 * d.b) (q + 2 * (δ : ℕ) * d.b)} := by
    intro q hq h1 h2
    exact Submodule.subset_span ⟨q, hq, h1, h2, rfl⟩
  have memCoarseMap : ∀ {j : ℝ}, (∃ m : ℤ, j = m + α) → -d.a < j → j ≤ d.a →
      d.map α (d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))) ∈
        (Submodule.span ℂ {x | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.a < j ∧ j ≤ d.a ∧
            x = d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))} ⊔
          LinearMap.range (d.detail δ).toLinearMap).map (d.map α) := by
    intro j hj h1 h2
    exact Submodule.mem_map_of_mem (Submodule.mem_sup_left
      (Submodule.subset_span ⟨j, hj, h1, h2, rfl⟩))
  have memDetailMap : ∀ v : EuclideanSpace ℂ (Fin (2 * d.shift)),
      d.map α (d.detail δ v) ∈
        (Submodule.span ℂ {x | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.a < j ∧ j ≤ d.a ∧
            x = d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))} ⊔
          LinearMap.range (d.detail δ).toLinearMap).map (d.map α) :=
    fun v ↦ Submodule.mem_map_of_mem (Submodule.mem_sup_right
      (LinearMap.mem_range.mpr ⟨v, rfl⟩))
  have block_mem : ∀ {j : ℝ}, (∃ m : ℤ, j = m + α) → -d.width < j → j < d.width →
      planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) ∈
          (Submodule.span ℂ {x | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.a < j ∧ j ≤ d.a ∧
              x = d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))} ⊔
            LinearMap.range (d.detail δ).toLinearMap).map (d.map α) ∧
        planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b) ∈
          (Submodule.span ℂ {x | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.a < j ∧ j ≤ d.a ∧
              x = d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))} ⊔
            LinearMap.range (d.detail δ).toLinearMap).map (d.map α) := by
    intro j hj hj1 hj2
    have hU := memCoarseMap hj (by linarith) (by linarith)
    rw [d.map_coarse_planeWave δ hj (by linarith) (by linarith)] at hU
    have hq : ∃ m : ℤ, (j + d.shift : ℝ) = m + α :=
      grid_add hj (m := (d.shift : ℤ)) (by push_cast; ring)
    have hV := memDetailMap (planeWaveVec (2 * d.shift) (j + d.shift))
    rw [d.map_detail_planeWave_of_mixing δ hq (by linarith) (by linarith),
      show (j + (d.shift : ℝ) - 2 * (d.shift : ℝ) + 2 * (δ : ℕ) * d.b) =
        j - d.shift + 2 * (δ : ℕ) * d.b by ring, add_sub_cancel_right] at hV
    have hE : conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
        Complex.exp (↑(d.detailPhase j) * Complex.I) = 1 := by
      rw [Complex.conj_mul', show ‖Complex.exp (↑(d.detailPhase j) * Complex.I)‖ = 1 from
        Complex.norm_exp_ofReal_mul_I _]
      simp
    have ht : (Real.cos (d.angle j) : ℂ) * (Real.cos (d.angle j) : ℂ) +
        (Real.sin (d.angle j) : ℂ) * (Real.sin (d.angle j) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        show Real.cos (d.angle j) * Real.cos (d.angle j) +
          Real.sin (d.angle j) * Real.sin (d.angle j) = 1 by
          have h := Real.cos_sq_add_sin_sq (d.angle j); rwa [pow_two, pow_two] at h]
      simp
    have ht2 : (Real.sin (d.angle j) : ℂ) * (Real.sin (d.angle j) : ℂ) +
        (Real.cos (d.angle j) : ℂ) * (Real.cos (d.angle j) : ℂ) = 1 := by
      rw [add_comm]; exact ht
    have e1 : -(Real.sin (d.angle j) : ℂ) *
        (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
          (Complex.exp (↑(d.detailPhase j) * Complex.I) * -(Real.sin (d.angle j) : ℂ))) =
        (Real.sin (d.angle j) : ℂ) * (Real.sin (d.angle j) : ℂ) := by
      rw [show -(Real.sin (d.angle j) : ℂ) *
          (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            (Complex.exp (↑(d.detailPhase j) * Complex.I) * -(Real.sin (d.angle j) : ℂ))) =
          (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            ((Real.sin (d.angle j) : ℂ) * (Real.sin (d.angle j) : ℂ)) by ring, hE, one_mul]
    have e2 : -(Real.sin (d.angle j) : ℂ) *
        (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
          (Complex.exp (↑(d.detailPhase j) * Complex.I) * (Real.cos (d.angle j) : ℂ))) =
        -((Real.cos (d.angle j) : ℂ) * (Real.sin (d.angle j) : ℂ)) := by
      rw [show -(Real.sin (d.angle j) : ℂ) *
          (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            (Complex.exp (↑(d.detailPhase j) * Complex.I) * (Real.cos (d.angle j) : ℂ))) =
          -((conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            ((Real.cos (d.angle j) : ℂ) * (Real.sin (d.angle j) : ℂ))) by ring, hE, one_mul]
    have e3 : (Real.cos (d.angle j) : ℂ) *
        (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
          (Complex.exp (↑(d.detailPhase j) * Complex.I) * -(Real.sin (d.angle j) : ℂ))) =
        -((Real.sin (d.angle j) : ℂ) * (Real.cos (d.angle j) : ℂ)) := by
      rw [show (Real.cos (d.angle j) : ℂ) *
          (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            (Complex.exp (↑(d.detailPhase j) * Complex.I) * -(Real.sin (d.angle j) : ℂ))) =
          -((conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            ((Real.sin (d.angle j) : ℂ) * (Real.cos (d.angle j) : ℂ))) by ring, hE, one_mul]
    have e4 : (Real.cos (d.angle j) : ℂ) *
        (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
          (Complex.exp (↑(d.detailPhase j) * Complex.I) * (Real.cos (d.angle j) : ℂ))) =
        (Real.cos (d.angle j) : ℂ) * (Real.cos (d.angle j) : ℂ) := by
      rw [show (Real.cos (d.angle j) : ℂ) *
          (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            (Complex.exp (↑(d.detailPhase j) * Complex.I) * (Real.cos (d.angle j) : ℂ))) =
          (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            ((Real.cos (d.angle j) : ℂ) * (Real.cos (d.angle j) : ℂ)) by ring, hE, one_mul]
    have key1 : (Real.cos (d.angle j) : ℂ) •
          ((Real.cos (d.angle j) : ℂ) •
              planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) +
            (Real.sin (d.angle j) : ℂ) •
              planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b)) +
        (-(Real.sin (d.angle j) : ℂ)) •
          (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) •
            (Complex.exp (↑(d.detailPhase j) * Complex.I) •
              (-(Real.sin (d.angle j) : ℂ) •
                  planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) +
                (Real.cos (d.angle j) : ℂ) •
                  planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b)))) =
        planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) := by
      simp only [smul_add, smul_smul]
      rw [add_add_add_comm, ← add_smul, ← add_smul, e1, e2, ht, add_neg_cancel, one_smul,
        zero_smul, add_zero]
    have key2 : (Real.sin (d.angle j) : ℂ) •
          ((Real.cos (d.angle j) : ℂ) •
              planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) +
            (Real.sin (d.angle j) : ℂ) •
              planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b)) +
        (Real.cos (d.angle j) : ℂ) •
          (conj (Complex.exp (↑(d.detailPhase j) * Complex.I)) •
            (Complex.exp (↑(d.detailPhase j) * Complex.I) •
              (-(Real.sin (d.angle j) : ℂ) •
                  planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) +
                (Real.cos (d.angle j) : ℂ) •
                  planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b)))) =
        planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b) := by
      simp only [smul_add, smul_smul]
      rw [add_add_add_comm, ← add_smul, ← add_smul, e3, e4, add_neg_cancel, ht2, zero_smul,
        one_smul, zero_add]
    refine ⟨?_, ?_⟩
    · rw [← key1]
      exact add_mem (Submodule.smul_mem _ _ hU)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hV))
    · rw [← key2]
      exact add_mem (Submodule.smul_mem _ _ hU)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hV))
  apply le_antisymm
  · rw [Submodule.map_sup]
    apply sup_le
    · rw [Submodule.map_span, Submodule.span_le]
      rintro y ⟨x, ⟨j, hjg, hj1, hj2, rfl⟩, rfl⟩
      rw [d.map_coarse_planeWave δ hjg hj1 hj2]
      exact add_mem
        (Submodule.smul_mem _ _ (memT
          (grid_add hjg (m := -(d.shift : ℤ)) (by push_cast; ring)) (by linarith) (by linarith)))
        (Submodule.smul_mem _ _ (memT
          (grid_add hjg (m := (d.shift : ℤ)) (by push_cast; ring)) (by linarith) (by linarith)))
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
      change d.map α (d.detail δ v) ∈ _
      have hv : v ∈ Submodule.span ℂ {x : EuclideanSpace ℂ (Fin (2 * d.shift)) |
          ∃ q, (∃ m : ℤ, q = m + α) ∧ -d.shift + d.width ≤ q ∧ q < d.shift + d.width ∧
            x = planeWaveVec (2 * d.shift) q} := by
        rw [d.span_detailWaves α]; exact Submodule.mem_top
      refine Submodule.span_induction (p := fun v _ ↦ d.map α (d.detail δ v) ∈
        Submodule.span ℂ {x | ∃ q, (∃ m : ℤ, q = m + α) ∧ -d.b < q ∧ q ≤ d.b ∧
          x = planeWaveVec (4 * d.b) (q + 2 * (δ : ℕ) * d.b)}) ?_ ?_ ?_ ?_ hv
      · rintro x ⟨q, hqg, hq1, hq2, rfl⟩
        by_cases hqB : q ≤ d.shift - d.width
        · rw [d.map_detail_planeWave δ hqg hq1 hqB]
          exact memT hqg (by linarith) (by linarith)
        · push Not at hqB
          rw [d.map_detail_planeWave_of_mixing δ hqg hqB hq2]
          exact Submodule.smul_mem _ _ (add_mem
            (Submodule.smul_mem _ _ (memT
              (grid_add hqg (m := -2 * (d.shift : ℤ)) (by push_cast; ring)) (by linarith)
              (by linarith)))
            (Submodule.smul_mem _ _ (memT hqg (by linarith) (by linarith))))
      · simp only [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        simp only [map_add]; exact add_mem hx hy
      · intro a x _ hx
        simp only [map_smul]; exact Submodule.smul_mem _ _ hx
  · apply Submodule.span_le.mpr
    rintro y ⟨q, hqg, hq1, hq2, rfl⟩
    by_cases h1 : q ≤ -d.shift - d.width
    · have hgj : ∃ m : ℤ, (q + d.shift : ℝ) = m + α :=
        grid_add hqg (m := (d.shift : ℤ)) (by push_cast; ring)
      have hmem := memCoarseMap hgj (by linarith) (by linarith)
      rwa [d.map_coarse_planeWave_of_le δ hgj (by linarith) (by linarith),
        add_sub_cancel_right] at hmem
    · by_cases h2 : q < -d.shift + d.width
      · have hgj : ∃ m : ℤ, (q + d.shift : ℝ) = m + α :=
          grid_add hqg (m := (d.shift : ℤ)) (by push_cast; ring)
        have hmem := (block_mem hgj (by push Not at h1; linarith) (by linarith)).1
        rwa [add_sub_cancel_right] at hmem
      · by_cases h3 : q ≤ d.shift - d.width
        · have hmem := memDetailMap (planeWaveVec (2 * d.shift) q)
          rwa [d.map_detail_planeWave δ hqg (by push Not at h2; linarith) h3] at hmem
        · by_cases h4 : q < d.shift + d.width
          · have hgj : ∃ m : ℤ, (q - d.shift : ℝ) = m + α :=
              grid_add hqg (m := -(d.shift : ℤ)) (by push_cast; ring)
            have hmem := (block_mem hgj (by push Not at h3; linarith) (by linarith)).2
            rwa [sub_add_cancel] at hmem
          · have hgj : ∃ m : ℤ, (q - d.shift : ℝ) = m + α :=
              grid_add hqg (m := -(d.shift : ℤ)) (by push_cast; ring)
            have hmem := memCoarseMap hgj (by linarith) (by linarith)
            rwa [d.map_coarse_planeWave_of_ge δ hgj (by push Not at h4; linarith) (by linarith),
              sub_add_cancel] at hmem

end CftAnyons.RatioBank
