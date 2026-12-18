/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BankWindows
public import CftAnyons.ForMathlib.IntegralTranslateSum
public import CftAnyons.Results.Modes.RatioBankKernel.Common
public import CftAnyons.Results.Modes.RatioBankRules

/-! # The real-label Fourier integrals of the ratio bank -/

@[expose] public section

open scoped InnerProductSpace Real ComplexConjugate BigOperators
open Complex Set MeasureTheory

namespace CftAnyons.RatioBank

local notation "phase" => fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)

variable (d : RatioBank)

private theorem exists_slot_period (n : ℕ) [NeZero n] (x : ℤ) :
    ∃ (u : Fin n) (m : ℤ), x = (u : ℕ) + (n : ℤ) * m := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  let u : Fin n := ⟨(x % n).toNat, by have := Int.emod_lt_of_pos x hn; omega⟩
  refine ⟨u, x / n, ?_⟩
  change x = (((x % n).toNat : ℕ) : ℤ) + (n : ℤ) * (x / n)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
  exact (Int.emod_add_mul_ediv x n).symm

private theorem coarse_single (x : Fin (4 * d.a)) :
    d.coarse (EuclideanSpace.single x 1) = EuclideanSpace.single (.inl x) 1 := by
  ext (i | i | i) <;> simp [d.coarse_apply, PiLp.single_apply, Pi.single_apply]

private theorem wave_pair (n M : ℕ) (j k : ℝ) (x y : ℤ) (c : ℂ) :
    c * planeWave M k y * conj (planeWave n j x) =
      (↑((√((n : ℝ) * M))⁻¹) : ℂ) *
        (c * phase (2 * π * k * y / M) * phase (-(2 * π * j * x / n))) := by
  simp only [planeWave, map_mul, conj_ofReal, ← exp_conj, conj_I, mul_neg,
    Real.sqrt_mul (Nat.cast_nonneg n), mul_inv_rev, ofReal_mul, ofReal_neg]
  ring_nf

private theorem integrable_mul_phase {f : ℝ → ℂ} (hf : Integrable f) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable (fun j ↦ f j * phase (g j)) :=
  hf.mul_bdd
    (continuous_exp.comp ((continuous_ofReal.comp hg).mul continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun j ↦ (norm_exp_ofReal_mul_I (g j)).le)

private noncomputable def coarseCoeff (j : ℝ) : Fin 3 → ℂ :=
  ![d.windowPlus j, d.windowMinus j, d.windowMinus (j - 4 * d.a)]

private def coarseOffset : Fin 3 → ℤ :=
  ![d.shift, -d.shift, -4 * d.a - d.shift]

private theorem coarse_wave_sum {α j : ℝ} (hj : ∃ t : ℤ, j = t + α)
    (hj₀ : -d.a < j) (hj₁ : j ≤ 3 * d.a) :
    d.map α (d.coarse (planeWaveVec (4 * d.a) j)) =
      ∑ r : Fin 3, d.coarseCoeff j r • planeWaveVec (4 * d.b) (j + d.coarseOffset r) := by
  rw [Fin.sum_univ_three]
  change _ = (d.windowPlus j : ℂ) • planeWaveVec _ (j + ((d.shift : ℤ) : ℝ)) +
    (d.windowMinus j : ℂ) • planeWaveVec _ (j + ((-(d.shift : ℤ) : ℤ) : ℝ)) +
    (d.windowMinus (j - 4 * d.a) : ℂ) •
      planeWaveVec _ (j + ((-4 * (d.a : ℤ) - d.shift : ℤ) : ℝ))
  push_cast
  have hw : d.width < d.a := by linarith [d.width_lt_a, d.width_pos]
  have hw₀ (s : ℝ) (hs : s ≤ d.a) : d.windowPlus s = Real.sin (d.angle s) := by
    simp [windowPlus, d.angle_of_le (show s - 2 * d.a ≤ -d.width by linarith)]
  have hw₁ (s : ℝ) (hs : d.a < s) : d.windowPlus s = Real.cos (d.angle (s - 2 * d.a)) := by
    simp [windowPlus, d.angle_of_ge (show d.width ≤ s by linarith)]
  have hc : (d.shift : ℝ) = d.b - d.a := d.cast_shift
  by_cases h : j ≤ d.a
  · have hm : d.windowMinus j = Real.cos (d.angle j) := by
      unfold windowMinus
      rw [hw₁ _ (by linarith), add_sub_cancel_right]
    have hz : d.windowMinus (j - 4 * d.a) = 0 := by
      apply d.windowPlus_eq_zero_of_le
      linarith
    have hr := d.map_coarse_planeWave 0 hj hj₀ h
    rw [hw₀ _ h, hm, hz]
    simpa [sub_eq_add_neg, add_comm] using hr
  · let p : ℝ := j - 2 * d.a
    have hp : ∃ t : ℤ, p = t + α := by
      obtain ⟨t, ht⟩ := hj
      refine ⟨t - 2 * d.a, ?_⟩
      dsimp [p]
      push_cast
      linarith
    have hr := d.map_coarse_planeWave 1 hp (by dsimp [p]; linarith) (by dsimp [p]; linarith)
    have hinput : p + 2 * ((1 : Fin 2) : ℕ) * d.a = j := by simp [p]
    have hk₀ : p - d.shift + 2 * ((1 : Fin 2) : ℕ) * d.b = j + d.shift := by
      simp [p]
      linarith
    have hk₁ : p + d.shift + 2 * ((1 : Fin 2) : ℕ) * d.b =
        j + (-4 * (d.a : ℝ) - d.shift) + (4 * d.b : ℕ) := by
      simp only [p, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hpv : planeWaveVec (4 * d.b) (j + (-4 * (d.a : ℝ) - d.shift) + (4 * d.b : ℕ)) =
        planeWaveVec (4 * d.b) (j + (-4 * (d.a : ℝ) - d.shift)) :=
      PiLp.ext fun z ↦ (Modes.planeWave_add_period (4 * d.b) _ z).2
    rw [hinput, hk₀, hk₁, hpv] at hr
    have hz : d.windowMinus j = 0 := by
      apply d.windowPlus_eq_zero_of_ge
      linarith
    have hm : d.windowMinus (j - 4 * d.a) = Real.sin (d.angle p) := by
      unfold windowMinus
      rw [show j - 4 * d.a + 2 * d.a = p by dsimp [p]; ring]
      exact hw₀ p (by dsimp [p]; linarith)
    simpa [hw₁ _ (lt_of_not_ge h), hz, hm, p] using hr

private theorem coarse_kernel_wave (y x : ℤ) :
    lineKernel d y (bankCoarseSite d.a d.b x) =
      ∫ α in 0..1, ∑ i : Fin (4 * d.a), ∑ r : Fin 3,
        let j : ℝ := -(d.a : ℝ) + i.val + α;
        d.coarseCoeff j r * planeWave (4 * d.b) (j + d.coarseOffset r) y *
          conj (planeWave (4 * d.a) j x) := by
  obtain ⟨v, m', rfl⟩ := exists_slot_period (4 * d.b) y
  obtain ⟨u, m, rfl⟩ := exists_slot_period (4 * d.a) x
  let s : Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift) := .inl u
  have hz : bankCoarseSite d.a d.b ((u : ℕ) + (4 * d.a : ℕ) * m) =
      ((bankLayout d.a d.b d.one_le_a d.a_lt_b s : ℕ) : ℤ) + (4 * d.b : ℕ) * m := by
    calc
      bankCoarseSite d.a d.b ((u : ℕ) + (4 * d.a : ℕ) * m) =
          bankCoarseSite d.a d.b u + (4 * d.b : ℕ) * m := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using bankCoarseSite_add_period
          (b := d.b) d.one_le_a (u : ℕ) m
      _ = _ := congrArg (· + (4 * d.b : ℕ) * m)
        (bankLayout_inl d.one_le_a d.a_lt_b u).symm
  rw [hz]
  have hK := d.lineKernel_eq_integral_wave_sum d.coarse u s (d.coarse_single u) v m' m
    (-d.a) d.coarseCoeff (fun j r ↦ j + d.coarseOffset r)
    (fun α i r ↦ ⟨-d.a + i.val + d.coarseOffset r, by push_cast; ring⟩)
    (fun α hα i ↦ by
      have hi : (i.val : ℝ) + 1 ≤ 4 * d.a := by
        exact_mod_cast Nat.succ_le_of_lt i.isLt
      apply d.coarse_wave_sum
      · exact ⟨-d.a + i.val, by push_cast; rfl⟩
      · have : (0 : ℝ) ≤ i.val := by positivity
        push_cast
        linarith [hα.1]
      · push_cast
        linarith [hα.2])
  rw [hK]
  apply intervalIntegral.integral_congr
  intro α _
  simp only [Int.cast_neg, Int.cast_natCast]

/-- The line kernel on a coarse slot is the Fourier integral of the two coarse windows.
`module: ratio-bank-kernel.coarse` -/
theorem lineKernel_coarse (hG : Measurable d.G) (y x : ℤ) :
    lineKernel d y (bankCoarseSite d.a d.b x) =
      (↑((√((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹) : ℂ) *
        ∫ j, (d.windowPlus j * phase (2 * π * (j + d.shift) * y / (4 * d.b)) +
            d.windowMinus j * phase (2 * π * (j - d.shift) * y / (4 * d.b))) *
          phase (-(2 * π * j * x / (4 * d.a))) := by
  let fp (j : ℝ) : ℂ := d.windowPlus j * phase (2 * π * (j + d.shift) * y / (4 * d.b)) *
    phase (-(2 * π * j * x / (4 * d.a)))
  let fm (j : ℝ) : ℂ := d.windowMinus j * phase (2 * π * (j - d.shift) * y / (4 * d.b)) *
    phase (-(2 * π * j * x / (4 * d.a)))
  let f : Fin 3 → ℝ → ℂ := ![fp, fm, fm]
  let s : Fin 3 → ℝ := ![-d.a, -d.a, -5 * d.a]
  have hfp : Integrable fp := integrable_mul_phase
    (integrable_mul_phase (d.integrable_windowPlus hG) (by fun_prop)) (by fun_prop)
  have hfm : Integrable fm := integrable_mul_phase
    (integrable_mul_phase (d.integrable_windowMinus hG) (by fun_prop)) (by fun_prop)
  have hf (r : Fin 3) : Integrable (f r) := by
    fin_cases r
    · exact hfp
    · exact hfm
    · exact hfm
  let C : ℂ := ↑((√((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹)
  have hphase (j : ℝ) : planeWave (4 * d.a) j x = planeWave (4 * d.a) (j - 4 * d.a) x := by
    have hh := (Modes.planeWave_add_period (4 * d.a) (j - 4 * d.a) x).2
    simpa [Nat.cast_mul] using hh
  have he (α : ℝ) (i : Fin (4 * d.a)) (r : Fin 3) :
      let j : ℝ := -(d.a : ℝ) + i.val + α;
      d.coarseCoeff j r * planeWave (4 * d.b) (j + d.coarseOffset r) y *
          conj (planeWave (4 * d.a) j x) =
        C * f r (s r + i.val + α) := by
    dsimp only
    fin_cases r
    · simp [wave_pair, coarseCoeff, coarseOffset, C, f, s, fp, Nat.cast_mul]
    · simp [wave_pair, coarseCoeff, coarseOffset, C, f, s, fm, Nat.cast_mul, sub_eq_add_neg]
    · rw [hphase]
      have harg : -(d.a : ℝ) + i.val + α - 4 * d.a = -5 * d.a + i.val + α := by ring
      have hlabel : -(d.a : ℝ) + i.val + α + ((d.coarseOffset (2 : Fin 3) : ℤ) : ℝ) =
          (-5 * (d.a : ℝ) + i.val + α) - d.shift := by
        simp [coarseOffset]
        ring
      change ↑(d.windowMinus (-(d.a : ℝ) + i.val + α - 4 * d.a)) *
        planeWave (4 * d.b) (-(d.a : ℝ) + i.val + α + (d.coarseOffset 2 : ℝ)) y *
          conj (planeWave (4 * d.a) (-(d.a : ℝ) + i.val + α - 4 * d.a) x) =
        C * fm (-5 * d.a + i.val + α)
      simp [wave_pair, hlabel, harg, C, fm, Nat.cast_mul]
  rw [d.coarse_kernel_wave]
  have H :
      (∫ α in 0..1, ∑ i : Fin (4 * d.a), ∑ r : Fin 3,
        let j : ℝ := -(d.a : ℝ) + i.val + α;
        d.coarseCoeff j r * planeWave (4 * d.b) (j + d.coarseOffset r) y *
          conj (planeWave (4 * d.a) j x)) =
        C * ∑ r, ∫ j in s r..s r + (4 * d.a : ℕ), f r j := by
    simp_rw [he, ← Finset.mul_sum]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sum_family_unit_translates
      f hf s (4 * d.a)]
  clear he
  rw [H]
  congr 1
  have ha : (0 : ℝ) < d.a := by exact_mod_cast NeZero.pos d.a
  have hw : d.width < d.a := by linarith [d.width_lt_a, d.width_pos]
  have hp : (∫ j in -(d.a : ℝ)..3 * d.a, fp j) = ∫ j, fp j := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro j hj
    refine ⟨?_, ?_⟩
    · by_contra! h
      exact hj (by simp [fp, d.windowPlus_eq_zero_of_le (by linarith : j ≤ -d.width)])
    · by_contra! h
      exact hj (by simp [fp, d.windowPlus_eq_zero_of_ge (by linarith : 2 * d.a + d.width ≤ j)])
  have hm : (∫ j in -5 * (d.a : ℝ)..3 * d.a, fm j) = ∫ j, fm j := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro j hj
    refine ⟨?_, ?_⟩
    · by_contra! h
      exact hj (by simp [fm, windowMinus,
        d.windowPlus_eq_zero_of_le (by linarith : j + 2 * d.a ≤ -d.width)])
    · by_contra! h
      exact hj (by simp [fm, windowMinus,
        d.windowPlus_eq_zero_of_ge (by linarith : 2 * d.a + d.width ≤ j + 2 * d.a)])
  have h0 : -(d.a : ℝ) + (4 * d.a : ℕ) = 3 * d.a := by push_cast; ring
  have h1 : -5 * (d.a : ℝ) + (4 * d.a : ℕ) = -d.a := by push_cast; ring
  simp only [Fin.sum_univ_three, s, f, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h0, h1, hp]
  rw [add_right_comm, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals hfm.intervalIntegrable hfm.intervalIntegrable,
    hm, ← integral_add hfp hfm]
  simp only [fp, fm, add_mul]

private theorem detail_exp_of_ge {q : ℝ} (hq : d.width ≤ q) :
    phase (d.detailPhase q) = -1 := by
  have hs (n : ℕ) : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with h | h <;> simp [pow_succ, h]
  have hG : d.G (q / d.width) = 1 :=
    d.isSymmetricTransition.eq_one ((le_div_iff₀ d.width_pos).mpr (by simpa using hq))
  rcases hs (d.shift + 1) with h | h
  · simp [detailPhase, hG, h, exp_pi_mul_I]
  · simp [detailPhase, hG, h, mul_neg]

private theorem detail_window_lower {q : ℝ} (hq : q ≤ d.shift - d.width) :
    d.windowDetail q = -phase (d.detailPhase (q + d.shift)) *
      Real.sin (d.angle (q + d.shift)) := by
  have h : q - d.shift ≤ -d.width := by linarith
  simp [windowDetail, d.detailPhase_of_le h, d.angle_of_le h]

private theorem detail_window_upper {q : ℝ} (hq : -d.shift + d.width ≤ q) :
    d.windowDetail q = phase (d.detailPhase (q - d.shift)) *
      Real.cos (d.angle (q - d.shift)) := by
  have h : d.width ≤ q + d.shift := by linarith
  simp [windowDetail, d.detail_exp_of_ge h, d.angle_of_ge h]

private def detailOffset : Fin 3 → ℤ :=
  ![0, -2 * d.shift, 2 * d.shift]

private theorem detail_wave_sum (δ : Fin 2) {α q : ℝ} (hq : ∃ t : ℤ, q = t + α)
    (hq₀ : -d.shift < q) (hq₁ : q ≤ d.shift) :
    d.map α (d.detail δ (planeWaveVec (2 * d.shift) q)) =
      ∑ r : Fin 3, d.windowDetail (q + d.detailOffset r) •
        planeWaveVec (4 * d.b) ((q + d.detailOffset r) + 2 * (δ : ℕ) * d.b) := by
  have hw : d.width < d.shift := by linarith [d.width_lt_shift, d.width_pos]
  have hw₀ := d.width_pos
  rw [Fin.sum_univ_three]
  change _ = d.windowDetail (q + (0 : ℤ)) •
    planeWaveVec _ (q + (0 : ℤ) + 2 * (δ : ℕ) * d.b) +
    d.windowDetail (q + ((-2 * (d.shift : ℤ) : ℤ) : ℝ)) •
      planeWaveVec _ (q + ((-2 * (d.shift : ℤ) : ℤ) : ℝ) + 2 * (δ : ℕ) * d.b) +
    d.windowDetail (q + ((2 * (d.shift : ℤ) : ℤ) : ℝ)) •
      planeWaveVec _ (q + ((2 * (d.shift : ℤ) : ℤ) : ℝ) + 2 * (δ : ℕ) * d.b)
  push_cast
  simp only [add_zero]
  by_cases hlo : q < -d.shift + d.width
  · let Q : ℝ := q + 2 * d.shift
    have hQ : ∃ t : ℤ, Q = t + α := by
      obtain ⟨t, ht⟩ := hq
      exact ⟨t + 2 * d.shift, by push_cast; dsimp [Q]; linarith⟩
    have hm := d.map_detail_planeWave_of_mixing δ hQ (by dsimp [Q]; linarith)
      (by dsimp [Q]; linarith)
    have hvec : planeWaveVec (2 * d.shift) Q = planeWaveVec (2 * d.shift) q := by
      apply PiLp.ext
      intro i
      simpa [Q, Nat.cast_mul] using (Modes.planeWave_add_period (2 * d.shift) q i).2
    rw [hvec] at hm
    rw [d.detail_window_lower (by linarith : q ≤ d.shift - d.width),
      d.detail_window_upper (by linarith : -d.shift + d.width ≤ q + 2 * d.shift),
      d.windowDetail_eq_zero_of_le (by linarith : q + -2 * d.shift ≤ -d.shift - d.width),
      zero_smul, add_zero]
    rw [smul_add, smul_smul, smul_smul] at hm
    have h₀ : Q - d.shift = q + d.shift := by dsimp [Q]; ring
    have h₁ : Q - 2 * d.shift = q := by dsimp [Q]; ring
    rw [h₀, h₁] at hm
    rw [show (q + 2 * d.shift) - d.shift = q + d.shift by ring]
    simpa [Q, neg_mul, mul_neg] using hm
  · by_cases hhi : q ≤ d.shift - d.width
    · have hq' := le_of_not_gt hlo
      rw [d.map_detail_planeWave δ hq hq' hhi, d.detail_window_upper hq',
        d.detailPhase_of_le (by linarith : q - d.shift ≤ -d.width),
        d.angle_of_le (by linarith : q - d.shift ≤ -d.width),
        d.windowDetail_eq_zero_of_le (by linarith : q + -2 * d.shift ≤ -d.shift - d.width),
        d.windowDetail_eq_zero_of_ge (by linarith : d.shift + d.width ≤ q + 2 * d.shift)]
      simp
    · rw [d.map_detail_planeWave_of_mixing δ hq (lt_of_not_ge hhi) (by linarith),
        d.detail_window_upper (le_of_not_gt hlo),
        d.detail_window_lower (by linarith : q + -2 * d.shift ≤ d.shift - d.width),
        d.windowDetail_eq_zero_of_ge (by linarith : d.shift + d.width ≤ q + 2 * d.shift),
        zero_smul, add_zero, smul_add, smul_smul, smul_smul]
      rw [show q + -2 * d.shift + d.shift = q - d.shift by ring]
      simp only [sub_eq_add_neg, neg_mul, mul_neg, add_comm]

private theorem detail_kernel_wave (δ : Fin 2) (y x : ℤ) :
    lineKernel d y (bankDetailSite d.a d.b δ x) =
      ∫ α in 0..1, ∑ i : Fin (2 * d.shift), ∑ r : Fin 3,
        let q : ℝ := -(d.shift : ℝ) + i.val + α;
        let p := q + d.detailOffset r;
        d.windowDetail p * planeWave (4 * d.b) (p + 2 * (δ : ℕ) * d.b) y *
          conj (planeWave (2 * d.shift) q x) := by
  obtain ⟨v, m', rfl⟩ := exists_slot_period (4 * d.b) y
  obtain ⟨u, m, rfl⟩ := exists_slot_period (2 * d.shift) x
  have hD : (d.shift : ℤ) = d.b - d.a := Nat.cast_sub d.a_lt_b.le
  let s : Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift) :=
    if δ = 0 then .inr (.inl u) else .inr (.inr u)
  have he : d.detail δ (EuclideanSpace.single u 1) = EuclideanSpace.single s 1 := by
    fin_cases δ
    · ext (j | j | j) <;> simp [s, d.detail_zero_apply, PiLp.single_apply, Pi.single_apply]
    · ext (j | j | j) <;> simp [s, d.detail_one_apply, PiLp.single_apply, Pi.single_apply]
  have hz : bankDetailSite d.a d.b δ ((u : ℕ) + (2 * d.shift : ℕ) * m) =
      ((bankLayout d.a d.b d.one_le_a d.a_lt_b s : ℕ) : ℤ) + (4 * d.b : ℕ) * m := by
    push_cast
    rw [hD, bankDetailSite_add_period d.a_lt_b]
    fin_cases δ
    · exact congrArg (· + (4 * (d.b : ℤ)) * m)
        (bankLayout_inr_inl d.one_le_a d.a_lt_b u).symm
    · exact congrArg (· + (4 * (d.b : ℤ)) * m)
        (bankLayout_inr_inr d.one_le_a d.a_lt_b u).symm
  rw [hz]
  simpa only [Int.cast_neg, Int.cast_natCast] using
    d.lineKernel_eq_integral_wave_sum (d.detail δ) u s he v m' m
    (-d.shift) (fun q r ↦ d.windowDetail (q + d.detailOffset r))
    (fun q r ↦ q + d.detailOffset r + 2 * (δ : ℕ) * d.b)
    (fun α i r ↦ ⟨-d.shift + i.val + d.detailOffset r + 2 * (δ : ℕ) * d.b, by
      push_cast; ring⟩)
    (fun α hα i ↦ by
      have hi : (i.val : ℝ) + 1 ≤ 2 * d.shift := by
        exact_mod_cast Nat.succ_le_of_lt i.isLt
      apply d.detail_wave_sum δ
      · exact ⟨-d.shift + i.val, by push_cast; rfl⟩
      · have : (0 : ℝ) ≤ i.val := by positivity
        push_cast
        linarith [hα.1]
      · push_cast
        linarith [hα.2])

private theorem detail_phase_pair (δ : Fin 2) (q : ℝ) (y x : ℤ) :
    phase (2 * π * (q + 2 * (δ : ℕ) * d.b) * y / (4 * d.b)) *
        phase (-(2 * π * q * x / (2 * d.shift))) =
      (-1 : ℂ) ^ ((δ : ℕ) * y : ℤ) *
        phase (2 * π * q * ((y : ℝ) / (4 * d.b) - (x : ℝ) / (2 * d.shift))) := by
  have hb : (d.b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d.b
  have hD : (d.shift : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d.shift
  have h :
      2 * π * (q + 2 * (δ : ℕ) * d.b) * y / (4 * d.b) -
          2 * π * q * x / (2 * d.shift) =
        ((δ : ℕ) * y : ℤ) * π +
          2 * π * q * ((y : ℝ) / (4 * d.b) - (x : ℝ) / (2 * d.shift)) := by
    push_cast
    field_simp
    ring
  dsimp only
  rw [← exp_add]
  simp only [← add_mul, ← ofReal_add]
  rw [show (2 * π * (q + 2 * (δ : ℕ) * d.b) * y / (4 * d.b) +
      -(2 * π * q * x / (2 * d.shift))) = _ from h]
  rw [ofReal_add, add_mul, exp_add]
  congr 1
  push_cast
  rw [mul_assoc]
  simpa only [Int.cast_mul, Int.cast_natCast, exp_pi_mul_I] using
    exp_int_mul (π * I) ((δ : ℕ) * y : ℤ)

/-- The line kernel on either detail ring is the Fourier integral of the detail window, with
the sign of the ring's half-period shift. `module: ratio-bank-kernel.detail` -/
theorem lineKernel_detail (hG : Measurable d.G) (δ : Fin 2) (y u : ℤ) :
    lineKernel d y (bankDetailSite d.a d.b δ u) =
      ((-1 : ℂ) ^ ((δ : ℕ) * y : ℤ) / (↑√((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))) : ℂ)) *
        ∫ q, d.windowDetail q *
          phase (2 * π * q * ((y : ℝ) / (4 * d.b) - (u : ℝ) / (2 * d.shift))) := by
  let f (q : ℝ) : ℂ := d.windowDetail q *
    phase (2 * π * q * ((y : ℝ) / (4 * d.b) - (u : ℝ) / (2 * d.shift)))
  let s : Fin 3 → ℝ := ![-d.shift, -3 * d.shift, d.shift]
  let C : ℂ := (-1 : ℂ) ^ ((δ : ℕ) * y : ℤ) /
    (↑√((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))) : ℂ)
  have hf : Integrable f := integrable_mul_phase (d.integrable_windowDetail hG) (by fun_prop)
  have hp (q : ℝ) (r : Fin 3) :
      planeWave (2 * d.shift) q u = planeWave (2 * d.shift) (q + d.detailOffset r) u := by
    fin_cases r
    · simp [detailOffset]
    · have h := (Modes.planeWave_add_period (2 * d.shift) (q - 2 * d.shift) u).2
      simpa [detailOffset, Nat.cast_mul, sub_eq_add_neg] using h
    · simpa [detailOffset, Nat.cast_mul] using
        (Modes.planeWave_add_period (2 * d.shift) q u).2.symm
  have he (α : ℝ) (i : Fin (2 * d.shift)) (r : Fin 3) :
      let q : ℝ := -(d.shift : ℝ) + i.val + α;
      let p := q + d.detailOffset r;
      d.windowDetail p * planeWave (4 * d.b) (p + 2 * (δ : ℕ) * d.b) y *
          conj (planeWave (2 * d.shift) q u) =
        C * f (s r + i.val + α) := by
    let q : ℝ := -(d.shift : ℝ) + i.val + α
    let p : ℝ := q + d.detailOffset r
    change d.windowDetail p * planeWave (4 * d.b) (p + 2 * (δ : ℕ) * d.b) y *
      conj (planeWave (2 * d.shift) q u) = _
    rw [hp q r, wave_pair]
    have harg : p = s r + i.val + α := by
      fin_cases r <;> simp [p, q, detailOffset, s] <;> ring
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [show q + (d.detailOffset r : ℝ) = p from rfl, mul_assoc (d.windowDetail p),
      d.detail_phase_pair δ p y u]
    rw [← harg]
    simp only [C, f, div_eq_mul_inv, ofReal_inv]
    ring
  rw [d.detail_kernel_wave]
  simp_rw [he, ← Finset.mul_sum]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sum_family_unit_translates (fun _ ↦ f) (fun _ ↦ hf) s (2 * d.shift)]
  change C * (∑ r : Fin 3, ∫ q in s r..s r + (2 * d.shift : ℕ), f q) = C * ∫ q, f q
  congr 1
  have hD : (0 : ℝ) < d.shift := by exact_mod_cast NeZero.pos d.shift
  have hw : d.width < d.shift := by linarith [d.width_lt_shift, d.width_pos]
  have hI : (∫ q in -3 * (d.shift : ℝ)..3 * d.shift, f q) = ∫ q, f q := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro q hq
    refine ⟨?_, ?_⟩
    · by_contra! h
      exact hq (by simp [f, d.windowDetail_eq_zero_of_le
        (by linarith : q ≤ -d.shift - d.width)])
    · by_contra! h
      exact hq (by simp [f, d.windowDetail_eq_zero_of_ge
        (by linarith : d.shift + d.width ≤ q)])
  have h0 : -(d.shift : ℝ) + (2 * d.shift : ℕ) = d.shift := by push_cast; ring
  have h1 : -3 * (d.shift : ℝ) + (2 * d.shift : ℕ) = -d.shift := by push_cast; ring
  have h2 : (d.shift : ℝ) + (2 * d.shift : ℕ) = 3 * d.shift := by push_cast; ring
  simp only [Fin.sum_univ_three, s, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2]
  rw [add_comm (∫ q in -(d.shift : ℝ)..d.shift, f q),
    intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable,
    intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable,
    hI]

end CftAnyons.RatioBank
