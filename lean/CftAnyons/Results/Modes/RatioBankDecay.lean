/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.RpowSubadditive
public import CftAnyons.Results.Modes.RatioBankDecay.Fourier
public import CftAnyons.Results.Modes.RatioBankDecay.Slots
public import CftAnyons.Results.Modes.RatioBankKernel

/-! # Stretched exponential decay of the line kernel

The line kernel of a ratio bank whose transition satisfies the Gevrey Fourier
bound decays like `C * exp (-c * |y - z| ^ (1 / s₀))`, with constants depending
only on `s₀, F, κ, δ, Cr` on a compact ratio range `1 + δ ≤ b / a ≤ Cr`.
`module: ratio-bank-decay.decay` -/

@[expose] public section

open scoped Real ContDiff FourierTransform Topology
open Filter MeasureTheory Set

namespace CftAnyons.RatioBank

variable (d : RatioBank)

private theorem integrable_mul_phase {f : ℝ → ℂ} (hf : Integrable f volume)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun j ↦ f j * Complex.exp ((g j : ℂ) * Complex.I)) volume :=
  hf.mul_bdd
    (by fun_prop : Continuous (fun j ↦ Complex.exp ((g j : ℂ) * Complex.I))).aestronglyMeasurable
    (ae_of_all _ fun j ↦ (Complex.norm_exp_ofReal_mul_I (g j)).le)

/-- The line kernel has stretched exponential decay, uniformly on compact
ratio ranges. `module: ratio-bank-decay.decay` -/
theorem lineKernel_decay (s₀ F κ δ Cr : ℝ) (hs : 1 < s₀) (hF : 0 < F) (hκ : 0 < κ)
    (hδ : 0 < δ) (hCr : 1 + δ ≤ Cr) :
    ∃ c > 0, ∃ C > 0, ∀ (d : RatioBank) (_hG : GevreyFourierBound d.G s₀ F κ)
      (_hr : 1 + δ ≤ (d.b : ℝ) / d.a ∧ (d.b : ℝ) / d.a ≤ Cr) (y z : ℤ),
      ‖lineKernel d y z‖ ≤ C * Real.exp (-c * |(y : ℝ) - z| ^ (1 / s₀)) := by
  set p : ℝ := 1 / s₀ with hp_def
  set B : ℝ := (1 + δ) / δ with hB_def
  set L : ℝ := δ / (16 * Cr * (1 + δ)) with hL_def
  set K : ℝ := max (max 4 (3 * (Cr - 1))) (6 + 2 * B) with hK_def
  set c : ℝ := κ * L ^ p with hc_def
  set A0 : ℝ := max (max (Real.exp c) (2 * F / π * Real.sqrt Cr))
    (F / π * Real.sqrt (2 * B)) with hA0_def
  set C : ℝ := A0 * Real.exp (c * K ^ p) with hC_def
  have hs0 : 0 < s₀ := by linarith
  have hCrpos : 0 < Cr := by linarith
  have hp0 : 0 < p := by
    rw [hp_def]
    positivity
  have hp1 : p < 1 := by
    rw [hp_def, div_lt_one hs0]
    exact hs
  have hB : 0 < B := by
    rw [hB_def]
    exact div_pos (by linarith) hδ
  have hL : 0 < L := by
    rw [hL_def]
    positivity
  have hK4 : 4 ≤ K := le_max_of_le_left (le_max_left _ _)
  have hKCr : 3 * (Cr - 1) ≤ K := le_max_of_le_left (le_max_right _ _)
  have hKB : 6 + 2 * B ≤ K := le_max_right _ _
  have hK : 0 < K := by linarith
  have hc : 0 < c := mul_pos hκ (Real.rpow_pos_of_pos hL p)
  have hA01 : Real.exp c ≤ A0 := le_max_of_le_left (le_max_left _ _)
  have hA02 : 2 * F / π * Real.sqrt Cr ≤ A0 := le_max_of_le_left (le_max_right _ _)
  have hA03 : F / π * Real.sqrt (2 * B) ≤ A0 := le_max_right _ _
  have hA0pos : 0 < A0 := lt_of_lt_of_le (Real.exp_pos c) hA01
  have hCpos : 0 < C := by
    rw [hC_def]
    positivity
  refine ⟨c, hc, C, hCpos, ?_⟩
  intro d hG hr y z
  have hGmeas : Measurable d.G := hG.1.continuous.measurable
  have hwidth : L ≤ d.width / (4 * d.b) := d.width_div_four_b_ge hδ hCr hr
  have hbD : (d.b : ℝ) / d.shift ≤ B := d.b_div_shift_le hδ hr.1
  have hmain : ∃ Δ : ℝ, ‖lineKernel d y z‖ ≤ A0 * Real.exp (-c * |Δ| ^ p) ∧
      |(y : ℝ) - (z : ℝ)| ≤ |Δ| + K := by
    rcases d.exists_slot_site z with ⟨x, hzx⟩ | ⟨δr, u, hzu⟩
    · set Δ : ℝ := (y : ℝ) - (4 * (d.b : ℝ)) * (x : ℝ) / (4 * (d.a : ℝ)) with hΔ_def
      refine ⟨Δ, ?_, ?_⟩
      · by_cases hΔ1 : 1 ≤ |Δ|
        · have ha0 : (d.a : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d.a
          have hb0 : (d.b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d.b
          have hΔpos : (0 : ℝ) < |Δ| := lt_of_lt_of_le (by norm_num) hΔ1
          have hΔne : Δ ≠ 0 := abs_pos.mp hΔpos
          set ξ : ℝ := (x : ℝ) / (4 * d.a) - (y : ℝ) / (4 * d.b) with hξ_def
          have hξeq : ξ = -Δ / (4 * (d.b : ℝ)) := by
            rw [hξ_def, hΔ_def]
            field_simp
            ring
          have hξne : ξ ≠ 0 := by
            rw [hξeq]
            exact div_ne_zero (neg_ne_zero.mpr hΔne) (by positivity)
          have hξabs : |ξ| = |Δ| / (4 * (d.b : ℝ)) := by
            rw [hξeq, abs_div, abs_neg]
            congr 1
            exact abs_of_pos (by positivity)
          have hker := d.lineKernel_coarse hGmeas y x
          have hint1 := integrable_mul_phase
            (integrable_mul_phase (d.integrable_windowPlus hGmeas)
              (g := fun j ↦ 2 * π * (j + d.shift) * y / (4 * d.b)) (by fun_prop))
            (g := fun j ↦ -(2 * π * j * x / (4 * d.a))) (by fun_prop)
          have hint2 := integrable_mul_phase
            (integrable_mul_phase (d.integrable_windowMinus hGmeas)
              (g := fun j ↦ 2 * π * (j - d.shift) * y / (4 * d.b)) (by fun_prop))
            (g := fun j ↦ -(2 * π * j * x / (4 * d.a))) (by fun_prop)
          have hplus : (∫ j, (d.windowPlus j : ℂ) *
                Complex.exp (((2 * π * (j + d.shift) * y / (4 * d.b) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-(2 * π * j * x / (4 * d.a)) : ℝ) : ℂ) * Complex.I)) =
              Complex.exp (((2 * π * d.shift * y / (4 * d.b) : ℝ) : ℂ) * Complex.I) *
                𝓕 (fun j ↦ (d.windowPlus j : ℂ)) ξ := by
            apply Real.integral_mul_exp_mul_exp
            intro j
            rw [hξ_def]
            field_simp
            ring
          have hminus : (∫ j, (d.windowMinus j : ℂ) *
                Complex.exp (((2 * π * (j - d.shift) * y / (4 * d.b) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-(2 * π * j * x / (4 * d.a)) : ℝ) : ℂ) * Complex.I)) =
              Complex.exp (((-(2 * π * d.shift * y / (4 * d.b)) : ℝ) : ℂ) * Complex.I) *
                𝓕 (fun j ↦ (d.windowMinus j : ℂ)) ξ := by
            apply Real.integral_mul_exp_mul_exp
            intro j
            rw [hξ_def]
            field_simp
            ring
          have hint_eq : (∫ j, ((d.windowPlus j : ℂ) *
                  Complex.exp (((2 * π * (j + d.shift) * y / (4 * d.b) : ℝ) : ℂ) * Complex.I) +
                  (d.windowMinus j : ℂ) *
                  Complex.exp (((2 * π * (j - d.shift) * y / (4 * d.b) : ℝ) : ℂ) * Complex.I)) *
                Complex.exp (((-(2 * π * j * x / (4 * d.a)) : ℝ) : ℂ) * Complex.I)) =
              Complex.exp (((2 * π * d.shift * y / (4 * d.b) : ℝ) : ℂ) * Complex.I) *
                  𝓕 (fun j ↦ (d.windowPlus j : ℂ)) ξ +
                Complex.exp (((-(2 * π * d.shift * y / (4 * d.b)) : ℝ) : ℂ) * Complex.I) *
                  𝓕 (fun j ↦ (d.windowMinus j : ℂ)) ξ := by
            calc (∫ j, ((d.windowPlus j : ℂ) *
                    Complex.exp (((2 * π * (j + d.shift) * y / (4 * d.b) : ℝ) : ℂ) *
                      Complex.I) +
                    (d.windowMinus j : ℂ) *
                    Complex.exp (((2 * π * (j - d.shift) * y / (4 * d.b) : ℝ) : ℂ) *
                      Complex.I)) *
                  Complex.exp (((-(2 * π * j * x / (4 * d.a)) : ℝ) : ℂ) * Complex.I))
                = (∫ j, (d.windowPlus j : ℂ) *
                    Complex.exp (((2 * π * (j + d.shift) * y / (4 * d.b) : ℝ) : ℂ) *
                      Complex.I) *
                    Complex.exp (((-(2 * π * j * x / (4 * d.a)) : ℝ) : ℂ) * Complex.I)) +
                  (∫ j, (d.windowMinus j : ℂ) *
                    Complex.exp (((2 * π * (j - d.shift) * y / (4 * d.b) : ℝ) : ℂ) *
                      Complex.I) *
                    Complex.exp (((-(2 * π * j * x / (4 * d.a)) : ℝ) : ℂ) *
                      Complex.I)) := by
                  rw [← integral_add hint1 hint2]
                  apply integral_congr_ae
                  filter_upwards with j
                  ring
              _ = _ := by rw [hplus, hminus]
          rw [hzx, hker, hint_eq]
          have hb1 := d.norm_fourier_windowPlus_le hG hξne
          have hb2 := d.norm_fourier_windowMinus_le hG hξne
          have hSnn : 0 ≤ (Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹ := by
            positivity
          have hSpos : 0 < Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))) :=
            Real.sqrt_pos.mpr (by positivity)
          have hS : ‖(((Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹ : ℝ) : ℂ)‖ =
              (Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSnn]
          have hpre : (Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
              (2 * (F / (π * |ξ|))) ≤ A0 := by
            have hsqrt := d.four_b_div_sqrt_le hr.2
            have hinv : (1 : ℝ) / |Δ| ≤ 1 := by
              rw [div_le_one hΔpos]
              exact hΔ1
            calc (Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
                  (2 * (F / (π * |ξ|)))
                = (2 * F / π) *
                    (((4 * (d.b : ℝ)) / Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ)))) *
                    (1 / |Δ|)) := by
                  rw [hξabs]
                  field_simp [Real.pi_ne_zero, hSpos.ne', hb0, hΔpos.ne']
              _ ≤ (2 * F / π) * Real.sqrt Cr := by
                  apply mul_le_mul_of_nonneg_left _
                    (div_nonneg (by linarith) Real.pi_pos.le)
                  calc ((4 * (d.b : ℝ)) / Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ)))) *
                        (1 / |Δ|)
                      ≤ Real.sqrt Cr * 1 :=
                        mul_le_mul hsqrt hinv (by positivity) (Real.sqrt_nonneg _)
                    _ = Real.sqrt Cr := by ring
              _ ≤ A0 := hA02
          have hexpκ : Real.exp (-κ * (d.width * |ξ|) ^ p) ≤
              Real.exp (-c * |Δ| ^ p) := by
            apply Real.exp_neg_mul_rpow_le_of_le hκ.le hL.le hp0.le hc_def
            have hwid : d.width * |ξ| = (d.width / (4 * (d.b : ℝ))) * |Δ| := by
              rw [hξabs]
              ring
            rw [hwid]
            exact mul_le_mul_of_nonneg_right hwidth (abs_nonneg _)
          calc ‖(((Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹ : ℝ) : ℂ) *
                (Complex.exp (((2 * π * d.shift * y / (4 * d.b) : ℝ) : ℂ) * Complex.I) *
                    𝓕 (fun j ↦ (d.windowPlus j : ℂ)) ξ +
                  Complex.exp (((-(2 * π * d.shift * y / (4 * d.b)) : ℝ) : ℂ) * Complex.I) *
                    𝓕 (fun j ↦ (d.windowMinus j : ℂ)) ξ)‖
              ≤ (Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
                  (‖𝓕 (fun j ↦ (d.windowPlus j : ℂ)) ξ‖ +
                    ‖𝓕 (fun j ↦ (d.windowMinus j : ℂ)) ξ‖) := by
                rw [norm_mul, hS]
                apply mul_le_mul_of_nonneg_left _ hSnn
                exact (norm_add_le _ _).trans_eq (by
                  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
            _ ≤ (Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
                  (2 * (F / (π * |ξ|) * Real.exp (-κ * (d.width * |ξ|) ^ p))) := by
                apply mul_le_mul_of_nonneg_left _ hSnn
                have h := add_le_add hb1 hb2
                simpa [two_mul, hp_def] using h
            _ ≤ A0 * Real.exp (-c * |Δ| ^ p) := by
                have heq : (Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
                    (2 * (F / (π * |ξ|) * Real.exp (-κ * (d.width * |ξ|) ^ p))) =
                    ((Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
                      (2 * (F / (π * |ξ|)))) * Real.exp (-κ * (d.width * |ξ|) ^ p) := by
                  ring
                rw [heq]
                exact mul_le_mul hpre hexpκ (Real.exp_nonneg _) hA0pos.le
        · exact (d.norm_lineKernel_le_one hGmeas y z).trans
            (Real.one_le_mul_exp_neg_mul_rpow_of_abs_le_one hc hA01 hp0.le (lt_of_not_ge hΔ1).le)
      · obtain ⟨he1, he2⟩ := d.coarseSite_sub_bounds hr.2 x
        have hzℝ : (z : ℝ) = (bankCoarseSite d.a d.b x : ℝ) := by rw [hzx]
        have heabs : |(bankCoarseSite d.a d.b x : ℝ) -
            (4 * (d.b : ℝ)) * (x : ℝ) / (4 * (d.a : ℝ))| ≤ K :=
          abs_le.mpr ⟨by linarith [he1, hKCr], by linarith [he2, hK4]⟩
        calc |(y : ℝ) - (z : ℝ)|
            = |Δ - ((bankCoarseSite d.a d.b x : ℝ) -
                (4 * (d.b : ℝ)) * (x : ℝ) / (4 * (d.a : ℝ)))| := by
              rw [hzℝ, hΔ_def]
              congr 1
              ring
          _ ≤ |Δ| + |(bankCoarseSite d.a d.b x : ℝ) -
                (4 * (d.b : ℝ)) * (x : ℝ) / (4 * (d.a : ℝ))| := abs_sub _ _
          _ ≤ |Δ| + K := by linarith [heabs]
    · set Δ : ℝ := (y : ℝ) - (4 * (d.b : ℝ)) * (u : ℝ) / (2 * (d.shift : ℝ)) with hΔ_def
      refine ⟨Δ, ?_, ?_⟩
      · by_cases hΔ1 : 1 ≤ |Δ|
        · have hb0 : (d.b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d.b
          have hΔpos : (0 : ℝ) < |Δ| := lt_of_lt_of_le (by norm_num) hΔ1
          have hΔne : Δ ≠ 0 := abs_pos.mp hΔpos
          set ξ : ℝ := (u : ℝ) / (2 * d.shift) - (y : ℝ) / (4 * d.b) with hξ_def
          have hξeq : ξ = -Δ / (4 * (d.b : ℝ)) := by
            rw [hξ_def, hΔ_def]
            field_simp
            ring
          have hξne : ξ ≠ 0 := by
            rw [hξeq]
            exact div_ne_zero (neg_ne_zero.mpr hΔne) (by positivity)
          have hξabs : |ξ| = |Δ| / (4 * (d.b : ℝ)) := by
            rw [hξeq, abs_div, abs_neg]
            congr 1
            exact abs_of_pos (by positivity)
          have hker := d.lineKernel_detail hGmeas δr y u
          have hdetail_eq : (∫ q, d.windowDetail q *
                Complex.exp (((2 * π * q * ((y : ℝ) / (4 * d.b) -
                  (u : ℝ) / (2 * d.shift)) : ℝ) : ℂ) * Complex.I)) =
              𝓕 d.windowDetail ξ := by
            rw [Real.fourier_real_eq_integral_exp_smul]
            apply integral_congr_ae
            filter_upwards with q
            have hre : (2 * π * q * ((y : ℝ) / (4 * d.b) -
                (u : ℝ) / (2 * d.shift)) : ℝ) = -2 * π * q * ξ := by
              rw [hξ_def]
              ring
            rw [smul_eq_mul, mul_comm (d.windowDetail q), hre]
          rw [hzu, hker, hdetail_eq]
          have hb := d.norm_fourier_windowDetail_le hG hξne
          have hSnn : 0 ≤ (Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))))⁻¹ := by
            positivity
          have hD0 : (0 : ℝ) < d.shift := by exact_mod_cast NeZero.pos d.shift
          have hSpos : 0 < Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))) :=
            Real.sqrt_pos.mpr (by positivity)
          have hpref : ‖((-1 : ℂ) ^ ((δr : ℕ) * y : ℤ) /
                (↑√((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))) : ℂ))‖ =
              (Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))))⁻¹ := by
            rw [norm_div, norm_zpow]
            have h1 : ‖(-1 : ℂ)‖ = 1 := by simp
            have h2 : ‖(↑√((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))) : ℂ)‖ =
                Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))) := by
              rw [Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg _)]
            rw [h1, h2]
            simp [one_div]
          have hpre : (Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
              (F / (π * |ξ|)) ≤ A0 := by
            have hsqrt := d.four_b_div_sqrt_detail_le hbD
            have hinv : (1 : ℝ) / |Δ| ≤ 1 := by
              rw [div_le_one hΔpos]
              exact hΔ1
            calc (Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
                  (F / (π * |ξ|))
                = (F / π) *
                    (((4 * (d.b : ℝ)) /
                      Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ)))) *
                    (1 / |Δ|)) := by
                  rw [hξabs]
                  field_simp [Real.pi_ne_zero, hSpos.ne', hb0, hΔpos.ne']
              _ ≤ (F / π) * Real.sqrt (2 * B) := by
                  apply mul_le_mul_of_nonneg_left _
                    (div_nonneg hF.le Real.pi_pos.le)
                  calc ((4 * (d.b : ℝ)) /
                        Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ)))) *
                        (1 / |Δ|)
                      ≤ Real.sqrt (2 * B) * 1 :=
                        mul_le_mul hsqrt hinv (by positivity) (Real.sqrt_nonneg _)
                    _ = Real.sqrt (2 * B) := by ring
              _ ≤ A0 := hA03
          have hexpκ : Real.exp (-κ * (d.width * |ξ|) ^ p) ≤
              Real.exp (-c * |Δ| ^ p) := by
            apply Real.exp_neg_mul_rpow_le_of_le hκ.le hL.le hp0.le hc_def
            have hwid : d.width * |ξ| = (d.width / (4 * (d.b : ℝ))) * |Δ| := by
              rw [hξabs]
              ring
            rw [hwid]
            exact mul_le_mul_of_nonneg_right hwidth (abs_nonneg _)
          calc ‖((-1 : ℂ) ^ ((δr : ℕ) * y : ℤ) /
                  (↑√((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))) : ℂ)) *
                𝓕 d.windowDetail ξ‖
              ≤ (Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
                  (F / (π * |ξ|) * Real.exp (-κ * (d.width * |ξ|) ^ p)) := by
                rw [norm_mul, hpref]
                apply mul_le_mul_of_nonneg_left _ hSnn
                simpa [hp_def] using hb
            _ ≤ A0 * Real.exp (-c * |Δ| ^ p) := by
                have heq : (Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
                    (F / (π * |ξ|) * Real.exp (-κ * (d.width * |ξ|) ^ p)) =
                    ((Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))))⁻¹ *
                      (F / (π * |ξ|))) * Real.exp (-κ * (d.width * |ξ|) ^ p) := by
                  ring
                rw [heq]
                exact mul_le_mul hpre hexpκ (Real.exp_nonneg _) hA0pos.le
        · exact (d.norm_lineKernel_le_one hGmeas y z).trans
            (Real.one_le_mul_exp_neg_mul_rpow_of_abs_le_one hc hA01 hp0.le (lt_of_not_ge hΔ1).le)
      · have he := d.detailSite_sub_abs_le hδ hr.1 δr u
        have hBe : (2 : ℝ) * (1 + δ) / δ = 2 * B := by
          rw [hB_def]
          ring
        have hzℝ : (z : ℝ) = (bankDetailSite d.a d.b δr u : ℝ) := by rw [hzu]
        calc |(y : ℝ) - (z : ℝ)|
            = |Δ - ((bankDetailSite d.a d.b δr u : ℝ) -
                (4 * (d.b : ℝ)) * (u : ℝ) / (2 * (d.shift : ℝ)))| := by
              rw [hzℝ, hΔ_def]
              congr 1
              ring
          _ ≤ |Δ| + |(bankDetailSite d.a d.b δr u : ℝ) -
                (4 * (d.b : ℝ)) * (u : ℝ) / (2 * (d.shift : ℝ))| := abs_sub _ _
          _ ≤ |Δ| + K := by linarith [he, hKB, hBe]
  obtain ⟨Δ, hΔbound, hoff⟩ := hmain
  have hpow : |(y : ℝ) - (z : ℝ)| ^ p ≤ |Δ| ^ p + K ^ p :=
    (Real.rpow_le_rpow (abs_nonneg _) hoff hp0.le).trans
      (Real.add_rpow_le_add_rpow_of_le_one hp0 hp1.le (abs_nonneg _) hK.le)
  have hexp : Real.exp (-c * |Δ| ^ p) ≤
      Real.exp (c * K ^ p) * Real.exp (-c * |(y : ℝ) - (z : ℝ)| ^ p) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hpow hc.le
    rw [mul_add] at h
    linarith
  calc ‖lineKernel d y z‖ ≤ A0 * Real.exp (-c * |Δ| ^ p) := hΔbound
    _ ≤ A0 * (Real.exp (c * K ^ p) * Real.exp (-c * |(y : ℝ) - (z : ℝ)| ^ p)) :=
        mul_le_mul_of_nonneg_left hexp hA0pos.le
    _ = C * Real.exp (-c * |(y : ℝ) - (z : ℝ)| ^ p) := by
        rw [hC_def]
        ring

end CftAnyons.RatioBank
