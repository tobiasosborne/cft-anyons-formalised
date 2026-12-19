/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ZModCircleAsymptotics
public import CftAnyons.Results.Limits.FilterZeroOrder

/-! # The staggered first moment -/

@[expose] public section

open scoped InnerProductSpace LaurentPolynomial Topology
open Filter LaurentPolynomial

namespace CftAnyons.FineChain

local notation "ev" => LaurentPolynomial.eval₂ (algebraMap ℝ ℂ)
local notation "evR" => LaurentPolynomial.eval₂ (RingHom.id ℝ)
local notation "κ(" n ")" => ((n : ℝ) / (2 * Real.pi))
local notation "t(" n "," k ")" =>
  (Circle.toUnits.compAddChar (ZMod.toCircle (N := 2 * (n : ℕ)))) (-(k : ZMod (2 * (n : ℕ))))
local notation "F(" c "," W "," n "," k ")" =>
  ⟪FineChain.Ω (c n), ⁅FineChain.filteredMode (c n) κ(n) W (-k),
    ⁅Complex.ofReal κ(n) • FineChain.G (c n), FineChain.filteredMode (c n) κ(n) W k⁆⁆
      (FineChain.Ω (c n))⟫_ℂ

private noncomputable def v (N : ℕ+) (q : ZMod (2 * (N : ℕ))) : ℝ :=
  Real.sin (Real.pi * q.val / (2 * (N : ℝ))) ^ 2

private noncomputable def x (N : ℕ+) (k : ℕ) : ℝ :=
  (N : ℝ) ^ 2 * Real.sin ((Real.pi * k / 2) / (N : ℝ)) ^ 2

private theorem tendsto_x (k : ℕ) :
    Tendsto (fun N ↦ x N k) atTop (𝓝 ((Real.pi * k / 2) ^ 2)) := by
  simpa only [x, mul_pow] using (Real.tendsto_pnat_mul_sin_div (Real.pi * k / 2)).pow 2

variable {H : ℕ+ → Type*} [∀ N, NormedAddCommGroup (H N)]
  [∀ N, InnerProductSpace ℂ (H N)] [∀ N, CompleteSpace (H N)]
  (c : ∀ N : ℕ+, FineChain N (H N))
  (W : ℝ[T;T⁻¹]) (hW1 : evR 1 W = 2) (hW0 : evR (-1) W = 0)
  (a u : ℝ) (ha : a ≠ 0)
  (hca : ∀ᶠ N in atTop, (c N).a = a) (hu : ∀ᶠ N in atTop, ∀ r, ‖(c N).U r‖ ≤ u)
  (cc : ℝ) (hcc : 0 < cc)
  (h1 : Tendsto (fun N : ℕ+ ↦ F(c,W,N,(1 : ℤ))) atTop (𝓝 0))
  (h2 : Tendsto (fun N : ℕ+ ↦ F(c,W,N,(2 : ℤ))) atTop (𝓝 ((2 * cc : ℝ) : ℂ)))
  (hT : ∀ᶠ N in atTop, WordInvariant (c N).U (c N).Ω 3)

include hW1 hW0 ha hca hu hcc h1 h2 hT in
private theorem tendsto_quadratic_coeffs :
    ∃ A B : ℕ+ → ℝ, Tendsto A atTop (𝓝 0) ∧
      Tendsto B atTop (𝓝 (32 * cc / (3 * Real.pi * a ^ 2))) ∧
      ∀ᶠ N in atTop, ∀ q, (c N).moment 1 q = v N q * (A N + B N * v N q) := by
  have hm := one_add_T_pow_three_dvd c W hW1 hW0 a u ha hca hu hT h1 (fun h ↦ by
    have hc : ((2 * cc : ℝ) : ℂ) = 0 := tendsto_nhds_unique h2 h
    exact (by positivity : 0 < 2 * cc).ne' (Complex.ofReal_eq_zero.mp hc))
  have hN : ∀ᶠ N : ℕ+ in atTop, 3 ≤ (N : ℕ) :=
    tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop 3)
  have he : ∀ᶠ N in atTop, ∃ A B : ℝ, ∀ q,
      (c N).moment 1 q = v N q * (A + B * v N q) := by
    filter_upwards [hN, hu, hT] with N hN hu hT
    obtain ⟨A, B, _, _, hq⟩ := (c N).moment_one_eq_quadratic hN hT u hu
    exact ⟨A, B, hq⟩
  let P (N : ℕ+) (A B : ℝ) :=
    ∀ q, (c N).moment 1 q = v N q * (A + B * v N q)
  have hchoose (N : ℕ+) : ∃ A B, (∃ A B, P N A B) → P N A B := by
    by_cases h : ∃ A B, P N A B
    · obtain ⟨A, B, h⟩ := h
      exact ⟨A, B, fun _ ↦ h⟩
    · exact ⟨0, 0, fun hp ↦ (h hp).elim⟩
  choose A B hab using hchoose
  have hq : ∀ᶠ N in atTop, P N (A N) (B N) := he.mono (fun N ↦ hab N)
  have hw : ev 1 W = 2 := by
    have hc := map_eval₂ (RingHom.id ℝ) (algebraMap ℝ ℂ) 1 W
    simpa [hW1] using hc.symm
  have hlin (k : ℕ) (hk : k ≠ 0) (y : ℂ)
      (hy : Tendsto (fun N : ℕ+ ↦ F(c,W,N,(k : ℤ))) atTop (𝓝 y)) :
      Tendsto (fun N : ℕ+ ↦ (N : ℝ) ^ 2 * A N + B N * x N k)
        atTop (𝓝 (y.re / (a ^ 2 * k ^ 2 / (16 * Real.pi)))) := by
    let f (N : ℕ+) := a ^ 2 / (16 * Real.pi ^ 3) * ‖ev (t(N,(k : ℤ))) W‖ ^ 2 * x N k
    have hf : Tendsto f atTop (𝓝 (a ^ 2 * k ^ 2 / (16 * Real.pi))) := by
      have hwlim := tendsto_eval₂_of_coe (algebraMap ℝ ℂ) (z₀ := (1 : ℂˣ))
        (ZMod.tendsto_coe_unitChar (k : ℤ)) W
      rw [hw] at hwlim
      have h := (hwlim.norm.pow 2 |>.const_mul (a ^ 2 / (16 * Real.pi ^ 3))).mul (tendsto_x k)
      convert h using 1
      norm_num
      field_simp [Real.pi_ne_zero]
      ring
    let τ (N : ℕ+) := a ^ 2 * κ(N) ^ 3 * (2 * (N : ℝ)) / 4 *
      ‖ev (-t(N,(k : ℤ))) W‖ ^ 2 *
        (c N).moment 1 ((k : ZMod (2 * (N : ℕ))) + ((N : ℕ) : ZMod (2 * (N : ℕ))))
    have ht : Tendsto τ atTop (𝓝 0) := by
      simpa only [τ, Int.cast_natCast] using
        (staggered_summand_le c W a u ha hca hu hT 3 hm (k : ℤ)).2 le_rfl
    have hs : Tendsto (fun N : ℕ+ ↦ f N * ((N : ℝ) ^ 2 * A N + B N * x N k)) atTop (𝓝 y.re) := by
      have h := ((Complex.continuous_re.tendsto y).comp hy).sub ht
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [hca, hT, hq, tendsto_PNat_val_atTop_atTop.eventually
        (eventually_ge_atTop (k + 1))] with N hca hT hq hNk
      dsimp only [P] at hq
      have hv : (k : ZMod (2 * (N : ℕ))).val = k := ZMod.val_natCast_of_lt (by omega)
      change (F(c,W,N,(k : ℤ))).re - τ N = _
      rw [(c N).energy_filteredMode_eq.2 W κ(N) hT (k : ℤ), Complex.ofReal_re, hca]
      simp only [Int.cast_natCast] at *
      rw [hq]
      dsimp only [v, x, f, τ]
      simp only [Int.cast_natCast]
      rw [hv, show Real.pi * (k : ℝ) / (2 * (N : ℝ)) = Real.pi * k / 2 / N by ring]
      field_simp [Real.pi_ne_zero]
      ring
    have hpos : 0 < a ^ 2 * (k : ℝ) ^ 2 / (16 * Real.pi) := by
      have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      positivity
    refine (hs.div hf hpos.ne').congr' ?_
    filter_upwards [(tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hf hpos] with N hfN
    exact mul_div_cancel_left₀ _ hfN.ne'
  have h₁ := hlin 1 (by decide) 0 (by simpa using h1)
  have h₂ := hlin 2 (by decide) _ (by simpa using h2)
  norm_num at h₁ h₂
  have hdiff : Tendsto (fun N ↦ x N 2 - x N 1) atTop (𝓝 (3 * Real.pi ^ 2 / 4)) := by
    convert (tendsto_x 2).sub (tendsto_x 1) using 1
    norm_num
    ring
  have hprod : Tendsto (fun N ↦ B N * (x N 2 - x N 1)) atTop
      (𝓝 (2 * cc / (a ^ 2 * 4 / (16 * Real.pi)))) := by
    have h := h₂.sub h₁
    rw [sub_zero] at h
    exact h.congr (fun N ↦ by ring)
  have hdpos : 0 < 3 * Real.pi ^ 2 / 4 := by positivity
  have hb : Tendsto B atTop (𝓝 (32 * cc / (3 * Real.pi * a ^ 2))) := by
    have ht := (hprod.div hdiff hdpos.ne').congr' (f₂ := B) (by
      filter_upwards [(tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hdiff hdpos] with N hN
      exact mul_div_cancel_right₀ _ hN.ne')
    convert ht using 1
    field_simp [Real.pi_ne_zero, ha]
    ring
  have hAnum := h₁.sub (hb.mul (tendsto_x 1))
  have hAden := (tendsto_pow_atTop (show 2 ≠ 0 by decide)).comp PNat.tendsto_coe_real_atTop
  refine ⟨A, B, (hAnum.div_atTop hAden).congr (fun N ↦ ?_), hb, hq⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast N.pos
  dsimp only [Function.comp_apply]
  field_simp [hn.ne']
  ring

include hW1 hW0 ha hca hu hcc h1 h2 hT in
/-- The two vacuum targets determine the limiting first moment at the staggered index.
`module: staggered-lower-bound.first` -/
theorem tendsto_moment_one_staggered :
    Tendsto (fun N : ℕ+ ↦ (c N).moment 1 (N : ℕ)) atTop (𝓝 (32 * cc / (3 * Real.pi * a ^ 2))) := by
  obtain ⟨A, B, hA, hB, hq⟩ := tendsto_quadratic_coeffs c W hW1 hW0 a u ha hca hu cc hcc h1 h2 hT
  rw [← zero_add (32 * cc / (3 * Real.pi * a ^ 2))]
  refine (hA.add hB).congr' ?_
  filter_upwards [hq] with N hq
  have hn : (0 : ℝ) < N := by exact_mod_cast N.pos
  have hv : v N (N : ℕ) = 1 := by
    rw [v, ZMod.val_natCast_of_lt (show (N : ℕ) < 2 * (N : ℕ) by have := N.pos; omega),
      show Real.pi * (N : ℝ) / (2 * (N : ℝ)) = Real.pi / 2 by field_simp [hn.ne'],
      Real.sin_pi_div_two, one_pow]
  rw [hq, hv, mul_one, one_mul]

include hW1 hW0 ha hca hu hcc h1 h2 hT in
/-- The limiting quadratic coefficients give a positive first moment throughout a fixed
one-sided neighborhood of the staggered index. -/
theorem eventually_le_moment_one_near_staggered :
    ∃ b > 0, ∀ᶠ N : ℕ+ in atTop, ∀ j : ℕ, 2 * j ≤ (N : ℕ) →
      b ≤ (c N).moment 1 ((N : ℕ) + (j : ZMod (2 * (N : ℕ)))) := by
  obtain ⟨A, B, hA, hB, hq⟩ := tendsto_quadratic_coeffs c W hW1 hW0 a u ha hca hu cc hcc h1 h2 hT
  let L := 32 * cc / (3 * Real.pi * a ^ 2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hAe := hA.eventually (lt_mem_nhds (show -(L / 8) < 0 by linarith))
  have hBe := hB.eventually (lt_mem_nhds (show L / 2 < L by linarith))
  refine ⟨L / 16, by positivity, ?_⟩
  filter_upwards [hq, hAe, hBe] with N hq hA hB
  intro j hj
  let q : ZMod (2 * (N : ℕ)) := (N : ℕ) + j
  have hn : (0 : ℝ) < N := by exact_mod_cast N.pos
  have hv : q.val = (N : ℕ) + j := by
    unfold q
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by have := N.pos; omega)]
  let θ := Real.pi * (j : ℝ) / (2 * (N : ℝ))
  have hθ : θ ≤ Real.pi / 4 := by
    have hj' : 2 * (j : ℝ) ≤ N := by exact_mod_cast hj
    dsimp [θ]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hj' Real.pi_pos.le]
  have hθ₀ : 0 ≤ θ := by dsimp [θ]; positivity
  have hv' : (1 / 2 : ℝ) ≤ v N q := by
    rw [v, hv, Nat.cast_add, show Real.pi * ((N : ℝ) + j) / (2 * (N : ℝ)) =
      θ + Real.pi / 2 by dsimp [θ]; field_simp [hn.ne']; ring, Real.sin_add_pi_div_two]
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi hθ₀ (by linarith [Real.pi_pos] :
      Real.pi / 4 ≤ Real.pi) hθ
    rw [Real.cos_pi_div_four] at hc
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2, sq_nonneg (Real.cos θ - Real.sqrt 2 / 2)]
  change L / 16 ≤ (c N).moment 1 q
  rw [hq]
  have hBv := mul_le_mul (show L / 2 ≤ B N from hB.le) hv' (by norm_num)
    (show 0 ≤ B N by linarith)
  have hAv : L / 8 ≤ A N + B N * v N q := by nlinarith only [hA, hBv]
  have h := mul_le_mul hv' hAv (by positivity : 0 ≤ L / 8) (by linarith : 0 ≤ v N q)
  linarith only [h]

end CftAnyons.FineChain
