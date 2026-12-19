/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.StaggeredLowerBound
public import CftAnyons.Results.Limits.FilterFolding

/-! # The filter zero forced by bounded iterated commutators -/

@[expose] public section

open scoped InnerProductSpace LaurentPolynomial Topology
open Filter LaurentPolynomial ContinuousLinearMap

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
local notation "α(" a "," R ")" => (a ^ 2 / (2 * (2 * Real.pi) ^ (2 * R + 2)))

private theorem exists_factor_of_not_dvd (m : ℕ) (W : ℝ[T;T⁻¹])
    (hm : ¬ (1 + T 1) ^ (m + 1) ∣ W) :
    ∃ (r : ℕ) (V : ℝ[T;T⁻¹]), r ≤ m ∧ W = (1 + T 1) ^ r * V ∧ evR (-1) V ≠ 0 := by
  have hroot (P : ℝ[T;T⁻¹]) (hp : evR (-1) P = 0) : 1 + T 1 ∣ P := by
    simpa [sub_eq_add_neg, add_comm] using T_sub_C_dvd_of_eval₂_eq_zero P (-1) hp
  induction m generalizing W with
  | zero =>
    exact ⟨0, W, le_rfl, by simp, fun h ↦ hm (by simpa using hroot W h)⟩
  | succ m ih =>
    by_cases h : evR (-1) W = 0
    · obtain ⟨U, rfl⟩ := hroot W h
      have hU : ¬ (1 + T 1) ^ (m + 1) ∣ U := by
        rintro ⟨P, hP⟩
        exact hm ⟨P, by rw [hP, ← mul_assoc, ← pow_succ']⟩
      obtain ⟨r, V, hr, hUV, hV⟩ := ih U hU
      exact ⟨r + 1, V, by omega, by rw [hUV, pow_succ', mul_assoc], hV⟩
    · exact ⟨0, W, Nat.zero_le _, by simp, h⟩

private theorem eval_neg_one (V : ℝ[T;T⁻¹]) : ev (-1) V = (evR (-1) V : ℂ) := by
  have h : Units.map (algebraMap ℝ ℂ).toMonoidHom (-1 : ℝˣ) = (-1 : ℂˣ) := by
    ext
    simp
  change ev (-1) V = algebraMap ℝ ℂ (evR (-1) V)
  simpa only [h, RingHom.comp_id] using
    (map_eval₂ (RingHom.id ℝ) (algebraMap ℝ ℂ) (-1) V).symm

private theorem tendsto_scaled_eval (k : ℤ) (m : ℕ) (V : ℝ[T;T⁻¹]) :
    Tendsto (fun N : ℕ+ ↦ (N : ℝ) ^ m * ‖ev (-t(N,k)) ((1 + T 1) ^ m * V)‖)
      atTop (𝓝 (|Real.pi * k| ^ m * |evR (-1) V|)) := by
  have hv := tendsto_eval₂_of_coe (algebraMap ℝ ℂ) (z₀ := (-1 : ℂˣ))
    (z := fun N : ℕ+ ↦ -t(N,k)) (ZMod.tendsto_coe_unitChar k).neg V
  have hn := hv.norm
  rw [eval_neg_one, Complex.norm_real, Real.norm_eq_abs] at hn
  refine (((ZMod.tendsto_mul_norm_one_sub_unitChar k).pow m).mul hn).congr (fun N ↦ ?_)
  simp only [map_mul, map_pow, map_add, map_one, eval₂_T, zpow_one, Units.val_neg,
    ← sub_eq_add_neg, norm_mul, norm_pow, mul_pow, mul_assoc]

private theorem scale_eval_sq (a : ℝ) (R m : ℕ) (N : ℕ+) (e : ℝ) :
    a ^ 2 * κ(N) ^ (2 * R + 2) * (2 * (N : ℝ)) / 4 * e ^ 2 =
      α(a,R) * ((N : ℝ) ^ m * e) ^ 2 * (N : ℝ) ^ (2 * (R : ℤ) + 3 - 2 * (m : ℤ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
  have hz : (2 * (R : ℤ) + 3 - 2 * (m : ℤ)) = ((2 * R + 3 : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hz, zpow_sub₀ hN.ne', zpow_natCast, zpow_natCast, mul_pow ((N : ℝ) ^ m) e,
    ← pow_mul, mul_comm m 2, div_pow, pow_succ _ (2 * R + 2)]
  field_simp [Real.pi_ne_zero, hN.ne']
  ring

private theorem norm_sq_pow_fourier_le {N : ℕ} [NeZero N] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : FineChain N H) (q : ZMod (2 * N)) (R : ℕ) :
    ‖(c.G ^ R) (c.fourier q c.Ω)‖ ^ 2 ≤ (2 * N : ℝ) * c.moment (2 * R) q := by
  have hn : (0 : ℝ) < 2 * N := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CStarAlgebra.pow_nonneg c.G (2 * R) c.G_nonneg)).re_inner_nonneg_right
      (star (c.fourier q) c.Ω)
  rw [(c.G ^ R).apply_norm_sq_eq_inner_adjoint_right,
    (c.G_isSelfAdjoint.pow R).adjoint_eq]
  change (⟪c.fourier q c.Ω, (c.G ^ R * c.G ^ R) (c.fourier q c.Ω)⟫_ℂ).re ≤ _
  rw [← pow_add, ← two_mul, c.moment_eq, mul_div_cancel₀ _ hn.ne', Complex.add_re]
  exact le_add_of_nonneg_right hpos

private theorem iterated_lie_apply_Ω {N : ℕ} [NeZero N] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : FineChain N H) (κ : ℝ) (R : ℕ) (E : H →L[ℂ] H) :
    ((fun X ↦ ⁅(κ : ℂ) • c.G, X⁆)^[R] E) c.Ω = (((κ : ℂ) • c.G) ^ R * E) c.Ω := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    simp only [Ring.lie_def, sub_apply, mul_apply_eq_comp, smul_apply, c.G_apply_Ω,
      smul_zero, map_zero, sub_zero] at ih ⊢
    rw [ih]

variable {H : ℕ+ → Type*} [∀ N, NormedAddCommGroup (H N)]
  [∀ N, InnerProductSpace ℂ (H N)] [∀ N, CompleteSpace (H N)]
  (c : ∀ N : ℕ+, FineChain N (H N)) (W : ℝ[T;T⁻¹])
  (a u : ℝ) (hca : ∀ᶠ N in atTop, (c N).a = a) (hu : ∀ᶠ N in atTop, ∀ r, ‖(c N).U r‖ ≤ u)
  (R : ℕ) (hR : 1 ≤ R)

section Targets

variable (ha : a ≠ 0) (hW1 : evR 1 W = 2) (hW0 : evR (-1) W = 0)
  (cc : ℝ) (hcc : 0 < cc)
  (h1 : Tendsto (fun N : ℕ+ ↦ F(c,W,N,(1 : ℤ))) atTop (𝓝 0))
  (h2 : Tendsto (fun N : ℕ+ ↦ F(c,W,N,(2 : ℤ))) atTop (𝓝 ((2 * cc : ℝ) : ℂ)))
  (hT : ∀ᶠ N in atTop, WordInvariant (c N).U (c N).Ω (2 * R + 5))

include hca hu hR ha hW1 hW0 hcc h1 h2 hT in
/-- The order of the filter zero gives a lower bound on the pair of excitation norms.
`module: filter-order-bound.lower_bound` -/
theorem exists_le_norm_pow_filteredMode (m : ℕ) (hm : ¬ (1 + T 1) ^ (m + 1) ∣ W) :
    ∃ γ > 0, ∀ᶠ N : ℕ+ in atTop, γ * (N : ℝ) ^ (2 * (R : ℤ) + 3 - 2 * (m : ℤ)) ≤
      ‖((Complex.ofReal κ(N) • (c N).G) ^ R * (c N).filteredMode κ(N) W 1) (c N).Ω‖ ^ 2 +
      ‖((Complex.ofReal κ(N) • (c N).G) ^ R * (c N).filteredMode κ(N) W (-1)) (c N).Ω‖ ^ 2 := by
  obtain ⟨μ, hμ, hmoment⟩ :=
    exists_le_moment_even_staggered c W hW1 hW0 a u ha hca hu cc hcc h1 h2 R hR hT
  obtain ⟨r, V, hr, hW, hV⟩ := exists_factor_of_not_dvd m W hm
  let L := |Real.pi * (1 : ℤ)| ^ r * |evR (-1) V| / 2
  have hL : 0 < L := by dsimp [L]; norm_num; positivity
  have hlim := (tendsto_scaled_eval 1 r V).eventually
    (lt_mem_nhds (show L < |Real.pi * (1 : ℤ)| ^ r * |evR (-1) V| by dsimp [L] at *; linarith))
  refine ⟨α(a,R) * L ^ 2 * μ, by positivity, ?_⟩
  filter_upwards [hca, hT, hmoment, hlim] with N hca hT hmoment hlim
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast N.pos
  have hexp : 2 * (R : ℤ) + 3 - 2 * (m : ℤ) ≤ 2 * (R : ℤ) + 3 - 2 * (r : ℤ) := by omega
  rw [(c N).norm_pow_filteredMode_eq W κ(N) R (hT.mono (by omega)) 1, hca]
  let e := ‖ev (-t(N,(1 : ℤ))) W‖
  let X := (N : ℝ) ^ r * e
  have hx : L ≤ X := by simpa only [X, e, hW] using hlim.le
  calc
    _ ≤ α(a,R) * X ^ 2 * μ * (N : ℝ) ^ (2 * (R : ℤ) + 3 - 2 * (r : ℤ)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hx 2)
          (by positivity)) hμ.le) (zpow_le_zpow_right₀ hN hexp) (by positivity) (by positivity)
    _ = (a ^ 2 * κ(N) ^ (2 * R + 2) * (2 * (N : ℝ)) / 4) * e ^ 2 * μ := by
      rw [scale_eval_sq a R r N e]
      dsimp only [X]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hstag : μ ≤ (c N).moment (2 * R) (1 + ↑(N : ℕ)) := by
        simpa only [add_comm] using hmoment
      have hsmooth := mul_nonneg (sq_nonneg ‖ev (t(N,(1 : ℤ))) W‖)
        ((c N).moment_nonneg (2 * R) 1)
      simpa only [e, Int.cast_one] using
        (mul_le_mul_of_nonneg_left hstag (sq_nonneg e)).trans (le_add_of_nonneg_left hsmooth)

include hca hu hR ha hW1 hW0 hcc h1 h2 hT in
/-- Bounded iterated commutators at the two opposite modes force a zero of order R plus two.
`module: filter-order-bound.necessary` -/
theorem one_add_T_pow_dvd_of_bounded
    (hb : ∃ K : ℝ, ∀ᶠ N : ℕ+ in atTop, ∀ k ∈ ({1, -1} : Set ℤ),
      ‖((fun X ↦ ⁅Complex.ofReal κ(N) • (c N).G, X⁆)^[R]
        ((c N).filteredMode κ(N) W k)) (c N).Ω‖ ≤ K) :
    (1 + T 1) ^ (R + 2) ∣ W := by
  by_contra hn
  obtain ⟨K, hK⟩ := hb
  obtain ⟨γ, hγ, hlow⟩ := exists_le_norm_pow_filteredMode
    c W a u hca hu R hR ha hW1 hW0 cc hcc h1 h2 hT (R + 1) hn
  have hsize := PNat.tendsto_coe_real_atTop.eventually (eventually_gt_atTop (2 * K ^ 2 / γ))
  have hfalse : ∀ᶠ N : ℕ+ in atTop, False := by
    filter_upwards [hK, hlow, hsize] with N hK hl hsize
    have hp := hK 1 (by simp)
    have hm := hK (-1) (by simp)
    rw [iterated_lie_apply_Ω] at hp hm
    have hp' := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have hm' := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [show 2 * (R : ℤ) + 3 - 2 * ((R + 1 : ℕ) : ℤ) = 1 by omega, zpow_one] at hl
    have hs := (div_lt_iff₀ hγ).1 hsize
    nlinarith only [hp', hm', hl, hs]
  exact (atTop_neBot : NeBot (atTop : Filter ℕ+)).ne (eventually_false_iff_eq_bot.mp hfalse)

end Targets

include hca hu hR in
/-- A zero of order R plus two gives decay of the staggered part on the ground vector.
`module: filter-order-bound.converse` -/
theorem norm_staggered_part_le (hm : (1 + T 1) ^ (R + 2) ∣ W)
    (hT : ∀ᶠ N in atTop, WordInvariant (c N).U (c N).Ω (2 * R + 3))
    (k : ℤ) (_hk : k ∈ ({1, -1} : Set ℤ)) :
    ∃ K : ℝ, ∀ᶠ N : ℕ+ in atTop,
      ‖(Complex.ofReal (κ(N) * a / 2) * ev (-t(N,k)) W) •
        (((Complex.ofReal κ(N) • (c N).G) ^ R *
          (c N).fourier ((k : ZMod (2 * (N : ℕ))) + (N : ℕ))) (c N).Ω)‖ ≤
        K * (N : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨V, rfl⟩ := hm
  let W := (1 + T 1) ^ (R + 2) * V
  let L := |Real.pi * k| ^ (R + 2) * |evR (-1) V| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hlim := (tendsto_scaled_eval k (R + 2) V).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨B₀, hB₀, hB₀e⟩ := eventually_moment_odd_le c a u hca hu (R - 1)
    (hT.mono fun _ h ↦ h.mono (by omega))
  obtain ⟨B₁, _, hB₁e⟩ := eventually_moment_odd_le c a u hca hu R hT
  let B := max B₀ B₁
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  let K := Real.sqrt (α(a,R) * L ^ 2 * B)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = α(a,R) * L ^ 2 * B := Real.sq_sqrt (by positivity)
  refine ⟨K, ?_⟩
  filter_upwards [hlim, hB₀e, hB₁e] with N hlim hlo hhi
  have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
  let q : ZMod (2 * (N : ℕ)) := (k : ZMod (2 * (N : ℕ))) + (N : ℕ)
  let e := ‖ev (-t(N,k)) W‖
  let z := (Complex.ofReal (κ(N) * a / 2) * ev (-t(N,k)) W) •
    (((Complex.ofReal κ(N) • (c N).G) ^ R * (c N).fourier q) (c N).Ω)
  have hh := (c N).moment_succ_sq_le q (2 * R - 1)
  rw [show 2 * R - 1 + 1 = 2 * R by omega, show 2 * R - 1 + 2 = 2 * R + 1 by omega] at hh
  have hlo' := hlo q
  rw [show 2 * (R - 1) + 1 = 2 * R - 1 by omega] at hlo'
  have hm : (c N).moment (2 * R) q ≤ B := by
    apply (sq_le_sq₀ ((c N).moment_nonneg _ _) hB.le).mp (hh.trans ?_)
    rw [pow_two]
    exact mul_le_mul (hlo'.trans (le_max_left _ _)) ((hhi q).trans (le_max_right _ _))
      ((c N).moment_nonneg _ _) hB.le
  change ‖z‖ ≤ K * (N : ℝ) ^ (-(1 / 2) : ℝ)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he : ‖z‖ ^ 2 = (a ^ 2 * κ(N) ^ (2 * R + 2) / 4) * e ^ 2 *
      ‖((c N).G ^ R) ((c N).fourier q (c N).Ω)‖ ^ 2 := by
    dsimp only [z, e]
    rw [mul_apply_eq_comp, smul_pow, smul_apply, norm_smul, norm_smul, norm_mul, norm_pow,
      Complex.norm_real, Complex.norm_real]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← pow_mul, mul_comm R 2, abs_of_nonneg (show 0 ≤ κ(N) by positivity), pow_add]
    ring
  have href : (K * (N : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (α(a,R) * L ^ 2 * B) * (N : ℝ)⁻¹ := by
    rw [mul_pow, hKsq, ← Real.rpow_mul_natCast hN.le]
    norm_num [Real.rpow_neg_one]
  rw [he, href]
  calc
    _ ≤ (a ^ 2 * κ(N) ^ (2 * R + 2) / 4) * e ^ 2 * ((2 * (N : ℝ)) * B) :=
      mul_le_mul_of_nonneg_left ((norm_sq_pow_fourier_le (c N) q R).trans
        (mul_le_mul_of_nonneg_left hm (by positivity))) (by positivity)
    _ = α(a,R) * ((N : ℝ) ^ (R + 2) * e) ^ 2 * B * (N : ℝ)⁻¹ := by
      calc
        _ = (a ^ 2 * κ(N) ^ (2 * R + 2) * (2 * (N : ℝ)) / 4 * e ^ 2) * B := by ring
        _ = _ := by
          rw [scale_eval_sq a R (R + 2) N e,
            show 2 * (R : ℤ) + 3 - 2 * ((R + 2 : ℕ) : ℤ) = -1 by omega, zpow_neg_one]
          ring
    _ ≤ _ := by gcongr

end CftAnyons.FineChain
