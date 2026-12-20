/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NoEscape
public import CftAnyons.Defs.ThermallyContinuous
public import CftAnyons.ForMathlib.SincBounds
public import CftAnyons.ForMathlib.ThermalMatrixElements
public import CftAnyons.ForMathlib.TracePositivePart
public import CftAnyons.Results.Limits.HeatBands
public import CftAnyons.Results.Limits.HeatFunctions

/-! # The short-time thermal test detects escape to high energy

In an eigenbasis of the heat the thermal defect of a probe is a weighted sum of its squared matrix
elements, with weight `1 - sinc (δ ω)` at energy transfer `ω`. Transfers of at least `2 / δ` have
weight at least `1 / 2`, so the defect bounds the part of the probe that maps a low band to high
energy. Conversely the defect is small if that part is small, because the remaining transfers are
bounded and the trace of the heat outside a low band is small. Along a heat limit this makes thermal
continuity of a bounded family of probes equivalent to the absence of escape to high energy.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

section Finite

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

section Eigenbasis

variable {X : K →L[ℂ] K} {κ : Type*} [Fintype κ] {b : OrthonormalBasis κ ℂ K} {x : κ → ℝ}

omit [FiniteDimensional ℂ K] in
/-- Step <1>1: the eigenvalues of an injective positive contraction lie in `(0, 1]`. -/
private theorem eigenvalue_mem_Ioc (h0 : 0 ≤ X) (h1 : X ≤ 1) (hinj : Function.Injective X)
    (hb : ∀ a, X (b a) = (x a : ℂ) • b a) (a : κ) : x a ∈ Set.Ioc (0 : ℝ) 1 := by
  have e0 : 0 ≤ x a := by
    have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).re_inner_nonneg_right (b a)
    rw [hb, inner_smul_right] at h
    simpa using h
  have e1 : 0 ≤ 1 - x a := by
    have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (sub_nonneg.mpr h1)).re_inner_nonneg_right (b a)
    rw [sub_apply, inner_sub_right, hb, inner_smul_right] at h
    simpa using h
  refine ⟨e0.lt_of_ne fun h ↦ b.orthonormal.ne_zero a (hinj ?_), by linarith⟩
  rw [hb, ← h, Complex.ofReal_zero, zero_smul, map_zero]

/-- Step <1>3: the energy band on an eigenvector. -/
private theorem energyBand_apply (h0 : 0 ≤ X) (hb : ∀ a, X (b a) = (x a : ℂ) • b a) (s : ℝ)
    (a : κ) : energyBand X s (b a) = ((if s ≤ x a then 1 else 0 : ℝ) : ℂ) • b a :=
  ContinuousLinearMap.cfc_real_apply_of_apply_eq_smul _ h0.isSelfAdjoint (hb a)

/-- Step <1>3: the complement of the energy band on an eigenvector. -/
private theorem one_sub_energyBand_apply (h0 : 0 ≤ X) (hb : ∀ a, X (b a) = (x a : ℂ) • b a)
    (s : ℝ) (a : κ) :
    (1 - energyBand X s) (b a) = ((if s ≤ x a then 0 else 1 : ℝ) : ℂ) • b a := by
  rw [sub_apply, energyBand_apply h0 hb]
  split_ifs <;> simp

/-- Step <1>4: the strip unitary on an eigenvector. -/
private theorem stripUnitary_apply (h0 : 0 ≤ X) (hb : ∀ a, X (b a) = (x a : ℂ) • b a)
    (hx : ∀ a, x a ∈ Set.Ioc (0 : ℝ) 1) (t : ℝ) (a : κ) :
    stripUnitary X t (b a) = Complex.exp (-(t * Real.log (x a)) * Complex.I) • b a := by
  have h := congr($(stripUnitary_comp X t (exists_stripUnitary X t)) (b a))
  rw [ContinuousLinearMap.comp_apply, hb, map_smul,
    ContinuousLinearMap.cfc_apply_of_apply_eq_smul _ X (hb a) h0.isSelfAdjoint.isStarNormal,
    Complex.norm_real, Real.norm_of_nonneg (hx a).1.le, mul_smul] at h
  exact smul_right_injective K (Complex.ofReal_ne_zero.2 (hx a).1.ne') h

/-- Step <1>5: the matrix elements of the difference of a probe and its time translate. -/
private theorem inner_timeTranslate_sub (h0 : 0 ≤ X) (hb : ∀ a, X (b a) = (x a : ℂ) • b a)
    (hx : ∀ a, x a ∈ Set.Ioc (0 : ℝ) 1) (B : K →L[ℂ] K) (t : ℝ) (a c : κ) :
    ⟪b c, (timeTranslate X t B - B) (b a)⟫_ℂ =
      (Complex.exp ((t * (Real.log (x a) - Real.log (x c)) : ℝ) * Complex.I) - 1) *
        ⟪b c, B (b a)⟫_ℂ := by
  rw [sub_apply, inner_sub_right, timeTranslate, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    b.inner_apply_of_apply_eq_smul (stripUnitary_apply h0 hb hx t),
    stripUnitary_apply h0 hb hx, map_smul, inner_smul_right, ← mul_assoc, ← Complex.exp_add,
    sub_mul, one_mul]
  congr 3
  push_cast
  ring

/-- Step <1>6: the trace weighted by the heat. -/
private theorem re_trace_comp_adjoint_comp (h0 : 0 ≤ X) (hb : ∀ a, X (b a) = (x a : ℂ) • b a)
    (D : K →L[ℂ] K) :
    (LinearMap.trace ℂ K ((X ∘L ContinuousLinearMap.adjoint D ∘L D : K →L[ℂ] K) :
      K →ₗ[ℂ] K)).re = ∑ a, ∑ c, x a * ‖⟪b c, D (b a)⟫_ℂ‖ ^ 2 := by
  refine (LinearMap.re_trace_mul_of_eigenbasis b _ h0.isSelfAdjoint hb).trans
    (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [← Finset.mul_sum, b.sum_sq_norm_inner_right]
  congr 1
  exact (D.apply_norm_sq_eq_inner_adjoint_right (b a)).symm

/-- Step <1>13: the matrix elements of the escaping part. -/
private theorem inner_escape (h0 : 0 ≤ X) (hb : ∀ a, X (b a) = (x a : ℂ) • b a)
    (B : K →L[ℂ] K) (q r : ℝ) (a c : κ) :
    ⟪b c, ((1 - energyBand X q) ∘L B ∘L energyBand X r) (b a)⟫_ℂ =
      if r ≤ x a ∧ x c < q then ⟪b c, B (b a)⟫_ℂ else 0 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    b.inner_apply_of_apply_eq_smul (one_sub_energyBand_apply h0 hb q),
    energyBand_apply h0 hb, map_smul, inner_smul_right]
  by_cases h : r ≤ x a <;> by_cases h' : q ≤ x c <;> simp [h, h', not_lt.2, not_le.1]

end Eigenbasis

/-- A positive operator has an orthonormal eigenbasis with real eigenvalues. -/
private theorem exists_eigenbasis {X : K →L[ℂ] K} (h0 : 0 ≤ X) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ K)) ℂ K) (x : Fin (Module.finrank ℂ K) → ℝ),
      ∀ a, X (b a) = (x a : ℂ) • b a :=
  have hs := h0.isSelfAdjoint.isSymmetric
  ⟨hs.eigenvectorBasis rfl, hs.eigenvalues rfl, hs.apply_eigenvectorBasis rfl⟩

/-- In an orthonormal eigenbasis of the heat, the thermal defect is the sum of the squared matrix
elements of the probe, weighted by the eigenvalue and by `2 (1 - sinc)` of the energy transfer.
`module: thermal-escape-test.formula` -/
theorem thermalDefect_eq_sum (X : K →L[ℂ] K) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ K)
    (x : κ → ℝ) (hb : ∀ a, X (b a) = (x a : ℂ) • b a) (B : K →L[ℂ] K) (δ : ℝ) (hδ : 0 < δ) :
    thermalDefect X δ B =
      2 * ∑ a, ∑ c, x a * ‖⟪b c, B (b a)⟫_ℂ‖ ^ 2 *
        (1 - Real.sinc (δ * (Real.log (x a) - Real.log (x c)))) := by
  have hx := eigenvalue_mem_Ioc h0 h1 hinj hb
  simp_rw [thermalDefect, re_trace_comp_adjoint_comp h0 hb, inner_timeTranslate_sub h0 hb hx,
    norm_mul, mul_pow]
  rw [intervalIntegral.integral_finsetSum fun a _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun c _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [mul_left_comm (x a), mul_comm (‖_ - _‖ ^ 2)]
  rw [intervalIntegral.integral_const_mul, mul_left_comm,
    Real.mean_norm_exp_mul_I_sub_one_sq _ hδ]
  ring

/-- Step <1>11: the thermal defect is nonnegative. -/
private theorem thermalDefect_nonneg (X : K →L[ℂ] K) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (B : K →L[ℂ] K) (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ thermalDefect X δ B := by
  obtain ⟨b, x, hb⟩ := exists_eigenbasis h0
  rw [thermalDefect_eq_sum X h0 h1 hinj _ _ hb B δ hδ]
  refine mul_nonneg zero_le_two (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦ ?_)
  have := (eigenvalue_mem_Ioc h0 h1 hinj hb a).1
  exact mul_nonneg (by positivity) (sub_nonneg.2 (Real.sinc_le_one _))

-- `hr` belongs to the stated interface, but for `r > 1` the band is `0` and the bound is trivial.
set_option linter.unusedVariables false in
/-- The part of a probe that maps the energy band above `r` to the complement of the band above a
much smaller threshold `q` is bounded by the thermal defect.
`module: thermal-escape-test.low_band` -/
theorem band_le_thermalDefect (X : K →L[ℂ] K) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (B : K →L[ℂ] K) (δ : ℝ) (hδ : 0 < δ) (r q : ℝ) (hq : 0 < q)
    (hr : r ≤ 1) (h : q ≤ r * Real.exp (-2 / δ)) :
    r * ‖(1 - energyBand X q) ∘L B ∘L energyBand X r‖ ^ 2 ≤ thermalDefect X δ B := by
  obtain ⟨b, x, hb⟩ := exists_eigenbasis h0
  have hx := eigenvalue_mem_Ioc h0 h1 hinj hb
  have hr0 : 0 < r := pos_of_mul_pos_left (hq.trans_le h) (Real.exp_pos _).le
  rw [thermalDefect_eq_sum X h0 h1 hinj b x hb B δ hδ]
  refine (mul_le_mul_of_nonneg_left (b.opNorm_sq_le_sum _) hr0.le).trans ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
  rw [inner_escape h0 hb]
  have hxa := (hx a).1
  split_ifs with hac
  · have hlog : 2 ≤ δ * (Real.log (x a) - Real.log (x c)) := by
      have e1 := Real.log_le_log hr0 hac.1
      have e2 := Real.log_le_log (hx c).1 (hac.2.le.trans h)
      rw [Real.log_mul hr0.ne' (Real.exp_pos _).ne', Real.log_exp] at e2
      calc 2 = δ * (2 / δ) := by field
        _ ≤ _ := by
          gcongr
          linarith [neg_div δ 2]
    have hsinc := Real.sinc_le_half (hlog.trans (le_abs_self _))
    set n := ‖⟪b c, B (b a)⟫_ℂ‖ ^ 2
    have hn : 0 ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hac.1 hn, mul_nonneg hxa.le hn]
  · have := sub_nonneg.2 (Real.sinc_le_one (δ * (Real.log (x a) - Real.log (x c))))
    rw [norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity

/-- Step <1>16: an upper bound on the thermal defect by the trace of the heat outside a band and the
escaping part of the probe. -/
private theorem thermalDefect_le (X : K →L[ℂ] K) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (B : K →L[ℂ] K) {M : ℝ} (hM : ‖B‖ ≤ M) {δ : ℝ} (hδ : 0 < δ)
    {r q : ℝ} (hq : 0 < q) (hqr : q ≤ r) :
    thermalDefect X δ B ≤
      4 * M ^ 2 * (LinearMap.trace ℂ K ((X ∘L (1 - energyBand X r) : K →L[ℂ] K) :
        K →ₗ[ℂ] K)).re +
      (4 * ‖(1 - energyBand X q) ∘L B ∘L energyBand X r‖ ^ 2 +
        δ ^ 2 * Real.log q ^ 2 * M ^ 2 / 3) * (LinearMap.trace ℂ K (X : K →ₗ[ℂ] K)).re := by
  obtain ⟨b, x, hb⟩ := exists_eigenbasis h0
  have hx := eigenvalue_mem_Ioc h0 h1 hinj hb
  have ht : (LinearMap.trace ℂ K (X : K →ₗ[ℂ] K)).re = ∑ a, x a := by
    have h := LinearMap.re_trace_mul_of_eigenbasis b 1 h0.isSelfAdjoint hb
    rw [mul_one] at h
    simpa using h
  have ht' : (LinearMap.trace ℂ K ((X ∘L (1 - energyBand X r) : K →L[ℂ] K) : K →ₗ[ℂ] K)).re =
      ∑ a, x a * (if r ≤ x a then 0 else 1) := by
    refine (LinearMap.re_trace_mul_of_eigenbasis b _ h0.isSelfAdjoint hb).trans
      (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [one_sub_energyBand_apply h0 hb, inner_smul_right, Complex.re_ofReal_mul]
    simp
  set S := (1 - energyBand X q) ∘L B ∘L energyBand X r with hS
  have hrow (T : K →L[ℂ] K) (a) : ∑ c, ‖⟪b c, T (b a)⟫_ℂ‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    rw [b.sum_sq_norm_inner_right]
    gcongr
    simpa using T.le_opNorm (b a)
  have hB (a) : ∑ c, ‖⟪b c, B (b a)⟫_ℂ‖ ^ 2 ≤ M ^ 2 := (hrow B a).trans (by gcongr)
  rw [thermalDefect_eq_sum X h0 h1 hinj b x hb B δ hδ, ht, ht', Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hxa := (hx a).1
  simp_rw [mul_assoc (x a), ← Finset.mul_sum]
  set L := δ ^ 2 * Real.log q ^ 2 / 3 with hL
  have hL0 : 0 ≤ L := by positivity
  suffices h : 2 * ∑ c, ‖⟪b c, B (b a)⟫_ℂ‖ ^ 2 *
      (1 - Real.sinc (δ * (Real.log (x a) - Real.log (x c)))) ≤
      4 * M ^ 2 * (if r ≤ x a then 0 else 1) + (4 * ‖S‖ ^ 2 + L * M ^ 2) by
    have := mul_le_mul_of_nonneg_left h hxa.le
    rw [hL] at this
    linarith
  by_cases hra : r ≤ x a
  · rw [ite_eq_left hra, mul_zero, zero_add]
    calc _ = ∑ c, 2 * (‖⟪b c, B (b a)⟫_ℂ‖ ^ 2 *
          (1 - Real.sinc (δ * (Real.log (x a) - Real.log (x c))))) := Finset.mul_sum ..
      _ ≤ ∑ c, (4 * ‖⟪b c, S (b a)⟫_ℂ‖ ^ 2 + L * ‖⟪b c, B (b a)⟫_ℂ‖ ^ 2) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [hS, inner_escape h0 hb]
        set n := ‖⟪b c, B (b a)⟫_ℂ‖ ^ 2 with hn'
        have hn : 0 ≤ n := by positivity
        by_cases hc : x c < q
        · rw [ite_eq_left ⟨hra, hc⟩, ← hn']
          nlinarith [Real.neg_one_le_sinc (δ * (Real.log (x a) - Real.log (x c))),
            mul_nonneg hL0 hn]
        · rw [ite_eq_right fun h ↦ hc h.2]
          have e1 := Real.log_le_log hq (hqr.trans hra)
          have e2 := Real.log_le_log hq (not_lt.1 hc)
          have e3 := Real.log_nonpos hxa.le (hx a).2
          have e4 := Real.log_nonpos (hx c).1.le (hx c).2
          have e5 : (Real.log (x a) - Real.log (x c)) ^ 2 ≤ Real.log q ^ 2 :=
            sq_le_sq' (by linarith) (by linarith) |>.trans_eq (neg_sq _)
          have e6 := Real.one_sub_sinc_le (δ * (Real.log (x a) - Real.log (x c)))
          have e7 : 1 - Real.sinc (δ * (Real.log (x a) - Real.log (x c))) ≤ L / 2 := by
            rw [mul_pow] at e6
            have := mul_le_mul_of_nonneg_left e5 (sq_nonneg δ)
            rw [hL]
            linarith
          have := mul_le_mul_of_nonneg_left e7 hn
          rw [norm_zero]
          linarith
      _ ≤ 4 * ‖S‖ ^ 2 + L * M ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        gcongr
        exacts [hrow S a, hB a]
  · rw [ite_eq_right hra, mul_one]
    have : ∑ c, ‖⟪b c, B (b a)⟫_ℂ‖ ^ 2 *
        (1 - Real.sinc (δ * (Real.log (x a) - Real.log (x c)))) ≤ M ^ 2 * 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hB a) zero_le_two)
      rw [Finset.sum_mul]
      gcongr with c
      linarith [Real.neg_one_le_sinc (δ * (Real.log (x a) - Real.log (x c)))]
    have h3 : 0 ≤ 4 * ‖S‖ ^ 2 + L * M ^ 2 := by positivity
    linarith

end Finite

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- Step <1>17: thermal continuity excludes escape to high energy. -/
private theorem HeatLimit.ThermallyContinuous.noEscape {P : HeatLimit l K G 𝓗}
    {B : ∀ i, K i →L[ℂ] K i} (h : P.ThermallyContinuous B) : P.NoEscape B := by
  intro r hr ε hε
  obtain ⟨δ₀, hδ₀, hd⟩ := h (r * ε ^ 2) (mul_pos hr.1 (by positivity))
  have hδ : 0 < δ₀ / 2 := half_pos hδ₀
  have hexp : Real.exp (-2 / (δ₀ / 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hδ.le)
  refine ⟨r * Real.exp (-2 / (δ₀ / 2)), ⟨mul_pos hr.1 (Real.exp_pos _),
    (mul_le_of_le_one_right hr.1.le hexp).trans hr.2⟩, fun q hq ↦ ?_⟩
  filter_upwards [hd _ ⟨hδ, half_lt_self hδ₀⟩] with i hi
  have hn (C : K i →L[ℂ] K i) := thermalDefect_nonneg (P.heat i) (P.heat_nonneg i)
    (P.heat_le_one i) (P.heat_injective i) C _ hδ
  have hl (C : K i →L[ℂ] K i) := band_le_thermalDefect (P.heat i) (P.heat_nonneg i)
    (P.heat_le_one i) (P.heat_injective i) C _ hδ r q hq.1 hr.2 hq.2
  have key (C : K i →L[ℂ] K i) (hC : thermalDefect (P.heat i) (δ₀ / 2) C ≤ r * ε ^ 2) :
      ‖(1 - energyBand (P.heat i) q) ∘L C ∘L energyBand (P.heat i) r‖ ≤ ε :=
    (sq_le_sq₀ (norm_nonneg _) hε.le).1 (le_of_mul_le_mul_left ((hl C).trans hC) hr.1)
  exact ⟨key _ (by linarith [hn (ContinuousLinearMap.adjoint (B i))]),
    key _ (by linarith [hn (B i)])⟩

/-- Step <1>18: without escape to high energy, a bounded family is thermally continuous. -/
private theorem HeatLimit.NoEscape.thermallyContinuous {P : HeatLimit l K G 𝓗}
    {B : ∀ i, K i →L[ℂ] K i} (h : P.NoEscape B) {M : ℝ} (hB : ∀ i, ‖B i‖ ≤ M) :
    P.ThermallyContinuous B := by
  intro ε hε
  set τ := (extendedTraceNorm P.limitHeat).toReal + 1
  have hτ : 0 < τ := by positivity
  have hτ' := P.tendsto_heat_and_trace.2.eventually_le_const (lt_add_one _)
  obtain ⟨r, hr, htail⟩ := P.trace_tail (ε / (24 * (M ^ 2 + 1))) (by positivity)
  obtain ⟨q₀, hq₀, hesc⟩ := h r hr (√(ε / (24 * τ))) (by positivity)
  set q := min q₀ r
  have hq : 0 < q := lt_min hq₀.1 hr.1
  set δ₀ := √(ε / (2 * τ * (M ^ 2 + 1) * (Real.log q ^ 2 + 1))) with hδ₀
  refine ⟨δ₀, by positivity, fun δ hδ ↦ ?_⟩
  filter_upwards [hτ', htail r ⟨hr.1, le_rfl⟩, hesc q ⟨hq, min_le_left _ _⟩] with i h1 h2 h3
  have key (C : K i →L[ℂ] K i) (hC : ‖C‖ ≤ M)
      (hS : ‖(1 - energyBand (P.heat i) q) ∘L C ∘L energyBand (P.heat i) r‖ ≤
        √(ε / (24 * τ))) : thermalDefect (P.heat i) δ C ≤ ε / 2 := by
    refine (thermalDefect_le (P.heat i) (P.heat_nonneg i) (P.heat_le_one i) (P.heat_injective i)
      C hC hδ.1 hq (min_le_right _ _)).trans ?_
    have e1 : 4 * M ^ 2 * (ε / (24 * (M ^ 2 + 1))) ≤ ε / 6 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e2 : ‖(1 - energyBand (P.heat i) q) ∘L C ∘L energyBand (P.heat i) r‖ ^ 2 ≤
        ε / (24 * τ) := by
      rw [← Real.sq_sqrt (show 0 ≤ ε / (24 * τ) by positivity)]
      gcongr
    have e3 : δ ^ 2 * Real.log q ^ 2 * M ^ 2 ≤ ε / (2 * τ) := by
      have e4 : δ ^ 2 ≤ ε / (2 * τ * (M ^ 2 + 1) * (Real.log q ^ 2 + 1)) := by
        rw [← Real.sq_sqrt (x := ε / (2 * τ * (M ^ 2 + 1) * (Real.log q ^ 2 + 1))) (by positivity)]
        exact pow_le_pow_left₀ hδ.1.le hδ.2.le 2
      calc _ ≤ ε / (2 * τ * (M ^ 2 + 1) * (Real.log q ^ 2 + 1)) * (Real.log q ^ 2 + 1) *
            (M ^ 2 + 1) := by gcongr <;> linarith
        _ = _ := by field
    have e5 : 0 ≤ (LinearMap.trace ℂ (K i) (P.heat i : K i →ₗ[ℂ] K i)).re :=
      (Complex.nonneg_iff.mp (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (P.heat_nonneg i)).toLinearMap.trace_nonneg).1
    calc _ ≤ 4 * M ^ 2 * (ε / (24 * (M ^ 2 + 1))) +
          (4 * (ε / (24 * τ)) + ε / (2 * τ) / 3) * τ := by gcongr
      _ ≤ ε / 6 + (4 * (ε / (24 * τ)) + ε / (2 * τ) / 3) * τ := by gcongr
      _ = ε / 2 := by field
  have hadj : ‖ContinuousLinearMap.adjoint (B i)‖ ≤ M :=
    (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (B i)).trans_le (hB i)
  linarith [key _ (hB i) h3.1, key _ hadj h3.2]

/-- A bounded family of probes on a heat limit is thermally continuous if and only if it does not
escape to high energy. The filter is arbitrary.
`module: thermal-escape-test.equivalence` -/
theorem HeatLimit.thermallyContinuous_iff_noEscape (P : HeatLimit l K G 𝓗)
    (B : ∀ i, K i →L[ℂ] K i) (hB : ∃ M : ℝ, ∀ i, ‖B i‖ ≤ M) :
    P.ThermallyContinuous B ↔ P.NoEscape B :=
  ⟨fun h ↦ h.noEscape, fun h ↦ hB.elim fun _ hM ↦ h.thermallyContinuous hM⟩

end CftAnyons
