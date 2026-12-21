/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EnergyBand
public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import CftAnyons.Results.Limits.HeatBands
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Order.Interval.Set.Infinite

/-! # Finite energy bands and their bounded generators -/

@[expose] public section

open ContinuousLinearMap Filter NormedSpace
open scoped ENNReal InnerProduct Topology

namespace CftAnyons

private theorem continuousOn_cutoff {s : Set ℝ} {r : ℝ} (hr : r ∉ s) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ s, r < x → ContinuousAt f x)
    (hg : ∀ x ∈ s, x < r → ContinuousAt g x) :
    ContinuousOn (fun x ↦ if r ≤ x then f x else g x) s := by
  intro x hx
  have hne : x ≠ r := fun h ↦ hr (h ▸ hx)
  rcases lt_or_gt_of_ne hne with h | h
  · apply ContinuousAt.continuousWithinAt
    apply (hg x hx h).congr
    filter_upwards [Iio_mem_nhds h] with y hy
    exact (ite_eq_right (not_le.mpr hy)).symm
  · apply ContinuousAt.continuousWithinAt
    apply (hf x hx h).congr
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact (ite_eq_left (le_of_lt hy)).symm

private noncomputable abbrev bandSymbol (r x : ℝ) : ℝ := if r ≤ x then 1 else 0

private theorem energyBand_eq_cfc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : H →L[ℂ] H) (r : ℝ) : energyBand X r = cfc (bandSymbol r) X := by
  unfold energyBand
  rfl

private theorem continuousOn_bandSymbol {s : Set ℝ} {r : ℝ} (hr : r ∉ s) :
    ContinuousOn (bandSymbol r) s :=
  continuousOn_cutoff hr (fun _ _ _ ↦ continuousAt_const) (fun _ _ _ ↦ continuousAt_const)

/-- Positive regular thresholds can be chosen to decrease to zero below any positive targets.

`module: cutoff-bands.thresholds` -/
theorem exists_strictAnti_band_thresholds {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hT : extendedTraceNorm X ≠ ⊤) (s : ℕ → ℝ) (hs : ∀ k, 0 < s k) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ k, 0 < r k ∧ r k ≤ s k ∧ r k ∉ spectrum ℝ X := by
  have hex (ρ : ℝ) (hρ : 0 < ρ) : ∃ q, q ∈ Set.Ioo 0 ρ ∧ q ∉ spectrum ℝ X := by
    have hfin := (finite_spectrum_of_extendedTraceNorm X h0 h1 hT (ρ / 2) (by positivity)).1
    by_contra! h
    apply (Set.Ioo_infinite (show ρ / 2 < ρ by linarith)).not_finite
    apply hfin.subset
    intro q hq
    exact ⟨h q ⟨by linarith [hq.1], hq.2⟩, hq.1.le⟩
  classical
  let pick (ρ : ℝ) (hρ : 0 < ρ) := (hex ρ hρ).choose
  have hpick (ρ : ℝ) (hρ : 0 < ρ) :
      pick ρ hρ ∈ Set.Ioo 0 ρ ∧ pick ρ hρ ∉ spectrum ℝ X := (hex ρ hρ).choose_spec
  let bound (k : ℕ) := min (s k) (1 / ((k : ℝ) + 1))
  have hb (k : ℕ) : 0 < bound k := lt_min (hs k) (by positivity)
  let seq : ℕ → {q : ℝ // 0 < q ∧ q ∉ spectrum ℝ X} := Nat.rec
    ⟨pick (bound 0) (hb 0), (hpick _ (hb 0)).1.1, (hpick _ (hb 0)).2⟩
    (fun k q ↦
      let h := lt_min (hb (k + 1)) q.2.1
      ⟨pick (min (bound (k + 1)) q.1) h, (hpick _ h).1.1, (hpick _ h).2⟩)
  have hbound (k : ℕ) : (seq k).1 < bound k := by
    cases k with
    | zero => exact (hpick _ (hb 0)).1.2
    | succ k =>
      exact (hpick _ (lt_min (hb (k + 1)) (seq k).2.1)).1.2.trans_le (min_le_left _ _)
  refine ⟨fun k ↦ (seq k).1, strictAnti_nat_of_succ_lt (fun k ↦ ?_), ?_, fun k ↦ ?_⟩
  · exact (hpick _ (lt_min (hb (k + 1)) (seq k).2.1)).1.2.trans_le (min_le_right _ _)
  · exact squeeze_zero (fun k ↦ (seq k).2.1.le)
      (fun k ↦ (hbound k).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  · exact ⟨(seq k).2.1, (hbound k).le.trans (min_le_left _ _), (seq k).2.2⟩

/-- A positive trace-class operator has finite-dimensional regular energy bands.

`module: cutoff-bands.finite` -/
theorem energyBand_isStarProjection_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : H →L[ℂ] H) (h0 : 0 ≤ X)
    (hT : extendedTraceNorm X ≠ ⊤) (r : ℝ) (hr : 0 < r) (hrX : r ∉ spectrum ℝ X) :
    IsStarProjection (energyBand X r) ∧
      FiniteDimensional ℂ (LinearMap.range (energyBand X r).toLinearMap) := by
  refine ⟨isStarProjection_energyBand h0 hrX, ?_⟩
  let c : ℝ := (1 + ‖X‖)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let Y := c • X
  have hsa := IsSelfAdjoint.of_nonneg h0
  have hY : cfc (fun x : ℝ ↦ c * x) X = Y := cfc_const_mul_id c X hsa
  have h0Y : 0 ≤ Y := by
    rw [← hY]
    exact cfc_nonneg (fun x hx ↦ mul_nonneg hc.le (spectrum_nonneg_of_nonneg h0 hx))
  have h1Y : Y ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg Y h0Y).mp
    rw [show ‖Y‖ = c * ‖X‖ by
      rw [show ‖Y‖ = ‖c • X‖ from rfl, norm_smul, Real.norm_of_nonneg hc.le]]
    exact (inv_mul_le_one₀ (by positivity : 0 < 1 + ‖X‖)).2 (by linarith)
  have hTY : extendedTraceNorm Y ≠ ⊤ := by
    change extendedTraceNorm ((c : ℂ) • X) ≠ ⊤
    rw [(extendedTraceNorm_isNorm X X (c : ℂ)).2.2.1]
    exact ENNReal.mul_ne_top (by simp) hT
  have hspec : spectrum ℝ Y = (fun x ↦ c * x) '' spectrum ℝ X := by
    rw [← hY]
    exact cfc_map_spectrum _ X hsa (by fun_prop)
  have hrY : c * r ∉ spectrum ℝ Y := by
    rw [hspec]
    rintro ⟨x, hx, hxr⟩
    exact hrX ((mul_left_cancel₀ hc.ne' hxr) ▸ hx)
  have hband : energyBand Y (c * r) = energyBand X r := by
    rw [energyBand_eq_cfc, energyBand_eq_cfc]
    have hcont : ContinuousOn (bandSymbol (c * r)) ((fun x ↦ c * x) '' spectrum ℝ X) := by
      rw [← hspec]
      exact continuousOn_bandSymbol hrY
    rw [← hY, ← cfc_comp' (bandSymbol (c * r)) (fun x ↦ c * x) X hcont (by fun_prop) hsa]
    apply cfc_congr
    intro x _
    simp only [bandSymbol, mul_le_mul_iff_right₀ hc]
  rw [← hband]
  exact (finite_spectrum_of_extendedTraceNorm Y h0Y h1Y hTY _ (mul_pos hc hr)).2 hrY

/-- An operator commuting with the heat also commutes with its energy band.

`module: cutoff-bands.commute` -/
theorem comp_energyBand_comm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : H →L[ℂ] H) (r : ℝ) (R : H →L[ℂ] H) (hRX : R ∘L X = X ∘L R) :
    R ∘L energyBand X r = energyBand X r ∘L R := by
  exact ((show Commute R X from hRX).symm.cfc_real _).symm.eq

/-- An energy band at a regular threshold at most one fixes every fixed vector of the heat.

`module: cutoff-bands.vacuum` -/
theorem energyBand_apply_of_fixed {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : H →L[ℂ] H) (h0 : 0 ≤ X) (r : ℝ)
    (hr1 : r ≤ 1) (hrX : r ∉ spectrum ℝ X) (Ω : H) (hΩ : X Ω = Ω) :
    energyBand X r Ω = Ω := by
  let f (x : ℝ) := if r ≤ x then 0 else (1 - x)⁻¹
  have hf : ContinuousOn f (spectrum ℝ X) :=
    continuousOn_cutoff hrX (fun _ _ _ ↦ continuousAt_const) fun x _ hx ↦
      (continuousAt_const.sub continuousAt_id).inv₀ (show 1 - x ≠ 0 by linarith)
  have hb := continuousOn_bandSymbol hrX
  have hsa := IsSelfAdjoint.of_nonneg h0
  have hfactor : energyBand X r - 1 = cfc f X * (X - 1) := by
    rw [energyBand_eq_cfc, ← cfc_one ℝ X hsa]
    calc
      cfc (bandSymbol r) X - cfc (1 : ℝ → ℝ) X =
          cfc (fun x ↦ bandSymbol r x - 1) X := (cfc_sub _ _ X hb continuousOn_const).symm
      _ = cfc (fun x ↦ f x * (id x - 1)) X := by
        apply cfc_congr
        intro x _
        by_cases hx : r ≤ x
        · simp [bandSymbol, f, hx]
        · simp only [bandSymbol, f, ite_eq_right hx, id_eq]
          have hn : (1 - x : ℝ) ≠ 0 := by linarith [lt_of_not_ge hx]
          field_simp
          ring
      _ = cfc f X * (X - cfc (1 : ℝ → ℝ) X) := by
        rw [cfc_mul f (fun x ↦ id x - 1) X hf (continuousOn_id.sub continuousOn_const),
          cfc_sub id _ X continuousOn_id continuousOn_const, cfc_id ℝ X hsa]
        rfl
  have h := DFunLike.congr_fun hfactor Ω
  change energyBand X r Ω - Ω = cfc f X (X Ω - Ω) at h
  exact sub_eq_zero.mp (by simpa [hΩ] using h)

/-- The band at the larger of two regular thresholds lies inside the band at the smaller one.

`module: cutoff-bands.mono` -/
theorem energyBand_comp_energyBand_of_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : H →L[ℂ] H) (r r' : ℝ) (hrX : r ∉ spectrum ℝ X)
    (hr'X : r' ∉ spectrum ℝ X) (hrr' : r' ≤ r) :
    energyBand X r' ∘L energyBand X r = energyBand X r := by
  by_cases hsa : IsSelfAdjoint X
  · rw [energyBand_eq_cfc, energyBand_eq_cfc]
    change cfc (bandSymbol r') X * cfc (bandSymbol r) X = cfc (bandSymbol r) X
    rw [← cfc_mul _ _ X (continuousOn_bandSymbol hr'X) (continuousOn_bandSymbol hrX)]
    apply cfc_congr
    intro x _
    by_cases hx : r ≤ x
    · simp [bandSymbol, hx, hrr'.trans hx]
    · simp [bandSymbol, hx]
  · have hzero (a : ℝ) : energyBand X a = 0 := by
      rw [energyBand_eq_cfc, cfc_apply_of_not_predicate X hsa]
    rw [hzero r', hzero r, zero_comp]

/-- The regular energy bands of a positive injective heat converge strongly to the identity.

`module: cutoff-bands.exhaust` -/
theorem tendsto_energyBand_apply {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : H →L[ℂ] H) (h0 : 0 ≤ X) (hinj : Function.Injective X) (r : ℕ → ℝ)
    (hr : ∀ k, 0 < r k ∧ r k ∉ spectrum ℝ X) (hr0 : Tendsto r atTop (𝓝 0)) (ξ : H) :
    Tendsto (fun k ↦ energyBand X (r k) ξ) atTop (𝓝 ξ) := by
  have hsa := IsSelfAdjoint.of_nonneg h0
  have hd : DenseRange X := by
    change Dense ((LinearMap.range X.toLinearMap : Submodule ℂ H) : Set H)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      hsa.isStarNormal.orthogonal_range]
    exact LinearMap.ker_eq_bot.mpr hinj
  let J (k : ℕ) := 1 - energyBand X (r k)
  have hJ (k : ℕ) : ‖J k‖ ≤ 1 :=
    (isStarProjection_energyBand h0 (hr k).2).one_sub.norm_le
  have hJX (k : ℕ) : ‖J k * X‖ ≤ r k := by
    have hb := continuousOn_bandSymbol (hr k).2
    have h : J k * X = cfc (fun x ↦ (1 - bandSymbol (r k) x) * id x) X := by
      rw [cfc_mul (fun x ↦ 1 - bandSymbol (r k) x) id X
        (continuousOn_const.sub hb) continuousOn_id,
        cfc_sub (fun _ : ℝ ↦ 1) _ X continuousOn_const hb, cfc_id ℝ X hsa,
        cfc_const (1 : ℝ) X hsa, map_one]
      change (1 - energyBand X (r k)) * X = _
      rw [energyBand_eq_cfc]
    rw [h]
    refine norm_cfc_le (hr k).1.le fun x hx ↦ ?_
    by_cases hx' : r k ≤ x
    · simpa [bandSymbol, hx'] using (hr k).1.le
    · simpa [bandSymbol, hx', Real.norm_of_nonneg (spectrum_nonneg_of_nonneg h0 hx)]
        using (lt_of_not_ge hx').le
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨_, hη, ⟨η, rfl⟩⟩ := hd.inter_open_nonempty (Metric.ball ξ (ε / 2))
    Metric.isOpen_ball ⟨ξ, Metric.mem_ball_self (by positivity)⟩
  have hη' : ‖ξ - X η‖ < ε / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hη
  have hlim : Tendsto (fun k ↦ r k * ‖η‖) atTop (𝓝 0) := by
    simpa using hr0.mul_const ‖η‖
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))] with k hk
  have heq : energyBand X (r k) ξ - ξ = -(J k ξ) := by simp [J, sub_apply]
  rw [dist_eq_norm, heq, norm_neg]
  calc
    ‖J k ξ‖ ≤ ‖J k (ξ - X η)‖ + ‖(J k * X) η‖ := by
      have h : J k ξ = J k (ξ - X η) + (J k * X) η := by simp [mul_apply_eq_comp, map_sub]
      conv_lhs => rw [h]
      exact norm_add_le _ _
    _ ≤ ‖ξ - X η‖ + r k * ‖η‖ :=
      add_le_add (((J k).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hJ k)))
        (((J k * X).le_opNorm η).trans (mul_le_mul_of_nonneg_right (hJX k) (norm_nonneg _)))
    _ < ε := by linarith

/-- On a regular energy band the truncated logarithm generates heat and real time.

`module: cutoff-bands.generator` -/
theorem exists_band_generator {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1) (r : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1) (hrX : r ∉ spectrum ℝ X) :
    ∃ A : H →L[ℂ] H, 0 ≤ A ∧ A ≤ ((-Real.log r : ℝ) : ℂ) • 1 ∧
      A ∘L energyBand X r = A ∧ energyBand X r ∘L A = A ∧
      (∀ R : H →L[ℂ] H, R ∘L X = X ∘L R → R ∘L A = A ∘L R) ∧
      (∀ t : ℝ, 0 ≤ t → exp (-(t : ℂ) • A) ∘L energyBand X r = (X ^ t) ∘L energyBand X r) ∧
      ∀ t : ℝ,
        exp (((t : ℂ) * Complex.I) • A) ∘L energyBand X r = stripUnitary X t ∘L energyBand X r := by
  let a (x : ℝ) := if r ≤ x then -Real.log x else 0
  let A := cfc a X
  have hsa := IsSelfAdjoint.of_nonneg h0
  have ha : ContinuousOn a (spectrum ℝ X) :=
    continuousOn_cutoff hrX
      (fun x _ hx ↦ (Real.continuousAt_log (ne_of_gt (hr.trans hx))).neg)
      (fun _ _ _ ↦ continuousAt_const)
  have hb := continuousOn_bandSymbol hrX
  have ha_bounds (x : ℝ) (hx : x ∈ spectrum ℝ X) : 0 ≤ a x ∧ a x ≤ -Real.log r := by
    have hx1 := (CFC.le_one_iff (R := ℝ) X hsa).mp h1 x hx
    by_cases h : r ≤ x
    · simp only [a, ite_eq_left h]
      exact ⟨neg_nonneg.mpr (Real.log_nonpos (hr.le.trans h) hx1),
        neg_le_neg (Real.log_le_log hr h)⟩
    · simp only [a, ite_eq_right h]
      exact ⟨le_rfl, neg_nonneg.mpr (Real.log_nonpos hr.le hr1)⟩
  have ha_mul : Set.EqOn (fun x ↦ a x * bandSymbol r x) a (spectrum ℝ X) := by
    intro x _
    by_cases h : r ≤ x <;> simp [a, bandSymbol, h]
  have hAP : A * energyBand X r = A := by
    rw [energyBand_eq_cfc, ← cfc_mul a _ X ha hb]
    exact cfc_congr ha_mul
  refine ⟨A, cfc_nonneg (fun x hx ↦ (ha_bounds x hx).1), ?_, hAP, ?_, ?_, ?_, ?_⟩
  · have h := cfc_le_algebraMap a (-Real.log r) X (fun x hx ↦ (ha_bounds x hx).2) ha hsa
    rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
    exact h
  · have hcomm : Commute (energyBand X r) A :=
      ((Commute.refl X).cfc_real (bandSymbol r)).symm.cfc_real a |>.symm
    exact hcomm.eq.trans hAP
  · intro R hRX
    exact ((show Commute R X from hRX).symm.cfc_real a).symm.eq
  · intro t ht
    have htA : exp (-(t : ℂ) • A) = cfc (fun x ↦ Real.exp (-t * a x)) X := by
      have hsmul : (-(t : ℂ)) • A = (-t : ℝ) • A := by
        simp only [neg_smul]
        exact congrArg Neg.neg (RCLike.real_smul_eq_coe_smul (K := ℂ) t A).symm
      rw [hsmul]
      change exp ((-t : ℝ) • cfc a X) = _
      rw [← cfc_const_mul (-t) a X ha, ← CFC.real_exp_eq_normedSpace_exp IsSelfAdjoint.cfc,
        cfc_comp' Real.exp (fun x ↦ -t * a x) X (by fun_prop) (continuousOn_const.mul ha) hsa]
    change exp (-(t : ℂ) • A) * energyBand X r = (X ^ t) * energyBand X r
    rw [htA, energyBand_eq_cfc, CFC.rpow_eq_cfc_real h0,
      ← cfc_mul (fun x ↦ Real.exp (-t * a x)) _ X
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ha)) hb,
      ← cfc_mul _ _ X (Real.continuous_rpow_const ht).continuousOn hb]
    apply cfc_congr
    intro x _
    by_cases h : r ≤ x
    · simp only [a, bandSymbol, ite_eq_left h, mul_one]
      rw [Real.rpow_def_of_pos (hr.trans_le h)]
      congr 1
      ring
    · simp [bandSymbol, h]
  · intro t
    let v (x : ℝ) := if r ≤ x then x⁻¹ else 0
    let g (z : ℂ) := z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)
    let ac (z : ℂ) := (a z.re : ℂ)
    let bc (z : ℂ) := (bandSymbol r z.re : ℂ)
    let vc (z : ℂ) := (v z.re : ℂ)
    let w : ℂ := (t : ℂ) * Complex.I
    have hv : ContinuousOn v (spectrum ℝ X) :=
      continuousOn_cutoff hrX
        (fun x _ hx ↦ continuousAt_id.inv₀ (ne_of_gt (hr.trans hx)))
        (fun _ _ _ ↦ continuousAt_const)
    have hre {z : ℂ} (hz : z ∈ spectrum ℂ X) : z.re ∈ spectrum ℝ X :=
      hsa.coe_mem_spectrum_complex.mp (hsa.mem_spectrum_eq_re hz ▸ hz)
    have hcont {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ X)) :
        ContinuousOn (fun z : ℂ ↦ (f z.re : ℂ)) (spectrum ℂ X) :=
      Complex.continuous_ofReal.comp_continuousOn
        (hf.comp Complex.continuous_re.continuousOn (fun _ ↦ hre))
    have hac : ContinuousOn ac (spectrum ℂ X) := hcont ha
    have hbc : ContinuousOn bc (spectrum ℂ X) := hcont hb
    have hvc : ContinuousOn vc (spectrum ℂ X) := hcont hv
    have hg : Continuous g := continuous_stripUnitary_symbol t
    have hA : A = cfc ac X := cfc_real_eq_complex a hsa
    have hP : energyBand X r = cfc bc X := (energyBand_eq_cfc X r).trans (cfc_real_eq_complex _ hsa)
    have hXV : X * cfc vc X = energyBand X r := by
      rw [hP]
      calc
        X * cfc vc X = cfc id X * cfc vc X := by rw [cfc_id ℂ X hsa.isStarNormal]
        _ = cfc bc X := ?_
      rw [← cfc_mul id vc X continuousOn_id hvc]
      apply cfc_congr
      intro z hz
      have hzre := hsa.mem_spectrum_eq_re hz
      by_cases h : r ≤ z.re
      · simp only [id_eq, vc, bc, v, bandSymbol, ite_eq_left h, Complex.ofReal_inv,
          Complex.ofReal_one]
        have hz0 : (z.re : ℂ) ≠ 0 := by exact_mod_cast (hr.trans_le h).ne'
        exact (congrArg (· * (z.re : ℂ)⁻¹) hzre).trans (mul_inv_cancel₀ hz0)
      · simp [vc, bc, v, bandSymbol, h]
    have hU : stripUnitary X t * energyBand X r = cfc g X * cfc vc X := by
      rw [← hXV, ← mul_assoc]
      exact congrArg (· * cfc vc X) (stripUnitary_comp X t (exists_stripUnitary X t))
    have hExp : exp (w • A) = cfc (fun z ↦ Complex.exp (w * ac z)) X := by
      rw [hA, ← cfc_const_mul w ac X hac, ← CFC.complex_exp_eq_normedSpace_exp (by infer_instance),
        cfc_comp' Complex.exp (fun z ↦ w * ac z) X (by fun_prop)
          (continuousOn_const.mul hac) hsa.isStarNormal]
    change exp (w • A) * energyBand X r = stripUnitary X t * energyBand X r
    rw [hU, hExp, hP, ← cfc_mul (fun z ↦ Complex.exp (w * ac z)) bc X
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hac)) hbc,
      ← cfc_mul g vc X hg.continuousOn hvc]
    apply cfc_congr
    intro z hz
    by_cases h : r ≤ z.re
    · have hp : 0 < z.re := hr.trans_le h
      have hzre := hsa.mem_spectrum_eq_re hz
      have hnorm : ‖z‖ = z.re := by
        conv_lhs => rw [hzre]
        rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
      simp only [ac, bc, vc, bandSymbol, a, v, g, ite_eq_left h, Complex.ofReal_one, mul_one,
        hnorm, Complex.ofReal_inv, Complex.ofReal_neg]
      calc
        Complex.exp (w * -(Real.log z.re : ℂ)) =
            Complex.exp (-(t * Real.log z.re) * Complex.I) := by
          congr 1
          simp only [w]
          ring
        _ = z * Complex.exp (-(t * Real.log z.re) * Complex.I) * (z.re : ℂ)⁻¹ := by
          have hz0 : (z.re : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
          have hz_inv : z * (z.re : ℂ)⁻¹ = 1 :=
            (congrArg (· * (z.re : ℂ)⁻¹) hzre).trans (mul_inv_cancel₀ hz0)
          rw [mul_comm z, mul_assoc, hz_inv, mul_one]
    · simp [bc, vc, bandSymbol, v, h]

end CftAnyons
