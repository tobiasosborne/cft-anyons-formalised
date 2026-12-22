/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UltralocalNet
public import Mathlib.Analysis.Fourier.AddCircle
import CftAnyons.ForMathlib.FourierCorrelation
import CftAnyons.ForMathlib.PowerSeriesNormProd
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# A one-sided Fourier series that vanishes on an arc is zero

A square integrable function on the circle that vanishes almost everywhere on a nonempty open set,
and whose Fourier coefficients vanish below or above some index, is zero almost everywhere.

The proof needs no functions on the disc. A correlation of `f` with a function supported near `0`
has an absolutely convergent Fourier series and vanishes on an open set. Finitely many translates of
this set cover the circle, so a finite product of translates of the correlation is zero. The product
of the corresponding formal power series is then zero, and `ℂ⟦X⟧` has no zero divisors.
-/

@[expose] public section

open AddCircle MeasureTheory Set
open scoped ComplexConjugate Pointwise Topology

namespace CftAnyons

variable {T : ℝ} [Fact (0 < T)]

omit [Fact (0 < T)] in
private theorem fourier_natCast_eq_pow (n : ℕ) (t : AddCircle T) :
    fourier (n : ℤ) t = fourier 1 t ^ n := by
  simp [fourier_apply, toCircle_nsmul]

/-- A power series that converges absolutely on the unit circle and vanishes there is zero. -/
private theorem powerSeries_eq_zero {q : PowerSeries ℂ}
    (hq : Summable fun n ↦ ‖PowerSeries.coeff n q‖)
    (h : ∀ t : AddCircle T, ∑' n, PowerSeries.coeff n q * fourier 1 t ^ n = 0) : q = 0 := by
  let c : ℤ → ℂ := Function.extend ((↑) : ℕ → ℤ) (fun n ↦ PowerSeries.coeff n q) 0
  have hinj : Function.Injective ((↑) : ℕ → ℤ) := Nat.cast_injective
  have hc (n : ℕ) : c n = PowerSeries.coeff n q := hinj.extend_apply _ _ n
  have hc₀ (k : ℤ) (hk : k ∉ range ((↑) : ℕ → ℤ)) : c k = 0 :=
    Function.extend_apply' _ _ _ hk
  have hnorm : Summable (‖c ·‖) := by
    rw [← hinj.summable_iff fun k hk ↦ by rw [hc₀ k hk, norm_zero]]
    simpa only [Function.comp_def, hc] using hq
  have hsum (t : AddCircle T) : HasSum (fun k ↦ fourier k t • c k) 0 := by
    rw [← hinj.hasSum_iff fun k hk ↦ by rw [hc₀ k hk, smul_zero], ← h t]
    simp only [Function.comp_def, hc, smul_eq_mul, fourier_natCast_eq_pow, mul_comm _ (_ ^ _)]
    refine (Summable.of_norm ?_).hasSum
    simpa [← fourier_natCast_eq_pow] using hq
  have h₀ := fourierCoeff_eq_of_hasSum_of_summable_norm (f := (0 : AddCircle T → ℂ)) hsum hnorm
  ext n
  rw [← hc, ← h₀]
  simp [fourierCoeff]

/-- If a one-sided absolutely convergent Fourier series vanishes on a nonempty open set, then its
coefficients are zero. -/
private theorem coeff_eq_zero_of_open {a : ℕ → ℂ} (ha : Summable (‖a ·‖)) {V : Set (AddCircle T)}
    (hV : IsOpen V) (hne : V.Nonempty) (h : ∀ t ∈ V, ∑' n, a n * fourier 1 t ^ n = 0) : a = 0 := by
  obtain ⟨F, hF⟩ := compact_covered_by_add_left_translates (isCompact_univ (X := AddCircle T))
    (hV.interior_eq.symm ▸ hne)
  let p (s : AddCircle T) : PowerSeries ℂ := .mk fun n ↦ a n * fourier 1 s ^ n
  have hp (s t : AddCircle T) (n : ℕ) :
      PowerSeries.coeff n (p s) * fourier 1 t ^ n = a n * fourier 1 (s + t) ^ n := by
    rw [PowerSeries.coeff_mk, mul_assoc, ← mul_pow]
    simp [fourier_apply, toCircle_add]
  have hps (t : AddCircle T) (s) (_ : s ∈ F) :
      Summable fun n ↦ ‖PowerSeries.coeff n (p s) * fourier 1 t ^ n‖ := by
    simp only [hp]
    simpa [← fourier_natCast_eq_pow] using ha
  have hprod : ∏ s ∈ F, p s = 0 := by
    refine powerSeries_eq_zero (T := T) ?_ fun t ↦ ?_
    · simpa [fourier_eval_zero] using
        PowerSeries.summable_norm_coeff_prod_mul_pow F p _ (hps 0)
    · rw [PowerSeries.tsum_coeff_prod_mul_pow F p _ (hps t)]
      obtain ⟨s, hs, hst⟩ := mem_iUnion₂.mp (hF (mem_univ t))
      refine Finset.prod_eq_zero hs ?_
      simpa only [hp] using h (s + t) hst
  obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.mp hprod
  ext n
  have hn : a n * fourier 1 s ^ n = 0 := by
    rw [← PowerSeries.coeff_mk n fun n ↦ a n * fourier 1 s ^ n]
    exact congrArg (PowerSeries.coeff n) hs
  refine (mul_eq_zero.mp hn).resolve_right (pow_ne_zero _ ?_)
  simp [fourier_apply]

/-- A square integrable function on the circle that vanishes almost everywhere on a nonempty open
set and whose Fourier coefficients vanish below some index is zero almost everywhere.
`module: arc-uniqueness.below` -/
theorem ae_eq_zero_of_fourierCoeff_eq_zero_of_lt {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle) {U : Set (AddCircle T)} (hU : IsOpen U) (hne : U.Nonempty)
    (h₀ : ∀ᵐ t ∂haarAddCircle, t ∈ U → f t = 0)
    (N : ℤ) (hN : ∀ n < N, fourierCoeff f n = 0) : f =ᵐ[haarAddCircle] 0 := by
  refine hf.ae_eq_zero_of_fourierCoeff_eq_zero fun k ↦ ?_
  obtain hk | hk := lt_or_ge k N
  · exact hN k hk
  -- Open sets `V` and `B ∋ 0` with `V + B ⊆ U`.
  obtain ⟨u, hu⟩ := hne
  have hmem : (fun p : AddCircle T × AddCircle T ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 (u, 0) :=
    (hU.preimage continuous_add).mem_nhds (by simpa using hu)
  obtain ⟨V, B, hV, huV, hB, h0B, hVB⟩ := mem_nhds_prod_iff'.mp hmem
  -- The correlation with the character `k` cut off to `B`.
  let g : AddCircle T → ℂ := B.indicator (fourier k)
  have hg : MemLp g 2 haarAddCircle :=
    ((fourier k).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)).indicator
      hB.measurableSet.nullMeasurableSet
  have hgk : fourierCoeff g k ≠ 0 := by
    have h (t : AddCircle T) : fourier (-k) t • g t = B.indicator (fun _ ↦ (1 : ℂ)) t := by
      by_cases ht : t ∈ B
      · simp only [g, indicator_of_mem ht, smul_eq_mul, ← fourier_add, neg_add_cancel,
          fourier_zero]
      · simp only [g, indicator_of_notMem ht, smul_zero]
    simp only [fourierCoeff, h]
    rw [integral_indicator_const _ hB.measurableSet]
    simpa [measureReal_eq_zero_iff] using (hB.measure_pos haarAddCircle ⟨0, h0B⟩).ne'
  have hzero (t : AddCircle T) (ht : t ∈ V) :
      ∫ s, conj (g s) * f (t + s) ∂haarAddCircle = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(measurePreserving_add_left haarAddCircle t).quasiMeasurePreserving.ae h₀]
      with s hs
    by_cases hsB : s ∈ B
    · rw [hs (hVB (mk_mem_prod ht hsB)), mul_zero, Pi.zero_apply]
    · simp [g, indicator_of_notMem hsB]
  -- Its Fourier series, shifted so that it starts at `0`.
  let b (n : ℤ) : ℂ := conj (fourierCoeff g n) * fourierCoeff f n
  let a (m : ℕ) : ℂ := b (N + m)
  have hinj : Function.Injective fun m : ℕ ↦ N + (m : ℤ) :=
    (add_right_injective N).comp Nat.cast_injective
  have hsum := hg.hasSum_fourier_correlation hf
  have ha : Summable (‖a ·‖) := by
    have h := (hsum 0).summable.norm
    simp only [fourier_eval_zero, mul_one] at h
    exact h.comp_injective hinj
  have hVa (t : AddCircle T) (ht : t ∈ V) : ∑' m, a m * fourier 1 t ^ m = 0 := by
    have h := hsum t
    rw [hzero t ht, ← hinj.hasSum_iff] at h
    · have h' := (h.mul_left (fourier (-N) t)).tsum_eq
      rw [mul_zero] at h'
      rw [← h']
      refine tsum_congr fun m ↦ ?_
      have hm : fourier (m : ℤ) t = fourier (-N) t * fourier (N + (m : ℤ)) t := by
        rw [← fourier_add, neg_add_cancel_left]
      rw [← fourier_natCast_eq_pow, hm]
      simp only [a, b, Function.comp_apply]
      ring
    · intro n hn
      have hn' : n < N := by
        by_contra! hle
        exact hn ⟨(n - N).toNat, by simp [Int.toNat_of_nonneg (sub_nonneg.mpr hle)]⟩
      rw [hN n hn', mul_zero, zero_mul]
  have hak := congrFun (coeff_eq_zero_of_open ha hV ⟨u, huV⟩ hVa) (k - N).toNat
  simp only [a, b, Int.toNat_of_nonneg (sub_nonneg.mpr hk), add_sub_cancel, Pi.zero_apply] at hak
  exact (mul_eq_zero.mp hak).resolve_left ((map_ne_zero _).mpr hgk)

/-- A square integrable function on the circle that vanishes almost everywhere on a nonempty open
set and whose Fourier coefficients vanish above some index is zero almost everywhere.
`module: arc-uniqueness.above` -/
theorem ae_eq_zero_of_fourierCoeff_eq_zero_of_gt {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle) {U : Set (AddCircle T)} (hU : IsOpen U) (hne : U.Nonempty)
    (h₀ : ∀ᵐ t ∂haarAddCircle, t ∈ U → f t = 0)
    (N : ℤ) (hN : ∀ n > N, fourierCoeff f n = 0) : f =ᵐ[haarAddCircle] 0 := by
  have hneg := Measure.measurePreserving_neg (haarAddCircle : Measure (AddCircle T))
  have h : (fun t ↦ f (-t)) =ᵐ[haarAddCircle] 0 :=
    ae_eq_zero_of_fourierCoeff_eq_zero_of_lt (hf.comp_measurePreserving hneg) hU.neg hne.neg
      (hneg.quasiMeasurePreserving.ae h₀) (-N) fun n hn ↦ by
        rw [fourierCoeff_comp_neg]
        exact hN _ (lt_neg_of_lt_neg hn)
  simpa [Function.comp_def] using! hneg.quasiMeasurePreserving.ae_eq_comp h

/-- A square integrable function of the turn that vanishes on a proper arc and whose Fourier
coefficients vanish below or above some index is zero. `module: arc-uniqueness.arc` -/
theorem eq_zero_of_arcProjection_eq_zero_of_fourierCoeff (I : ProperArc) (f : TurnL2)
    (hf : arcProjection I f = 0) (N : ℤ)
    (hN : (∀ n < N, fourierCoeff f n = 0) ∨ ∀ n > N, fourierCoeff f n = 0) : f = 0 := by
  have hae : ae (volume : Measure (AddCircle (1 : ℝ))) = ae haarAddCircle := by
    rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hc : Continuous (circleTurnPoint_periodic.lift : AddCircle (1 : ℝ) → OnePoint ℝ) :=
    continuous_circleTurnPoint.quotient_lift _
  have hU := I.isOpen.preimage hc
  have hne : (circleTurnPoint_periodic.lift ⁻¹' (I : Set (OnePoint ℝ))).Nonempty := by
    obtain ⟨q, hq⟩ := I.property.2.1.nonempty
    obtain ⟨t, rfl⟩ := circleTurnPoint_surjective q
    exact ⟨t, hq⟩
  have h₀ := (Lp.indicatorCLM_apply_eq_zero_iff ℂ I.measurableSet_turns f).mp hf
  have hL := (Lp.memLp f).haarAddCircle
  rw [Lp.eq_zero_iff_ae_eq_zero]
  rw [hae] at h₀ ⊢
  exact hN.elim (ae_eq_zero_of_fourierCoeff_eq_zero_of_lt hL hU hne h₀ N)
    (ae_eq_zero_of_fourierCoeff_eq_zero_of_gt hL hU hne h₀ N)

end CftAnyons
