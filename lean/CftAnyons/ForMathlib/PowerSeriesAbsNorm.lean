/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ENNRealCauchyProduct
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Power series with absolutely summable coefficients

For a power series `f` over a normed ring, which need not be commutative, `PowerSeries.absNorm r f`
is `∑ ‖f_i‖ r ^ i` in `[0, ∞]`. It is subadditive and submultiplicative. Where it is finite, the
series can be evaluated at all scalars of norm at most `r`, and evaluation is multiplicative. The
values at small positive numbers determine the coefficients.
-/

@[expose] public section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace PowerSeries

variable {R : Type*} [NormedRing R]

/-- The sum of the norms of the coefficients of a power series, with the weights `r ^ i`. -/
noncomputable def absNorm (r : ℝ≥0) (f : R⟦X⟧) : ℝ≥0∞ := ∑' i, ‖coeff i f‖ₑ * (r : ℝ≥0∞) ^ i

/-- The weighted norm is subadditive. -/
theorem absNorm_add_le (r : ℝ≥0) (f g : R⟦X⟧) : absNorm r (f + g) ≤ absNorm r f + absNorm r g := by
  rw [absNorm, absNorm, absNorm, ← tsum_add]
  refine tsum_le_tsum fun i ↦ ?_
  rw [map_add, ← add_mul]
  gcongr
  exact eNorm_add_le _ _

/-- The weighted norm is submultiplicative. -/
theorem absNorm_mul_le (r : ℝ≥0) (f g : R⟦X⟧) : absNorm r (f * g) ≤ absNorm r f * absNorm r g := by
  rw [absNorm, absNorm, absNorm, ENNReal.tsum_mul_tsum_eq_tsum_sum_range]
  refine tsum_le_tsum fun n ↦ ?_
  rw [coeff_mul, ← Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ‖coeff i f‖ₑ * (r : ℝ≥0∞) ^ i * (‖coeff j g‖ₑ * (r : ℝ≥0∞) ^ j))]
  refine (mul_le_mul_left (eNorm_sum_le _ _) _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← mem_antidiagonal.mp hp, pow_add, mul_mul_mul_comm]
  gcongr
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
  exact_mod_cast nnNorm_mul_le _ _

/-- The weighted norm of the series `1`. The ring may be trivial, where `‖1‖ = 0`. -/
theorem absNorm_one_le (r : ℝ≥0) (h : ‖(1 : R)‖ ≤ 1) : absNorm r (1 : R⟦X⟧) ≤ 1 := by
  rw [absNorm, tsum_eq_single 0 fun i hi ↦ by rw [coeff_one, ite_eq_right hi, eNorm_zero, zero_mul]]
  rw [coeff_zero_one, pow_zero, mul_one, eNorm_eq_nnNorm]
  exact_mod_cast h

/-- A bound on the weighted norm, as a statement on real series. -/
theorem absNorm_le_coe_iff {r C : ℝ≥0} {f : R⟦X⟧} :
    absNorm r f ≤ C ↔ (Summable fun i ↦ ‖coeff i f‖ * (r : ℝ) ^ i) ∧
      ∑' i, ‖coeff i f‖ * (r : ℝ) ^ i ≤ C := by
  have e : absNorm r f = ∑' i, ((‖coeff i f‖₊ * r ^ i : ℝ≥0) : ℝ≥0∞) := by
    simp [absNorm, eNorm_eq_nnNorm]
  have e' (i : ℕ) : ‖coeff i f‖ * (r : ℝ) ^ i = ((‖coeff i f‖₊ * r ^ i : ℝ≥0) : ℝ) := by simp
  simp_rw [e, e', NNReal.summable_coe, ← NNReal.coe_tsum, NNReal.coe_le_coe]
  constructor
  · intro h
    have hs := ENNReal.tsum_coe_ne_top_iff_summable.mp (h.trans_lt ENNReal.coe_lt_top).ne
    exact ⟨hs, by rwa [← ENNReal.coe_tsum hs, ENNReal.coe_le_coe] at h⟩
  · rintro ⟨hs, h⟩
    rwa [← ENNReal.coe_tsum hs, ENNReal.coe_le_coe]

/-- The coefficients of a series with finite weighted norm are bounded. -/
theorem norm_coeff_mul_pow_le {r C : ℝ≥0} {f : R⟦X⟧} (h : absNorm r f ≤ C) (i : ℕ) :
    ‖coeff i f‖ * (r : ℝ) ^ i ≤ C :=
  have h := absNorm_le_coe_iff.mp h
  (h.1.le_tsum i fun _ _ ↦ by positivity).trans h.2

variable [NormedAlgebra ℂ R] {r C : ℝ≥0} {f g : R⟦X⟧} {t : ℂ}

/-- A series with finite weighted norm converges absolutely at all scalars of norm at most `r`. -/
theorem summable_norm_pow_smul_coeff (h : absNorm r f ≠ ∞) (ht : ‖t‖ ≤ r) :
    Summable fun i ↦ ‖t ^ i • coeff i f‖ := by
  lift absNorm r f to ℝ≥0 using h with C hC
  refine (absNorm_le_coe_iff.mp hC.symm.le).1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  rw [norm_smul, norm_pow, mul_comm]
  gcongr

variable [CompleteSpace R]

/-- Evaluation of absolutely summable power series at a scalar is multiplicative. -/
theorem tsum_pow_smul_coeff_mul (hf : absNorm r f ≠ ∞) (hg : absNorm r g ≠ ∞) (ht : ‖t‖ ≤ r) :
    ∑' i, t ^ i • coeff i (f * g) = (∑' i, t ^ i • coeff i f) * ∑' i, t ^ i • coeff i g := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_pow_smul_coeff hf ht) (summable_norm_pow_smul_coeff hg ht)]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_mul, smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.mp hp]

/-- The remainder of an absolutely summable power series after `k` terms. -/
theorem norm_tsum_sub_sum_range_le (hr : 0 < r) (hf : absNorm r f ≤ C) (ht : ‖t‖ ≤ r) (k : ℕ) :
    ‖∑' i, t ^ i • coeff i f - ∑ i ∈ range k, t ^ i • coeff i f‖ ≤ (‖t‖ / r) ^ k * C := by
  have hs := summable_norm_pow_smul_coeff (hf.trans_lt ENNReal.coe_lt_top).ne ht
  have hr' : (0 : ℝ) < r := hr
  obtain ⟨hs', hC⟩ := absNorm_le_coe_iff.mp hf
  have hsum := (Summable.of_norm hs).sum_add_tsum_nat_add k
  rw [← hsum, add_sub_cancel_left]
  have hk := (summable_nat_add_iff k).mpr hs
  have hk' := (summable_nat_add_iff k).mpr hs'
  calc ‖∑' i, t ^ (i + k) • coeff (i + k) f‖ ≤ ∑' i, ‖t ^ (i + k) • coeff (i + k) f‖ :=
        norm_tsum_le_tsum_norm hk
    _ ≤ ∑' i, (‖t‖ / r) ^ k * (‖coeff (i + k) f‖ * (r : ℝ) ^ (i + k)) := by
        refine hk.tsum_le_tsum (fun i ↦ ?_) (hk'.mul_left _)
        rw [norm_smul, norm_pow, pow_add, pow_add, div_pow]
        have : ‖t‖ ^ i ≤ (r : ℝ) ^ i := by gcongr
        calc ‖t‖ ^ i * ‖t‖ ^ k * ‖coeff (i + k) f‖
            ≤ (r : ℝ) ^ i * ‖t‖ ^ k * ‖coeff (i + k) f‖ := by gcongr
          _ = _ := by field_simp
    _ = (‖t‖ / r) ^ k * ∑' i, ‖coeff (i + k) f‖ * (r : ℝ) ^ (i + k) := tsum_mul_left
    _ ≤ (‖t‖ / r) ^ k * C := by
        gcongr
        refine le_trans ?_ hC
        rw [← hs'.sum_add_tsum_nat_add k]
        exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ by positivity)

/-- An absolutely summable power series that vanishes at small positive numbers is zero. -/
theorem coeff_eq_zero_of_tsum_eq_zero {δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hf : absNorm r f ≠ ∞)
    (h : ∀ t : ℝ, 0 < t → t ≤ δ → ∑' i, (t : ℂ) ^ i • coeff i f = 0) (n : ℕ) : coeff n f = 0 := by
  have hr' : (0 : ℝ) < r := hr
  lift absNorm r f to ℝ≥0 using hf with C hC
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have key (t : ℝ) (ht : t ∈ Set.Ioc 0 (min δ r)) :
      ‖coeff n f‖ ≤ t * (C / (r : ℝ) ^ (n + 1)) := by
    have ht' : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    have h1 := norm_tsum_sub_sum_range_le hr hC.symm.le
      (ht'.trans_le (ht.2.trans (min_le_right _ _))) (n + 1)
    rw [h t ht.1 (ht.2.trans (min_le_left _ _)), zero_sub, norm_neg, sum_range_succ,
      sum_eq_zero fun i hi ↦ by rw [ih i (mem_range.mp hi), smul_zero], zero_add, norm_smul,
      norm_pow, ht'] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) (pow_pos ht.1 n)
    rw [div_pow, pow_succ]
    ring
  have lim : Tendsto (fun t : ℝ ↦ t * (C / (r : ℝ) ^ (n + 1))) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_id.mul_const ((C : ℝ) / (r : ℝ) ^ (n + 1))).tendsto 0
    rw [id, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine norm_le_zero_iff.mp (ge_of_tendsto lim ?_)
  filter_upwards [Ioc_mem_nhdsGT (lt_min hδ hr')] with t ht using key t ht

section Star

variable [StarRing R] [StarModule ℂ R]

omit [CompleteSpace R] in
/-- A power series with self-adjoint coefficients has self-adjoint values at real numbers. -/
theorem isSelfAdjoint_tsum [ContinuousStar R] (hf : ∀ i, IsSelfAdjoint (coeff i f)) (t : ℝ) :
    IsSelfAdjoint (∑' i, (t : ℂ) ^ i • coeff i f) := by
  rw [IsSelfAdjoint, tsum_star]
  refine tsum_congr fun i ↦ ?_
  rw [star_smul, (hf i).star_eq, star_pow]
  congr 2
  exact Complex.conj_ofReal t

/-- An absolutely summable power series with self-adjoint values at small positive numbers has
self-adjoint coefficients. -/
theorem isSelfAdjoint_coeff [NormedStarGroup R] {δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hf : absNorm r f ≠ ∞)
    (h : ∀ t : ℝ, 0 < t → t ≤ δ → IsSelfAdjoint (∑' i, (t : ℂ) ^ i • coeff i f)) (i : ℕ) :
    IsSelfAdjoint (coeff i f) := by
  have hr' : (0 : ℝ) < r := hr
  let f' : R⟦X⟧ := mk fun i ↦ star (coeff i f)
  have hf' : absNorm r f' = absNorm r f :=
    tsum_congr fun i ↦ by simp only [f', coeff_mk, eNorm_eq_nnNorm, nnNorm_star]
  have hneg : absNorm r (-f) = absNorm r f :=
    tsum_congr fun i ↦ by rw [map_neg, eNorm_neg]
  have hd : absNorm r (f' + -f) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hf⟩) ((absNorm_add_le r _ _).trans ?_)
    rw [hf', hneg]
  have h0 := coeff_eq_zero_of_tsum_eq_zero hr (lt_min hδ hr') hd (fun t ht ht' ↦ by
    have htr : ‖(t : ℂ)‖ ≤ r := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact ht'.trans (min_le_right _ _)
    have hs := Summable.of_norm (summable_norm_pow_smul_coeff hf htr)
    have e (i : ℕ) : (t : ℂ) ^ i • coeff i (f' + -f) =
        star ((t : ℂ) ^ i • coeff i f) - (t : ℂ) ^ i • coeff i f := by
      have ht : star (t : ℂ) = t := Complex.conj_ofReal t
      rw [map_add, map_neg, ← sub_eq_add_neg, smul_sub, star_smul, star_pow, ht,
        show coeff i f' = star (coeff i f) from coeff_mk _ _]
    simp_rw [e]
    rw [hs.star.tsum_sub hs, ← tsum_star, (h t ht (ht'.trans (min_le_left _ _))).star_eq,
      sub_self]) i
  rw [map_add, map_neg, ← sub_eq_add_neg, sub_eq_zero, coeff_mk] at h0
  exact h0

end Star

end PowerSeries
