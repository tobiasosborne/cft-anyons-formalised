/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RamondVector
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.ForMathlib.AddCircleIntervalAe
import CftAnyons.ForMathlib.FourierRealCoeff
import CftAnyons.Results.Nets.MajoranaOneParticle

/-!
# One-particle vectors of real periodic functions, and the cut of an antiperiodic one

The real functions of period one correspond to the vectors `y` of `ℓ²(ℕ)` with real `y 0`, with the
same real inner products. The vector `i δ₀` is orthogonal to all of them and belongs to no function.

The cut at `a` multiplies a function `f` of the turn with `exp (π i t) * f t` real by the function
`exp (π i t)`, `a < t ≤ a + 1`, of the circle. This is a square root of the first character that
jumps at `a`. So the cut is an isometry from the antiperiodic functions onto the periodic ones. Two
such square roots agree up to a sign on every connected set that avoids both jumps, hence so do two
cuts of a vector that is localised in an arc.
-/

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate

namespace CftAnyons

/-! ### Vectors of real periodic functions -/

private theorem isRamondVector_iff_fourierCoeff {k : TurnL2} {y : lp (fun _ : ℕ ↦ ℂ) 2} :
    IsRamondVector k y ↔ (y 0).im = 0 ∧ fourierCoeff k 0 = y 0 ∧
      ∀ n : ℕ, fourierCoeff k ((n : ℤ) + 1) = conj (y (n + 1)) / √2 ∧
        fourierCoeff k (-((n : ℤ) + 1)) = y (n + 1) / √2 := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hy (n : ℕ) (c : ℂ) : y n = √2 * conj c ↔ c = conj (y n) / √2 := by
    rw [eq_div_iff h2, ← (starRingEnd ℂ).injective.eq_iff, map_mul, Complex.conj_ofReal,
      Complex.conj_conj, eq_comm, mul_comm]
  have hreal := (Lp.memLp k).haarAddCircle.conj_ae_eq_self_iff
  rw [← AddCircle.volume_eq_haarAddCircle_one] at hreal
  rw [IsRamondVector, hreal]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, h₂.symm, fun n ↦ ?_⟩
    · rw [h₂, ← Complex.conj_eq_iff_im, ← h₁, neg_zero]
    · have hn := (hy (n + 1) _).mp (h₃ (n + 1) (Nat.le_add_left 1 n))
      push_cast at hn
      exact ⟨hn, by rw [h₁, hn, map_div₀, Complex.conj_conj, Complex.conj_ofReal]⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun m ↦ ?_, h₂.symm, fun n hn ↦ ?_⟩
    · obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
      all_goals obtain _ | n := n
      · simpa [h₂] using (Complex.conj_eq_iff_im.mpr h₁).symm
      · push_cast
        rw [(h₃ n).1, (h₃ n).2, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      · simpa [h₂] using (Complex.conj_eq_iff_im.mpr h₁).symm
      · push_cast
        rw [neg_neg, (h₃ n).1, (h₃ n).2, map_div₀, Complex.conj_ofReal]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (hy _ _).mpr (by exact_mod_cast (h₃ n).1)

/-- The squares of a family on `ℤ` that is built from a vector `y` like the Fourier coefficients of
a real function have the sum `‖y‖ ^ 2`. -/
private theorem hasSum_norm_sq {v : ℤ → ℂ} {y : lp (fun _ : ℕ ↦ ℂ) 2} (h₀ : v 0 = y 0)
    (h : ∀ n : ℕ, v ((n : ℤ) + 1) = conj (y (n + 1)) / √2 ∧ v (-((n : ℤ) + 1)) = y (n + 1) / √2) :
    HasSum (fun k ↦ ‖v k‖ ^ 2) (‖y‖ ^ 2) := by
  have h₁ := lp.hasSum_norm (p := 2) (by simp) y
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h₁
  have h₂ : HasSum (fun n : ℕ ↦ ‖y (n + 1)‖ ^ 2 / 2) ((‖y‖ ^ 2 - ‖y 0‖ ^ 2) / 2) := by
    simpa using ((hasSum_nat_add_iff' 1).mpr h₁).div_const 2
  have hs (z : ℂ) : ‖z / √2‖ ^ 2 = ‖z‖ ^ 2 / 2 := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt zero_le_two]
  have h₃ : HasSum (fun n : ℕ ↦ ‖v n‖ ^ 2) (‖y 0‖ ^ 2 + (‖y‖ ^ 2 - ‖y 0‖ ^ 2) / 2) := by
    refine (hasSum_nat_add_iff' (f := fun n : ℕ ↦ ‖v n‖ ^ 2) 1).mp ?_
    convert h₂ using 1
    · funext n
      rw [Nat.cast_add_one, (h n).1, hs, RCLike.norm_conj]
    · rw [Finset.sum_range_one, Nat.cast_zero, h₀, add_sub_cancel_left]
  have h₄ : HasSum (fun n : ℕ ↦ ‖v (-((n : ℤ) + 1))‖ ^ 2) ((‖y‖ ^ 2 - ‖y 0‖ ^ 2) / 2) := by
    simpa only [(h _).2, hs] using h₂
  have h₅ := HasSum.of_nat_of_neg_add_one (f := fun k ↦ ‖v k‖ ^ 2) h₃ h₄
  rwa [add_assoc, add_halves, add_sub_cancel] at h₅

private theorem IsRamondVector.norm_eq {k : TurnL2} {y : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector k y) : ‖y‖ = ‖k‖ := by
  obtain ⟨b, hb⟩ := AddCircle.exists_hilbertBasis_repr_eq_fourierCoeff
  obtain ⟨-, h₀, h₁⟩ := isRamondVector_iff_fourierCoeff.mp h
  have h₂ := lp.hasSum_norm (p := 2) (by simp) (b.repr k)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, hb, b.repr.norm_map] at h₂
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hasSum_norm_sq h₀ h₁).unique h₂)

private theorem IsRamondVector.linear {k k' : TurnL2} {y y' : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector k y) (h' : IsRamondVector k' y') (a b : ℝ) :
    IsRamondVector ((a : ℂ) • k + (b : ℂ) • k') (a • y + b • y') := by
  obtain ⟨e, he⟩ := AddCircle.exists_hilbertBasis_repr_eq_fourierCoeff
  have hcoeff (n : ℤ) : fourierCoeff ((a : ℂ) • k + (b : ℂ) • k' : TurnL2) n =
      a * fourierCoeff k n + b * fourierCoeff k' n := by
    simp only [← he, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  have hy (n : ℕ) : (a • y + b • y') n = a * y n + b * y' n := by
    change a • y n + b • y' n = _
    rw [Complex.real_smul, Complex.real_smul]
  obtain ⟨h₁, h₂, h₃⟩ := isRamondVector_iff_fourierCoeff.mp h
  obtain ⟨h₁', h₂', h₃'⟩ := isRamondVector_iff_fourierCoeff.mp h'
  refine isRamondVector_iff_fourierCoeff.mpr ⟨by simp [hy, h₁, h₁'], ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [hcoeff, hy, h₂, h₂']
  · rw [hcoeff, hy, (h₃ n).1, (h₃' n).1, map_add, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal]
    ring
  · rw [hcoeff, hy, (h₃ n).2, (h₃' n).2]
    ring

private theorem IsRamondVector.unique {k : TurnL2} {y y' : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector k y) (h' : IsRamondVector k y') : y = y' := by
  ext n
  obtain _ | n := n
  · rw [h.2.1, h'.2.1]
  · rw [h.2.2 _ (Nat.le_add_left 1 n), h'.2.2 _ (Nat.le_add_left 1 n)]

/-- Every real function `k` of the turn has a vector `y`, and the vectors of such functions are
those with real `y 0`. The passage from `k` to `y` is real-linear and preserves the real part of the
inner product. `module: ramond-one-particle.function` -/
theorem exists_isRamondVector :
    (∀ k : TurnL2, (∀ᵐ t, starRingEnd ℂ (k t) = k t) → ∃ y, IsRamondVector k y) ∧
    (∀ y : lp (fun _ : ℕ ↦ ℂ) 2, (y 0).im = 0 → ∃ k, IsRamondVector k y) ∧
    (∀ (k : TurnL2) (y : lp (fun _ : ℕ ↦ ℂ) 2), IsRamondVector k y → (y 0).im = 0) ∧
    ∀ (k k' : TurnL2) (y y' : lp (fun _ : ℕ ↦ ℂ) 2), IsRamondVector k y → IsRamondVector k' y' →
      (∀ a b : ℝ, IsRamondVector ((a : ℂ) • k + (b : ℂ) • k') (a • y + b • y')) ∧
        (inner ℂ y y').re = (inner ℂ k k').re := by
  obtain ⟨b, hb⟩ := AddCircle.exists_hilbertBasis_repr_eq_fourierCoeff
  refine ⟨fun k hk ↦ ?_, fun y hy ↦ ?_, fun k y h ↦ (isRamondVector_iff_fourierCoeff.mp h).1,
    fun k k' y y' h h' ↦ ⟨h.linear h', ?_⟩⟩
  · let v (n : ℕ) : ℂ := if n = 0 then fourierCoeff k 0 else √2 * conj (fourierCoeff k (n : ℤ))
    have hsum := (lp.memℓp (b.repr k)).summable (by simp)
    have hmem : Memℓp v 2 := by
      refine memℓp_gen <| Summable.of_norm_bounded
        (g := fun n : ℕ ↦ 2 * ‖fourierCoeff k (n : ℤ)‖ ^ 2) ?_ fun n ↦ ?_
      · refine .mul_left 2 ?_
        simpa [Function.comp_def, hb] using hsum.comp_injective (Nat.cast_injective (R := ℤ))
      · obtain rfl | hn := eq_or_ne n 0
        · simp only [v, ite_true, ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_pow, norm_norm,
            Nat.cast_zero]
          linarith [sq_nonneg ‖fourierCoeff k 0‖]
        · simp [v, hn, mul_pow]
    refine ⟨⟨v, hmem⟩, hk, ?_, fun n hn ↦ ?_⟩
    · change v 0 = _
      simp [v]
    · change v n = _
      simp [v, Nat.one_le_iff_ne_zero.mp hn]
  · let v : ℤ → ℂ
      | .ofNat 0 => y 0
      | .ofNat (n + 1) => conj (y (n + 1)) / √2
      | .negSucc n => y (n + 1) / √2
    have hv (n : ℕ) : v ((n : ℤ) + 1) = conj (y (n + 1)) / √2 ∧
        v (-((n : ℤ) + 1)) = y (n + 1) / √2 := ⟨rfl, by rw [← Int.negSucc_eq]⟩
    have hmem : Memℓp v 2 := memℓp_gen <| by
      simpa using (hasSum_norm_sq (v := v) (y := y) rfl hv).summable
    have hk (n : ℤ) : fourierCoeff (b.repr.symm ⟨v, hmem⟩) n = v n := by
      rw [← hb, LinearIsometryEquiv.apply_symm_apply]
    exact ⟨b.repr.symm ⟨v, hmem⟩, isRamondVector_iff_fourierCoeff.mpr
      ⟨hy, hk 0, fun n ↦ ⟨(hk _).trans (hv n).1, (hk _).trans (hv n).2⟩⟩⟩
  · have hadd : ‖y + y'‖ = ‖k + k'‖ := by simpa using (h.linear h' 1 1).norm_eq
    have hsub : ‖y - y'‖ = ‖k - k'‖ := by
      simpa [← sub_eq_add_neg] using (h.linear h' 1 (-1)).norm_eq
    simp only [← RCLike.re_eq_complex_re,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four, hadd, hsub]

/-! ### The cut -/

/-- The function `exp (π i t)`, `a < t ≤ a + 1`, on the circle. -/
private noncomputable def cutWeight (a : ℝ) (t : AddCircle (1 : ℝ)) : ℂ :=
  Complex.exp (Real.pi * ((AddCircle.equivIoc 1 a t : ℝ) : ℂ) * Complex.I)

private theorem cutWeight_coe {a t : ℝ} (ht : t ∈ Ioo a (a + 1)) :
    cutWeight a t = Complex.exp (Real.pi * t * Complex.I) := by
  rw [cutWeight, AddCircle.equivIoc_coe_of_mem (Ioo_subset_Ioc_self ht)]

private theorem norm_cutWeight (a : ℝ) (t : AddCircle (1 : ℝ)) : ‖cutWeight a t‖ = 1 := by
  rw [cutWeight, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private theorem cutWeight_mul_self (a : ℝ) (t : AddCircle (1 : ℝ)) :
    cutWeight a t * cutWeight a t = fourier (1 : ℤ) t := by
  conv_rhs => rw [← AddCircle.coe_equivIoc (a := a) (y := t), fourier_coe_apply]
  rw [cutWeight, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem conj_cutWeight_mul (a : ℝ) (t : AddCircle (1 : ℝ)) :
    conj (cutWeight a t) * cutWeight a t = 1 := by
  rw [Complex.conj_mul', norm_cutWeight, Complex.ofReal_one, one_pow]

private theorem continuousAt_cutWeight {a : ℝ} {t : AddCircle (1 : ℝ)} (ht : t ≠ a) :
    ContinuousAt (cutWeight a) t := by
  have h := continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIoc 1 a ht)
  have hc : Continuous fun s : ℝ ↦ Complex.exp (Real.pi * (s : ℂ) * Complex.I) := by fun_prop
  exact hc.continuousAt.comp h

private theorem measurable_cutWeight (a : ℝ) : Measurable (cutWeight a) := by
  have h : Measurable fun t ↦ (AddCircle.equivIoc 1 a t : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 a).measurable
  unfold cutWeight
  fun_prop

/-- The cut in terms of functions on the circle. -/
private theorem isRamondCut_iff {a : ℝ} {x y : lp (fun _ : ℕ ↦ ℂ) 2} :
    IsRamondCut a x y ↔ ∃ f k : TurnL2, IsMajoranaVector f x ∧ IsRamondVector k y ∧
      ∀ᵐ t, k t = cutWeight a t * f t := by
  have h (f k : TurnL2) : (∀ᵐ t, k t = cutWeight a t * f t) ↔
      ∀ᵐ t : ℝ, t ∈ Ioo a (a + 1) → k t = Complex.exp (Real.pi * t * Complex.I) * f t := by
    rw [AddCircle.ae_iff_ae_mem_Ioo a]
    refine Filter.eventually_congr (.of_forall fun t ↦ forall_congr' fun ht ↦ ?_)
    rw [cutWeight_coe ht]
  simp only [IsRamondCut, h]

/-- The product of a square integrable function and a measurable function of modulus one. -/
private theorem exists_ae_eq_mul {w : AddCircle (1 : ℝ) → ℂ} (hw : Measurable w)
    (h : ∀ t, ‖w t‖ = 1) (f : TurnL2) : ∃ k : TurnL2, ∀ᵐ t, k t = w t * f t := by
  have hmem : MemLp (fun t ↦ w t * f t) 2 :=
    (Lp.memLp f).of_le (hw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (.of_forall fun t ↦ by rw [norm_mul, h, one_mul])
  exact ⟨hmem.toLp, hmem.coeFn_toLp⟩

section isometry

variable {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2} (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f)
  (a : ℝ)
include hι

private theorem isRamondCut_iff_ae {x y : lp (fun _ : ℕ ↦ ℂ) 2} :
    IsRamondCut a x y ↔ ∃ k : TurnL2, IsRamondVector k y ∧ ∀ᵐ t, k t = cutWeight a t * ι x t := by
  simp only [isRamondCut_iff, hι, exists_eq_left', exists_and_left]

private theorem exists_isRamondCut (x : lp (fun _ : ℕ ↦ ℂ) 2) : ∃ y, IsRamondCut a x y := by
  obtain ⟨k, hk⟩ := exists_ae_eq_mul (measurable_cutWeight a) (norm_cutWeight a) (ι x)
  obtain ⟨y, hy⟩ := exists_isRamondVector.1 k <| by
    filter_upwards [hk, ((hι _ x).mpr rfl).1] with t h₁ h₂
    rw [h₁, map_mul, h₂, ← cutWeight_mul_self a, mul_assoc, ← mul_assoc, conj_cutWeight_mul,
      one_mul]
  exact ⟨y, (isRamondCut_iff_ae hι a).mpr ⟨k, hy, hk⟩⟩

private theorem isRamondCut_unique {x y y' : lp (fun _ : ℕ ↦ ℂ) 2} (h : IsRamondCut a x y)
    (h' : IsRamondCut a x y') : y = y' := by
  obtain ⟨k, hy, hk⟩ := (isRamondCut_iff_ae hι a).mp h
  obtain ⟨k', hy', hk'⟩ := (isRamondCut_iff_ae hι a).mp h'
  obtain rfl : k = k' := Lp.ext <| by filter_upwards [hk, hk'] with t h₁ h₂ using h₁.trans h₂.symm
  exact hy.unique hy'

private theorem isRamondCut_linear {x x' y y' : lp (fun _ : ℕ ↦ ℂ) 2} (h : IsRamondCut a x y)
    (h' : IsRamondCut a x' y') (r s : ℝ) : IsRamondCut a (r • x + s • x') (r • y + s • y') := by
  obtain ⟨k, hy, hk⟩ := (isRamondCut_iff_ae hι a).mp h
  obtain ⟨k', hy', hk'⟩ := (isRamondCut_iff_ae hι a).mp h'
  refine (isRamondCut_iff_ae hι a).mpr ⟨_, hy.linear hy' r s, ?_⟩
  rw [map_add, map_smul, map_smul]
  filter_upwards [hk, hk', Lp.coeFn_add ((r : ℂ) • k) ((s : ℂ) • k'), Lp.coeFn_smul (r : ℂ) k,
    Lp.coeFn_smul (s : ℂ) k', Lp.coeFn_add (r • ι x) (s • ι x'), Lp.coeFn_smul r (ι x),
    Lp.coeFn_smul s (ι x')] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [h₃, h₄, h₅, h₆, h₇, h₈, Pi.add_apply, Pi.smul_apply, h₁, h₂, smul_eq_mul,
    Complex.real_smul]
  ring

private theorem isRamondCut_norm {x y : lp (fun _ : ℕ ↦ ℂ) 2} (h : IsRamondCut a x y) :
    ‖y‖ = ‖x‖ := by
  obtain ⟨k, hy, hk⟩ := (isRamondCut_iff_ae hι a).mp h
  rw [hy.norm_eq, ← ι.norm_map x]
  have hn : ∀ᵐ t, ‖k t‖ = ‖ι x t‖ := by
    filter_upwards [hk] with t ht
    rw [ht, norm_mul, norm_cutWeight, one_mul]
  exact (Lp.norm_le_norm_of_ae_le (hn.mono fun _ ↦ le_of_eq)).antisymm
    (Lp.norm_le_norm_of_ae_le (hn.mono fun _ ↦ ge_of_eq))

end isometry

/-- The cut at `a` is a real-linear isometry `B` of `ℓ²(ℕ)`. Its range consists of all vectors `y`
with real `y 0`, which are the vectors of the real periodic functions.
`module: ramond-one-particle.cut` -/
theorem exists_isRamondCut_iff (a : ℝ) :
    ∃ B : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ x y, IsRamondCut a x y ↔ B x = y) ∧
        ∀ y : lp (fun _ : ℕ ↦ ℂ) 2, y ∈ Set.range B ↔ (y 0).im = 0 := by
  obtain ⟨ι, hι, hrange⟩ := exists_isMajoranaVector_iff
  choose B hB using exists_isRamondCut hι a
  have hiff (x y : lp (fun _ : ℕ ↦ ℂ) 2) : IsRamondCut a x y ↔ B x = y :=
    ⟨fun h ↦ isRamondCut_unique hι a (hB x) h, fun h ↦ h ▸ hB x⟩
  refine ⟨⟨⟨⟨B, fun x x' ↦ ?_⟩, fun r x ↦ ?_⟩, fun x ↦ isRamondCut_norm hι a (hB x)⟩, hiff,
    fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
  · simpa using (hiff _ _).mp (isRamondCut_linear hι a (hB x) (hB x') 1 1)
  · simpa using (hiff _ _).mp (isRamondCut_linear hι a (hB x) (hB x) r 0)
  · rintro ⟨x, rfl⟩
    obtain ⟨f, k, -, hk, -⟩ := hB x
    exact exists_isRamondVector.2.2.1 k _ hk
  · obtain ⟨k, hk⟩ := exists_isRamondVector.2.1 y hy
    -- The antiperiodic function of `y` is the periodic one divided by the weight.
    obtain ⟨f, hf⟩ := exists_ae_eq_mul (w := fun t ↦ conj (cutWeight a t))
      (Complex.continuous_conj.measurable.comp (measurable_cutWeight a))
      (fun t ↦ by rw [RCLike.norm_conj, norm_cutWeight]) k
    obtain ⟨x, rfl⟩ := hrange f <| by
      filter_upwards [hf, hk.1] with t h₁ h₂
      rw [h₁, map_mul, h₂, Complex.conj_conj, ← cutWeight_mul_self a]
      linear_combination (-(cutWeight a t * k t)) * conj_cutWeight_mul a t
    refine ⟨x, (hiff x y).mp ((isRamondCut_iff_ae hι a).mpr ⟨k, hk, ?_⟩)⟩
    filter_upwards [hf] with t ht
    rw [ht]
    linear_combination (-(k t)) * conj_cutWeight_mul a t

/-! ### The sign -/

/-- Two of the weights agree up to a sign on the turns of an arc that avoids both jumps. -/
private theorem exists_cutWeight_eq (I : ProperArc) {a a' : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ)))
    (ha' : circleTurnPoint a' ∉ (I : Set (OnePoint ℝ))) :
    ∃ σ : ℤˣ, ∀ t, circleTurnPoint_periodic.lift t ∈ (I : Set (OnePoint ℝ)) →
      cutWeight a' t = ((σ : ℤ) : ℂ) * cutWeight a t := by
  have hpre : IsPreconnected (circleTurnPoint_periodic.lift ⁻¹' (I : Set (OnePoint ℝ))) :=
    isHomeomorph_lift_circleTurnPoint.homeomorph.isPreconnected_preimage.mpr I.2.2.1.isPreconnected
  have hcont {c : ℝ} (hc : circleTurnPoint c ∉ (I : Set (OnePoint ℝ))) :
      ContinuousOn (cutWeight c) (circleTurnPoint_periodic.lift ⁻¹' (I : Set (OnePoint ℝ))) :=
    fun t ht ↦ (continuousAt_cutWeight <| by rintro rfl; exact hc ht).continuousWithinAt
  obtain h | h := hpre.eq_or_eq_neg_of_sq_eq (hcont ha') (hcont ha)
    (fun t _ ↦ by simp only [Pi.pow_apply, sq, cutWeight_mul_self])
    (fun {t} _ ↦ Complex.exp_ne_zero _)
  · exact ⟨1, fun t ht ↦ by simpa using h ht⟩
  · exact ⟨-1, fun t ht ↦ by simpa using h ht⟩

/-- For a vector that is localised in an arc `I`, two cuts at points outside `I` differ by a sign
that depends on `I` and the two cuts only. `module: ramond-one-particle.sign` -/
theorem IsRamondCut.exists_eq_smul (I : ProperArc) {a a' : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ)))
    (ha' : circleTurnPoint a' ∉ (I : Set (OnePoint ℝ))) :
    ∃ σ : ℤˣ, ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ y y' : lp (fun _ : ℕ ↦ ℂ) 2,
      IsRamondCut a x y → IsRamondCut a' x y' → y' = σ • y := by
  obtain ⟨ι, hι, -⟩ := exists_isMajoranaVector_iff
  obtain ⟨σ, hσ⟩ := exists_cutWeight_eq I ha ha'
  refine ⟨σ, fun x hx y y' h h' ↦ ?_⟩
  obtain ⟨k, hy, hk⟩ := (isRamondCut_iff_ae hι a).mp h
  obtain ⟨k', hy', hk'⟩ := (isRamondCut_iff_ae hι a').mp h'
  have hkk : k' = (((σ : ℤ) : ℝ) : ℂ) • k + ((0 : ℝ) : ℂ) • k := by
    rw [Complex.ofReal_zero, zero_smul, add_zero]
    refine Lp.ext ?_
    filter_upwards [hk, hk', Lp.coeFn_smul (((σ : ℤ) : ℝ) : ℂ) k,
      (mem_majoranaSpace_iff_ae hι).mp hx] with t h₁ h₂ h₃ h₄
    rw [h₂, h₃, Pi.smul_apply, h₁, smul_eq_mul]
    by_cases ht : circleTurnPoint_periodic.lift t ∈ (I : Set (OnePoint ℝ))
    · rw [hσ t ht, mul_assoc, Complex.ofReal_intCast]
    · rw [h₄ ht, mul_zero, mul_zero, mul_zero]
  have := hy'.unique (hkk ▸ hy.linear hy (σ : ℤ) 0)
  obtain rfl | rfl := Int.units_eq_one_or σ <;> simpa using this

end CftAnyons
