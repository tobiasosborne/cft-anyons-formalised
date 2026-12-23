/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.PowerSeriesAbsNorm
public import CftAnyons.ForMathlib.RieszProjection
public import CftAnyons.Results.Limits.BottomBand.Resolvent

/-!
# The compressed band projection as a power series

Let `Q t` be the Riesz projection of `D + t V + t ^ 2 W` for the circle `|w| = g / 2`. The
compressions `J† Q t J` and `J† (D + t V + t ^ 2 W) Q t J` are power series in `t`, whose
coefficients are circle integrals of words in the free resolvent. This part of `module: bottom-band`
computes the coefficients that the result needs and bounds the weighted sums of their norms.
-/

@[expose] public section

open ContinuousLinearMap Finset Metric PowerSeries
open scoped InnerProductSpace ENNReal NNReal Real

namespace CftAnyons.BottomBand

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Riesz projection of `D` is the projection onto the range of `J`. -/
theorem circleIntegral_free_resolvent [FiniteDimensional ℂ E] {D : E →L[ℂ] E}
    (hD : IsSelfAdjoint D) (J : X →ₗᵢ[ℂ] E) (hJ : D ∘L J.toContinuousLinearMap = 0) {g : ℝ}
    (hg : 0 < g) (hgap : ∀ y ∈ (LinearMap.range J.toLinearMap)ᗮ, g * ‖y‖ ^ 2 ≤ (⟪y, D y⟫_ℂ).re) :
    (2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(0, g / 2), Ring.inverse (w • 1 - D) =
      J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap := by
  have hu (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (g / 2)) : IsUnit (w • 1 - D) :=
    (free_resolvent hD J hJ hg hgap (by simpa using hw)).1
  let b := hD.isSymmetric.eigenvectorBasis rfl
  refine coe_injective (b.toBasis.ext fun i ↦ ?_)
  set l := hD.isSymmetric.eigenvalues rfl i
  have hy : D (b i) = (l : ℂ) • b i := hD.isSymmetric.apply_eigenvectorBasis rfl i
  rw [b.coe_toBasis, coe_coe, coe_coe, circleIntegral_inverse_apply (half_pos hg) hu hy, comp_apply]
  change _ = J (adjoint J.toContinuousLinearMap (b i))
  have hgap' := hgap _ (sub_apply_mem_orthogonal J (b i))
  have hDJ (x : X) : D (J x) = 0 := congr($hJ x)
  have hJD : (l : ℂ) • adjoint J.toContinuousLinearMap (b i) = 0 := by
    rw [← map_smul, ← hy]
    exact congr($(adjoint_comp_eq_zero hD hJ) (b i))
  rw [map_sub, hDJ, sub_zero, hy] at hgap'
  rcases smul_eq_zero.mp hJD with h | h
  · rw [h, zero_smul, inner_zero_right, Complex.zero_re] at hgap'
    have h0 : b i - J (adjoint J.toContinuousLinearMap (b i)) = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]
      exact le_antisymm (nonpos_of_mul_nonpos_right hgap' hg) (sq_nonneg _)
    rw [h, norm_zero, ite_eq_left (half_pos hg), one_smul, ← sub_eq_zero, h0]
  · rw [h, map_zero, sub_zero, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one] at hgap'
    have hl : g ≤ l := by simpa using hgap'
    rw [h, map_zero, ite_eq_right, zero_smul]
    rw [Complex.norm_real, Real.norm_of_nonneg (hg.le.trans hl)]
    linarith

/-- A series without constant term whose coefficients are bounded by a summable sequence. -/
private theorem absNorm_le_third {R : Type*} [NormedRing R] {r κ : ℝ≥0} {f : PowerSeries R}
    {c : ℕ → ℝ} (hc : Summable c) (hc' : ∑' i, c (i + 1) ≤ 1 / 3) (h0 : coeff 0 f = 0)
    (h : ∀ i, ‖coeff (i + 1) f‖ * (r : ℝ) ^ (i + 1) ≤ κ * c (i + 1)) :
    absNorm r f ≤ ((κ * (1 / 3) : ℝ≥0) : ℝ≥0∞) := by
  have hcs := ((summable_nat_add_iff 1).mpr hc).mul_left (κ : ℝ)
  have hs : Summable fun i ↦ ‖coeff (i + 1) f‖ * (r : ℝ) ^ (i + 1) :=
    hcs.of_nonneg_of_le (fun _ ↦ by positivity) h
  have hs' : Summable fun i ↦ ‖coeff i f‖ * (r : ℝ) ^ i := (summable_nat_add_iff 1).mp hs
  refine absNorm_le_coe_iff.mpr ⟨hs', ?_⟩
  rw [hs'.tsum_eq_zero_add, h0, norm_zero, zero_mul, zero_add]
  refine (hs.tsum_le_tsum h hcs).trans ?_
  rw [tsum_mul_left]
  push_cast
  gcongr

/-- **The compressed band projection.** The series `M` and `A` of `J† Q t J` and
`J† (D + t V + t ^ 2 W) Q t J`, for the Riesz projection `Q t` of `D + t V + t ^ 2 W`. -/
theorem exists_band_series [FiniteDimensional ℂ E] (D V W : E →L[ℂ] E)
    (hD : IsSelfAdjoint D) (hV : IsSelfAdjoint V) (hW : IsSelfAdjoint W) (J : X →ₗᵢ[ℂ] E)
    (hJ : D ∘L J.toContinuousLinearMap = 0) {g r : ℝ≥0} (hg : 0 < g) (hr : 0 < r)
    (hgap : ∀ y ∈ (LinearMap.range J.toLinearMap)ᗮ, (g : ℝ) * ‖y‖ ^ 2 ≤ (⟪y, D y⟫_ℂ).re)
    (hrV : (r : ℝ) * ‖V‖ + (r : ℝ) ^ 2 * ‖W‖ ≤ g / 8) :
    let J' := J.toContinuousLinearMap
    let res : ℂ → E →L[ℂ] E := fun w ↦ Ring.inverse (w • 1 - D)
    ∃ M A : PowerSeries (X →L[ℂ] X),
      coeff 0 M = 1 ∧ coeff 0 A = 0 ∧ coeff 1 A = adjoint J' ∘L V ∘L J' ∧
      (∀ i, IsSelfAdjoint (coeff i M)) ∧ (∀ i, IsSelfAdjoint (coeff i A)) ∧
      absNorm r (M - 1) ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) ∧ absNorm r A ≤ ((g / 6 : ℝ≥0) : ℝ≥0∞) ∧
      (W = 0 → ∀ i,
        coeff i A = (2 * π * Complex.I : ℂ)⁻¹ •
          ∮ w in C(0, g / 2), w • (adjoint J' ∘L (res w * (V * res w) ^ i) ∘L J') ∧
        coeff i M = (2 * π * Complex.I : ℂ)⁻¹ •
          ∮ w in C(0, g / 2), adjoint J' ∘L (res w * (V * res w) ^ i) ∘L J') ∧
      (∀ G : X →L[ℂ] E, D ∘L G = V ∘L J' → adjoint J' ∘L G = 0 →
        coeff 2 A = adjoint J' ∘L (W ∘L J' - V ∘L G)) ∧
      ∀ t : ℝ, 0 < t → t ≤ r / 2 → ∃ Q : E →L[ℂ] E, IsStarProjection Q ∧
        Commute (D + (t : ℂ) • V + ((t : ℂ) ^ 2) • W) Q ∧ ‖Q - J' ∘L adjoint J'‖ ≤ t / (3 * r) ∧
        ∑' i, (t : ℂ) ^ i • coeff i M = adjoint J' ∘L Q ∘L J' ∧
        ∑' i, (t : ℂ) ^ i • coeff i A =
          adjoint J' ∘L ((D + (t : ℂ) • V + ((t : ℂ) ^ 2) • W) * Q) ∘L J' := by
  intro J' res
  have hg' : (0 : ℝ) < g := hg
  have hr' : (0 : ℝ) < r := hr
  have hρ : (0 : ℝ) < g / 2 := half_pos hg'
  have hfree (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (g / 2)) :=
    free_resolvent hD J hJ hg' hgap (w := w) (by simpa using hw)
  obtain ⟨ρ, c, hρ0, hρ1, hρ2, hρW, hρc, hc0, hcs, hc3, hb, hsum⟩ :=
    exists_resolvent_series D V W (s := sphere (0 : ℂ) (g / 2)) (K := 2 / g) (r := r)
      (by positivity) hr'.le (fun w hw ↦ ⟨(hfree w hw).1, (hfree w hw).2.1⟩) (by
        rw [← add_mul, mul_div_assoc', div_le_iff₀ hg']
        linarith)
  set N₀ : ℂ := (2 * π * Complex.I : ℂ)⁻¹
  have hN₀ : N₀ * (2 * π * Complex.I) = 1 := inv_mul_cancel₀ Complex.two_pi_I_ne_zero
  -- the compression by `J`
  let L : (E →L[ℂ] E) →L[ℂ] X →L[ℂ] X :=
    (compL ℂ X E X (adjoint J')) ∘L ((compL ℂ X E E).flip J')
  have hL (T : E →L[ℂ] E) : L T = adjoint J' ∘L T ∘L J' := rfl
  have hJJ : adjoint J' ∘L J' = 1 := J'.norm_map_iff_adjoint_comp_self.mp J.norm_map
  have hJ1 : ‖J'‖ ≤ 1 := J.norm_toContinuousLinearMap_le
  have hLn (T : E →L[ℂ] E) : ‖L T‖ ≤ ‖T‖ := by
    calc ‖adjoint J' ∘L T ∘L J'‖ ≤ ‖adjoint J'‖ * (‖T‖ * ‖J'‖) :=
          (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
      _ ≤ 1 * (‖T‖ * 1) := by
          gcongr
          rwa [LinearIsometryEquiv.norm_map]
      _ = ‖T‖ := by ring
  let q : ℕ → E →L[ℂ] E := fun i ↦ N₀ • ∮ w in C(0, g / 2), ρ i w
  let q' : ℕ → E →L[ℂ] E := fun i ↦ N₀ • ∮ w in C(0, g / 2), w • ρ i w
  have hρi (i : ℕ) : CircleIntegrable (ρ i) 0 (g / 2) := (hρc i).circleIntegrable hρ.le
  have hρc' (i : ℕ) : ContinuousOn (fun w ↦ w • ρ i w) (sphere (0 : ℂ) (g / 2)) :=
    continuousOn_id.smul (hρc i)
  have hq (i : ℕ) : N₀ • ∮ w in C(0, g / 2), L (ρ i w) = L (q i) := by
    rw [L.circleIntegral_comp_comm (hρi i), map_smul]
  have hq' (i : ℕ) : N₀ • ∮ w in C(0, g / 2), w • L (ρ i w) = L (q' i) := by
    rw [map_smul, ← L.circleIntegral_comp_comm ((hρc' i).circleIntegrable hρ.le)]
    simp only [map_smul]
  have hρb (i : ℕ) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (g / 2)) :
      ‖ρ i w‖ ≤ 2 / g * c i / (r : ℝ) ^ i := by
    rw [le_div_iff₀ (by positivity)]
    exact hb i w hw
  have hqb (i : ℕ) : ‖q i‖ * (r : ℝ) ^ i ≤ c i := by
    have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le (hρb i)
    rw [← le_div_iff₀ (by positivity)]
    refine h.trans_eq ?_
    field_simp
  have hqb' (i : ℕ) : ‖q' i‖ * (r : ℝ) ^ i ≤ (g / 2 : ℝ≥0) * c i := by
    have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le
      (c := 0) (f := fun w ↦ w • ρ i w) (C := g / 2 * (2 / g * c i / (r : ℝ) ^ i)) fun w hw ↦ by
        rw [norm_smul, show ‖w‖ = g / 2 by simpa using hw]
        gcongr
        exact hρb i w hw
    rw [← le_div_iff₀ (by positivity)]
    refine h.trans_eq ?_
    push_cast
    field_simp
  -- the first coefficients
  have hq0 : q 0 = J' ∘L adjoint J' := by
    simp only [q, hρ0]
    exact circleIntegral_free_resolvent hD J hJ hg' hgap
  have hword (T : E →L[ℂ] E) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (g / 2)) :
      w • L (res w * T * res w) = w⁻¹ • (adjoint J' ∘L T ∘L J') := by
    have hw0 : w ≠ 0 := ne_of_mem_sphere hw hρ.ne'
    have e : L (res w * T * res w) = (adjoint J' ∘L res w) ∘L T ∘L (res w ∘L J') := rfl
    rw [e, (hfree w hw).2.2.1, (hfree w hw).2.2.2, smul_comp, comp_smul, comp_smul, smul_smul,
      smul_smul, mul_inv_cancel₀ hw0, one_mul]
  have hconst (T : X →L[ℂ] X) : N₀ • ∮ w in C(0, g / 2), w⁻¹ • T = T := by
    have h := circleIntegral.integral_sub_center_inv 0 hρ.ne'
    simp only [sub_zero] at h
    rw [circleIntegral.integral_smul_const, h, smul_smul, hN₀, one_smul]
  have hA0 : L (q' 0) = 0 := by
    rw [← hq', circleIntegral.integral_congr hρ.le (g := fun _ ↦ (1 : X →L[ℂ] X)) fun w hw ↦ ?_,
      diffContOnCl_const.circleIntegral_eq_zero hρ.le, smul_zero]
    change w • (adjoint J' ∘L ρ 0 w ∘L J') = 1
    rw [hρ0, (hfree w hw).2.2.1, comp_smul, hJJ, smul_smul,
      mul_inv_cancel₀ (ne_of_mem_sphere hw hρ.ne'), one_smul]
  have hA1 : L (q' 1) = adjoint J' ∘L V ∘L J' := by
    rw [← hq', circleIntegral.integral_congr hρ.le
      (g := fun w ↦ w⁻¹ • (adjoint J' ∘L V ∘L J')) fun w hw ↦ ?_, hconst]
    change w • L (ρ 1 w) = _
    rw [hρ1, ← mul_assoc]
    exact hword V w hw
  have hA2 (G : X →L[ℂ] E) (hG : D ∘L G = V ∘L J') (hG0 : adjoint J' ∘L G = 0) :
      L (q' 2) = adjoint J' ∘L (W ∘L J' - V ∘L G) := by
    let L' : (E →L[ℂ] E) →L[ℂ] X →L[ℂ] X :=
      (compL ℂ X E X (adjoint J' ∘L V)) ∘L ((compL ℂ X E E).flip G)
    have hL' (T : E →L[ℂ] E) : L' T = (adjoint J' ∘L V) ∘L T ∘L G := rfl
    have hRc : ContinuousOn res (sphere (0 : ℂ) (g / 2)) :=
      continuousOn_inverse_smul_one_sub fun w hw ↦ (hfree w hw).1
    have hinv : ContinuousOn (fun w : ℂ ↦ w⁻¹) (sphere (0 : ℂ) (g / 2)) :=
      continuousOn_inv₀.mono fun w hw ↦ ne_of_mem_sphere hw hρ.ne'
    have e : Set.EqOn (fun w ↦ w • L (ρ 2 w))
        (fun w ↦ L' (res w) + w⁻¹ • (adjoint J' ∘L (W ∘L J' - V ∘L G)))
        (sphere (0 : ℂ) (g / 2)) := by
      intro w hw
      have hw0 : w ≠ 0 := ne_of_mem_sphere hw hρ.ne'
      have hRV : res w ∘L V ∘L J' = w • (res w ∘L G) - G := by
        have h1 : res w * (w • 1 - D) = 1 := Ring.inverse_mul_cancel _ (hfree w hw).1
        have h2 : res w * D = w • res w - 1 := by
          rw [mul_sub, mul_smul_comm, mul_one] at h1
          rw [← h1]
          abel
        rw [← hG, ← comp_assoc, ← ContinuousLinearMap.mul_def, h2, sub_comp, smul_comp, one_def,
          id_comp]
      have h3 : (V * res w * V + W) ∘L J' = V ∘L (res w ∘L V ∘L J') + W ∘L J' := rfl
      change w • L (ρ 2 w) = L' (res w) + w⁻¹ • (adjoint J' ∘L (W ∘L J' - V ∘L G))
      rw [hρ2]
      refine (hword _ w hw).trans ?_
      rw [h3, hRV, hL', comp_sub, comp_smul, comp_add, comp_sub, comp_smul, comp_sub, smul_add,
        smul_sub, smul_smul, inv_mul_cancel₀ hw0, one_smul, smul_sub, comp_assoc]
      abel
    have hzero : L' (q 0) = 0 := by
      have : L' (q 0) = (adjoint J' ∘L V ∘L J') ∘L (adjoint J' ∘L G) := by rw [hq0]; rfl
      rw [this, hG0, comp_zero]
    have hi1 : CircleIntegrable (fun w ↦ L' (res w)) 0 (g / 2) :=
      (L'.continuous.comp_continuousOn hRc).circleIntegrable hρ.le
    have hi2 : CircleIntegrable (fun w ↦ w⁻¹ • (adjoint J' ∘L (W ∘L J' - V ∘L G))) 0 (g / 2) :=
      (hinv.smul continuousOn_const).circleIntegrable hρ.le
    rw [← hq', circleIntegral.integral_congr hρ.le e, circleIntegral.integral_add hi1 hi2,
      smul_add, hconst,
      L'.circleIntegral_comp_comm (hRc.circleIntegrable hρ.le), ← map_smul]
    have : N₀ • ∮ w in C(0, g / 2), res w = q 0 := by simp only [q, hρ0, res]
    rw [this, hzero, zero_add]
  -- the values at real numbers
  have hH (t : ℝ) : IsSelfAdjoint (D + (t : ℂ) • V + ((t : ℂ) ^ 2) • W) := by
    have h1 : IsSelfAdjoint (t : ℂ) := Complex.conj_ofReal t
    exact (hD.add (h1.smul hV)).add ((h1.pow 2).smul hW)
  have hval (t : ℝ) (ht : 0 < t) (ht' : t ≤ r / 2) : ∃ Q : E →L[ℂ] E, IsStarProjection Q ∧
      Commute (D + (t : ℂ) • V + ((t : ℂ) ^ 2) • W) Q ∧ ‖Q - J' ∘L adjoint J'‖ ≤ t / (3 * r) ∧
      ∑' i, (t : ℂ) ^ i • L (q i) = L Q ∧
      ∑' i, (t : ℂ) ^ i • L (q' i) = L ((D + (t : ℂ) • V + ((t : ℂ) ^ 2) • W) * Q) := by
    set H := D + (t : ℂ) • V + ((t : ℂ) ^ 2) • W
    have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
    have htr : t ≤ r := ht'.trans (by linarith)
    have hts (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (g / 2)) := hsum t (htn.trans_le htr) w hw
    have hu (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (g / 2)) : IsUnit (w • 1 - H) := (hts w hw).1
    have hbt (i : ℕ) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (g / 2)) :
        ‖(t : ℂ) ^ i • ρ i w‖ ≤ 2 / g * c i := by
      rw [norm_smul, norm_pow, htn, mul_comm]
      exact le_trans (by gcongr) (hb i w hw)
    have h1 : HasSum (fun i ↦ (t : ℂ) ^ i • q i)
        (N₀ • ∮ w in C(0, g / 2), Ring.inverse (w • 1 - H)) := by
      have h := (circleIntegral.hasSum_integral hρ.le (hcs.mul_left (2 / (g : ℝ)))
        (f := fun i w ↦ (t : ℂ) ^ i • ρ i w) (fun i ↦ (hρc i).const_smul ((t : ℂ) ^ i)) hbt
        fun w hw ↦ (hts w hw).2).const_smul N₀
      refine h.congr_fun fun i ↦ ?_
      simp only [q, circleIntegral.integral_smul]
      exact smul_comm _ _ _
    have h2 : HasSum (fun i ↦ (t : ℂ) ^ i • q' i)
        (N₀ • ∮ w in C(0, g / 2), w • Ring.inverse (w • 1 - H)) := by
      have h := (circleIntegral.hasSum_integral hρ.le
        ((hcs.mul_left (2 / (g : ℝ))).mul_left (g / 2 : ℝ))
        (f := fun i w ↦ (t : ℂ) ^ i • w • ρ i w)
        (fun i ↦ (hρc' i).const_smul ((t : ℂ) ^ i)) (fun i w hw ↦ by
          rw [smul_comm, norm_smul, show ‖w‖ = g / 2 by simpa using hw]
          gcongr
          exact hbt i w hw) fun w hw ↦ by
            simpa only [smul_comm w] using (hts w hw).2.const_smul w).const_smul N₀
      refine h.congr_fun fun i ↦ ?_
      simp only [q', circleIntegral.integral_smul]
      exact smul_comm _ _ _
    rw [circleIntegral_smul_inverse hρ hu, ← mul_smul_comm] at h2
    obtain ⟨hQ, hQc⟩ := isStarProjection_circleIntegral_inverse (hH t) hρ hu
    refine ⟨_, hQ, hQc, ?_, ?_, ?_⟩
    · have h3 := (hasSum_nat_add_iff' 1).mpr h1
      rw [range_one, sum_singleton, pow_zero, one_smul, hq0] at h3
      have hcs' := ((summable_nat_add_iff 1).mpr hcs).mul_left (t / r)
      refine (h3.norm_le_of_bounded hcs'.hasSum fun i ↦ ?_).trans ?_
      · rw [norm_smul, norm_pow, htn, div_mul_eq_mul_div, le_div_iff₀ hr']
        calc t ^ (i + 1) * ‖q (i + 1)‖ * r = t * (‖q (i + 1)‖ * (t ^ i * r)) := by ring
          _ ≤ t * (‖q (i + 1)‖ * ((r : ℝ) ^ i * r)) := by gcongr
          _ ≤ t * c (i + 1) := by
            rw [← pow_succ]
            gcongr
            exact hqb (i + 1)
      · rw [tsum_mul_left]
        calc t / r * ∑' i, c (i + 1) ≤ t / r * (1 / 3) := by gcongr
          _ = t / (3 * r) := by field_simp
    · simpa only [Function.comp_def, map_smul] using (L.hasSum h1).tsum_eq
    · simpa only [Function.comp_def, map_smul] using (L.hasSum h2).tsum_eq
  let M : PowerSeries (X →L[ℂ] X) := .mk fun i ↦ L (q i)
  let A : PowerSeries (X →L[ℂ] X) := .mk fun i ↦ L (q' i)
  have hMi (i : ℕ) : coeff i M = L (q i) := coeff_mk _ _
  have hAi (i : ℕ) : coeff i A = L (q' i) := coeff_mk _ _
  have hM0 : coeff 0 M = 1 := by
    have : L (J' ∘L adjoint J') = (adjoint J' ∘L J') ∘L (adjoint J' ∘L J') := rfl
    rw [hMi, hq0, this, hJJ, one_def, comp_id]
  have hMn : absNorm r (M - 1) ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
    have h := absNorm_le_third (r := r) (κ := 1) (f := M - 1) hcs hc3
      (by rw [map_sub, hM0, coeff_zero_one, sub_self]) fun i ↦ by
        rw [map_sub, coeff_one, ite_eq_right i.succ_ne_zero, sub_zero, hMi, NNReal.coe_one, one_mul]
        exact (mul_le_mul_of_nonneg_right (hLn _) (by positivity)).trans (hqb (i + 1))
    rwa [one_mul] at h
  have hAn : absNorm r A ≤ ((g / 6 : ℝ≥0) : ℝ≥0∞) := by
    have h := absNorm_le_third (r := r) (κ := g / 2) (f := A) hcs hc3 (by rw [hAi, hA0]) fun i ↦ by
        rw [hAi]
        exact (mul_le_mul_of_nonneg_right (hLn _) (by positivity)).trans (hqb' (i + 1))
    rwa [show g / 2 * (1 / 3) = g / 6 by ring] at h
  have hMt : absNorm r M ≠ ∞ := by
    have h := (absNorm_add_le r (M - 1) 1).trans
      (add_le_add hMn (absNorm_one_le r (norm_id_le (𝕜 := ℂ) (E := X))))
    rw [sub_add_cancel] at h
    exact ne_top_of_le_ne_top (by simp) h
  refine ⟨M, A, hM0, (hAi 0).trans hA0, (hAi 1).trans hA1, ?_, ?_, hMn, hAn, fun hW0 i ↦ ⟨?_, ?_⟩,
    fun G hG hG0 ↦ (hAi 2).trans (hA2 G hG hG0), ?_⟩
  · refine isSelfAdjoint_coeff hr (half_pos hr') hMt fun t ht ht' ↦ ?_
    obtain ⟨Q, hQ, -, -, h, -⟩ := hval t ht ht'
    simp only [hMi, h]
    exact hQ.isSelfAdjoint.adjoint_conj J'
  · refine isSelfAdjoint_coeff hr (half_pos hr') (ne_top_of_le_ne_top ENNReal.coe_ne_top hAn)
      fun t ht ht' ↦ ?_
    obtain ⟨Q, hQ, hQc, -, -, h⟩ := hval t ht ht'
    simp only [hAi, h]
    exact (((hH t).commute_iff hQ.isSelfAdjoint).mp hQc).adjoint_conj J'
  · rw [hAi, ← hq']
    simp only [hρW hW0, hL, res]
  · rw [hMi, ← hq]
    simp only [hρW hW0, hL, res]
  · intro t ht ht'
    obtain ⟨Q, h1, h2, h3, h4, h5⟩ := hval t ht ht'
    exact ⟨Q, h1, h2, h3, by simp only [hMi]; exact h4, by simp only [hAi]; exact h5⟩

end CftAnyons.BottomBand
