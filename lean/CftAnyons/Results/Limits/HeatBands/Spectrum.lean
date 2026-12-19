/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EnergyBand
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Results.Limits.TraceInBases
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Finitely many spectral points above a positive threshold

A positive contraction of finite extended trace norm has only finitely many
points of its real spectrum in `[r, ∞)` for every `r > 0`: tent functions at
finitely many such points have pairwise orthogonal ranges on which the
operator is bounded below, and a testing sum bounds their number. At a
threshold outside the spectrum the energy band then has finite rank.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem mem_spectrum_Icc_of_nonneg_le_one {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    {x : ℝ} (hx : x ∈ spectrum ℝ Q) : x ∈ Set.Icc 0 1 :=
  ⟨spectrum_nonneg_of_nonneg h0 hx,
    (CFC.le_one_iff (R := ℝ) Q (IsSelfAdjoint.of_nonneg h0)).mp h1 x hx⟩

private theorem adjoint_cfc (φ : ℝ → ℝ) (Q : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (cfc φ Q) = cfc φ Q := by
  have h : IsSelfAdjoint (cfc φ Q) := IsSelfAdjoint.cfc
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at h
  exact h

/-- Step <1>4 of the Lamport proof: on the range of `φ(Q)`, the quadratic
form of `Q` is bounded below where `x φ(x)² ≥ r' φ(x)²` on the spectrum. -/
private theorem re_inner_ge_of_mem_range_cfc {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spectrum ℝ Q)) {r' : ℝ}
    (hφr : ∀ x ∈ spectrum ℝ Q, r' * (φ x * φ x) ≤ x * (φ x * φ x))
    {y : H} (hy : y ∈ LinearMap.range (cfc φ Q).toLinearMap) :
    r' * ‖y‖ ^ 2 ≤ (⟪y, Q y⟫_ℂ).re := by
  have hsa : IsSelfAdjoint Q := IsSelfAdjoint.of_nonneg h0
  obtain ⟨x, hx⟩ := hy
  have hyx : y = cfc φ Q x := hx.symm
  subst hyx
  set P := cfc φ Q with hP
  have hadjP : ContinuousLinearMap.adjoint P = P := adjoint_cfc φ Q
  have hPP : cfc (fun t ↦ φ t * φ t) Q = P * P := cfc_mul φ φ Q hφ hφ
  have hPQ : cfc (fun t ↦ φ t * t) Q = P * Q := by
    have h := cfc_mul φ id Q hφ continuousOn_id
    rw [cfc_id ℝ Q] at h
    exact h
  have hU : cfc (fun t ↦ φ t * t * φ t) Q = P * Q * P := by
    calc cfc (fun t ↦ φ t * t * φ t) Q
        = cfc (fun t ↦ φ t * t) Q * P := cfc_mul _ φ Q (hφ.mul continuousOn_id) hφ
      _ = (P * Q) * P := by rw [hPQ]
      _ = P * Q * P := rfl
  have hV : cfc (fun t ↦ r' * (φ t * φ t)) Q = r' • (P * P) := by
    calc cfc (fun t ↦ r' * (φ t * φ t)) Q
        = cfc (fun _ ↦ r') Q * cfc (fun t ↦ φ t * φ t) Q :=
          cfc_mul _ _ Q continuousOn_const (hφ.mul hφ)
      _ = algebraMap ℝ (H →L[ℂ] H) r' * (P * P) := by rw [cfc_const r' Q, hPP]
      _ = r' • (P * P) := by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hZ : 0 ≤ cfc (fun t ↦ φ t * t * φ t) Q - cfc (fun t ↦ r' * (φ t * φ t)) Q := by
    refine sub_nonneg.mpr (cfc_mono (fun x hx ↦ ?_) (continuousOn_const.mul (hφ.mul hφ))
      ((hφ.mul continuousOn_id).mul hφ))
    calc r' * (φ x * φ x) ≤ x * (φ x * φ x) := hφr x hx
      _ = φ x * x * φ x := by ring
  have hInnerU : ⟪x, cfc (fun t ↦ φ t * t * φ t) Q x⟫_ℂ = ⟪P x, Q (P x)⟫_ℂ := by
    rw [hU, mul_apply_eq_comp, mul_apply_eq_comp]
    have h := ContinuousLinearMap.adjoint_inner_right P x (Q (P x))
    rw [hadjP] at h
    exact h
  have hInnerV : ⟪x, cfc (fun t ↦ r' * (φ t * φ t)) Q x⟫_ℂ =
      ((r' * ‖P x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hV, smul_apply, mul_apply_eq_comp,
      show r' • P (P x) = (r' : ℂ) • P (P x) from RCLike.real_smul_eq_coe_smul r' _,
      inner_smul_right]
    have h : ⟪x, P (P x)⟫_ℂ = ⟪P x, P x⟫_ℂ := by
      have h1 := ContinuousLinearMap.adjoint_inner_right P x (P x)
      rw [hadjP] at h1
      exact h1
    rw [h, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow]
    rfl
  have hnonneg := (norm_inner_self_of_nonneg _ hZ x).2.1
  rw [sub_apply, inner_sub_right, Complex.sub_re, hInnerU, hInnerV,
    Complex.ofReal_re, sub_nonneg] at hnonneg
  exact hnonneg

/-- Step <1>5, counting form: `n` distinct spectral points above `r` force
`(r / 2) * n ≤ ‖Q‖₁`. -/
private theorem card_mul_le_of_subset_spectrum {Q : H →L[ℂ] H} (h0 : 0 ≤ Q)
    (hT : extendedTraceNorm Q ≠ ⊤) {r : ℝ} (hr : 0 < r)
    (t : Finset ℝ) (ht : ∀ lam ∈ t, lam ∈ spectrum ℝ Q ∧ r ≤ lam) :
    (r / 2) * (t.card : ℝ) ≤ (extendedTraceNorm Q).toReal := by
  classical
  have hsa : IsSelfAdjoint Q := IsSelfAdjoint.of_nonneg h0
  set s : Finset ℝ := insert (r / 3)
    (((t ×ˢ t).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ |p.1 - p.2| / 3) with hsdef
  have hsne : s.Nonempty := ⟨r / 3, Finset.mem_insert_self _ _⟩
  set δ := s.min' hsne with hδdef
  have hδmem : δ ∈ s := Finset.min'_mem s hsne
  have hδpos : 0 < δ := by
    rcases Finset.mem_insert.mp hδmem with h | h
    · rw [h]; positivity
    · obtain ⟨⟨a, b⟩, hp, hδeq⟩ := Finset.mem_image.mp h
      rw [Finset.mem_filter] at hp
      rw [← hδeq]
      have hab : a ≠ b := hp.2
      have : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
      positivity
  have hδr : δ ≤ r / 3 := Finset.min'_le s _ (Finset.mem_insert_self _ _)
  have hδle : ∀ k j : t, k ≠ j → 3 * δ ≤ |(k : ℝ) - (j : ℝ)| := by
    intro k j hkj
    have hmem : |(k : ℝ) - (j : ℝ)| / 3 ∈ s := by
      apply Finset.mem_insert_of_mem
      have hp : ((k : ℝ), (j : ℝ)) ∈ (t ×ˢ t).filter (fun p ↦ p.1 ≠ p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨k.2, j.2⟩, Subtype.val_injective.ne hkj⟩
      exact Finset.mem_image_of_mem _ hp
    have h := Finset.min'_le s _ hmem
    linarith
  set φ : t → ℝ → ℝ := fun k x ↦ max 0 (1 - |x - (k : ℝ)| / δ) with hφdef
  have hφeq : ∀ k x, φ k x = max 0 (1 - |x - (k : ℝ)| / δ) := fun k x ↦ rfl
  have hφcont : ∀ k : t, Continuous (φ k) := by
    intro k
    rw [show φ k = fun x ↦ max 0 (1 - |x - (k : ℝ)| / δ) from funext (hφeq k)]
    exact continuous_const.max
      (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const δ))
  have hφlt : ∀ (k : t) {x : ℝ}, φ k x ≠ 0 → |x - (k : ℝ)| < δ := by
    intro k x hne
    rw [hφeq] at hne
    have hpos : 0 < max 0 (1 - |x - (k : ℝ)| / δ) :=
      lt_of_le_of_ne (le_max_left _ _) (Ne.symm hne)
    have h1 : 0 < 1 - |x - (k : ℝ)| / δ := by
      rcases max_choice 0 (1 - |x - (k : ℝ)| / δ) with h | h
      · rw [h] at hpos; exact (lt_irrefl 0 hpos).elim
      · rwa [h] at hpos
    have h2 : |x - (k : ℝ)| / δ < 1 := by linarith
    exact (div_lt_one hδpos).mp h2
  set P : t → H →L[ℂ] H := fun k ↦ cfc (φ k) Q with hPdef
  have hPne : ∀ k : t, ∃ x : H, P k x ≠ 0 := by
    intro k
    have hnorm1 : (1 : ℝ) ≤ ‖P k‖ := by
      have h := norm_apply_le_norm_cfc (φ k) Q (ht k k.2).1 (hφcont k).continuousOn hsa
      have hval : φ k (k : ℝ) = 1 := by simp [hφeq]
      rwa [hval, norm_one] at h
    by_contra hcon
    have hall : ∀ x : H, P k x = 0 := fun x ↦ not_not.mp (not_exists.mp hcon x)
    have : P k = 0 := ContinuousLinearMap.ext hall
    rw [this] at hnorm1
    simp only [norm_zero] at hnorm1
    exact not_le_of_gt one_pos hnorm1
  choose x0 hx0 using hPne
  set e : t → H := fun k ↦ ((‖P k (x0 k)‖ : ℂ))⁻¹ • P k (x0 k) with hedef
  have hnorm_e : ∀ k : t, ‖e k‖ = 1 := by
    intro k
    rw [show e k = ((‖P k (x0 k)‖ : ℂ))⁻¹ • P k (x0 k) from rfl, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx0 k))]
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with hij
    · subst hij
      rw [inner_self_eq_norm_sq_to_K, hnorm_e i]
      norm_num
    · have hfun : (fun x ↦ φ i x * φ j x) = 0 := by
        funext x
        rw [Pi.zero_apply]
        rcases eq_or_ne (φ i x) 0 with hi0 | hi0
        · simp [hi0]
        rcases eq_or_ne (φ j x) 0 with hj0 | hj0
        · simp [hj0]
        · exfalso
          have h1 := hφlt i hi0
          have h2 := hφlt j hj0
          have h3 := hδle i j hij
          have htri : |(i : ℝ) - (j : ℝ)| ≤ |x - (i : ℝ)| + |x - (j : ℝ)| := by
            calc |(i : ℝ) - (j : ℝ)| = |(x - (j : ℝ)) - (x - (i : ℝ))| := by ring_nf
              _ ≤ |x - (j : ℝ)| + |x - (i : ℝ)| := abs_sub _ _
              _ = |x - (i : ℝ)| + |x - (j : ℝ)| := add_comm _ _
          linarith
      have hprod : P i * P j = 0 := by
        calc P i * P j = cfc (fun x ↦ φ i x * φ j x) Q :=
              (cfc_mul (φ i) (φ j) Q (hφcont i).continuousOn (hφcont j).continuousOn).symm
          _ = 0 := by rw [hfun]; exact cfc_zero ℝ Q
      have hinner0 : ⟪P i (x0 i), P j (x0 j)⟫_ℂ = 0 := by
        have h := ContinuousLinearMap.adjoint_inner_right (P i) (x0 i) (P j (x0 j))
        rw [adjoint_cfc] at h
        rw [← h, ← mul_apply_eq_comp, hprod]
        simp
      rw [show e i = ((‖P i (x0 i)‖ : ℂ))⁻¹ • P i (x0 i) from rfl,
        show e j = ((‖P j (x0 j)‖ : ℂ))⁻¹ • P j (x0 j) from rfl,
        inner_smul_left, inner_smul_right, hinner0]
      simp
  have hdiag : ∀ k : t, ENNReal.ofReal (r / 2) ≤ ‖⟪e k, Q (e k)⟫_ℂ‖ₑ := by
    intro k
    have hmem : e k ∈ LinearMap.range (P k).toLinearMap :=
      ⟨((‖P k (x0 k)‖ : ℂ))⁻¹ • x0 k, by rw [map_smul]; rfl⟩
    have hlb := re_inner_ge_of_mem_range_cfc h0 (hφcont k).continuousOn (r' := r / 2)
      (φ := φ k) (fun x _ ↦ ?_) hmem
    swap
    · by_cases hx0 : φ k x = 0
      · simp [hx0]
      · have h1 := hφlt k hx0
        have hxge : r / 2 ≤ x := by
          have hk := (ht k k.2).2
          have : (k : ℝ) - δ < x := by
            have h := neg_lt_of_abs_lt h1
            linarith
          linarith
        exact mul_le_mul_of_nonneg_right hxge (mul_self_nonneg _)
    rw [hnorm_e k, one_pow, mul_one] at hlb
    rw [eNorm_eq_ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hlb.trans (Complex.re_le_norm _))
  have hsum : ENNReal.ofReal ((t.card : ℝ) * (r / 2)) ≤ extendedTraceNorm Q := by
    calc ENNReal.ofReal ((t.card : ℝ) * (r / 2))
        = ∑ _k : t, ENNReal.ofReal (r / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ k : t, ‖⟪e k, Q (e k)⟫_ℂ‖ₑ := Finset.sum_le_sum fun k _ ↦ hdiag k
      _ ≤ extendedTraceNorm Q := extendedTraceNorm_testSum_le_fintype Q hon hon
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hT).mp hsum
  rwa [mul_comm] at hreal

private theorem finite_spectrum_Ici {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) (_h1 : Q ≤ 1)
    (hT : extendedTraceNorm Q ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    (spectrum ℝ Q ∩ Set.Ici r).Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt ((extendedTraceNorm Q).toReal / (r / 2))
  obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have ht : ∀ lam ∈ t, lam ∈ spectrum ℝ Q ∧ r ≤ lam := fun lam hlam ↦ ht_sub hlam
  have hle := card_mul_le_of_subset_spectrum h0 hT hr t ht
  rw [ht_card] at hle
  have hgt : (extendedTraceNorm Q).toReal < (r / 2) * (n : ℝ) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < r / 2)] at hn
    linarith [hn]
  exact (not_le.mpr hgt) hle

omit [CompleteSpace H] in
private theorem continuousOn_indicator_Ici_of_not_mem {Q : H →L[ℂ] H} {r : ℝ}
    (hr : r ∉ spectrum ℝ Q) :
    ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ Q) := by
  intro x hx
  have hxr : x ≠ r := fun h ↦ hr (h ▸ hx)
  rcases lt_or_gt_of_ne hxr with h | h
  · apply ContinuousAt.continuousWithinAt
    have hev : Set.indicator (Set.Ici r) (1 : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      filter_upwards [isOpen_Iio.mem_nhds h] with y hy
      have hny : y ∉ Set.Ici r := not_le.mpr hy
      simp [Set.indicator_of_notMem hny]
    exact Filter.EventuallyEq.continuousAt hev
  · apply ContinuousAt.continuousWithinAt
    have hev : Set.indicator (Set.Ici r) (1 : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ ↦ 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with y hy
      have hny : y ∈ Set.Ici r := le_of_lt hy
      simp [Set.indicator_of_mem hny]
    exact Filter.EventuallyEq.continuousAt hev

/-- A positive contraction of finite extended trace norm has finitely many
spectral points above each positive threshold, and at a regular threshold
its energy band has finite rank. `module: heat-bands.regular` -/
theorem finite_spectrum_of_extendedTraceNorm (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hT : extendedTraceNorm X ≠ ⊤) (r : ℝ) (hr : 0 < r) :
    (spectrum ℝ X ∩ Set.Ici r).Finite ∧
      (r ∉ spectrum ℝ X →
        FiniteDimensional ℂ (LinearMap.range (energyBand X r : H →ₗ[ℂ] H))) := by
  refine ⟨finite_spectrum_Ici h0 h1 hT hr, fun hreg ↦ ?_⟩
  have hχ : ContinuousOn (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) (spectrum ℝ X) :=
    continuousOn_indicator_Ici_of_not_mem hreg
  refine (finrank_le_of_extendedTraceNorm X _ r hr (fun y hy ↦ ?_) hT).1
  refine re_inner_ge_of_mem_range_cfc h0 hχ (fun x _ ↦ ?_) hy
  by_cases hx : x ∈ Set.Ici r
  · have hxv : Set.indicator (Set.Ici r) (1 : ℝ → ℝ) x = 1 := by
      simp [Set.indicator_of_mem hx]
    rw [hxv]
    simp only [mul_one]
    exact hx
  · have hxv : Set.indicator (Set.Ici r) (1 : ℝ → ℝ) x = 0 := Set.indicator_of_notMem hx _
    simp [hxv]

end CftAnyons
