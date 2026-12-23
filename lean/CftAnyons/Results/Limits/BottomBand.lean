/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BandApproximation
public import CftAnyons.ForMathlib.PowerSeriesInvSqrt
public import CftAnyons.Results.Limits.BottomBand.Coefficients

/-!
# The lowest band of a perturbed matrix as a power series

Let `D` vanish on the range of an isometry `J` and be at least `g > 0` on its complement. For small
`t` the matrix `D + t V + t ^ 2 W` has a low band, whose energy is a power series in `t` with
self-adjoint coefficients `F i`.

Let `Q t` be the Riesz projection onto the band, and let `M` and `A` be the power series of
`J† Q t J` and `J† (D + t V + t ^ 2 W) Q t J`. The band is the range of the isometry `Q t J N t`,
where `N M N = 1`, and its energy is `F = N A N`.

## Main results

* `CftAnyons.exists_band_expansion`: `module: bottom-band.main`.
-/

@[expose] public section

open ContinuousLinearMap Metric PowerSeries
open scoped InnerProductSpace ENNReal NNReal

namespace CftAnyons

namespace BottomBand

section Algebra

variable {R : Type*} [Ring R]

/-- The coefficient of order `n` of a product lies in a subalgebra if every product of coefficients
that contributes to it has both factors in the subalgebra or a factor `0`. -/
private theorem coeff_mul_mem_of_or [Algebra ℂ R] (S : Subalgebra ℂ R) {f h : PowerSeries R} {n : ℕ}
    (hfh : ∀ i j, i + j = n → (coeff i f ∈ S ∧ coeff j h ∈ S) ∨ coeff i f = 0 ∨ coeff j h = 0) :
    coeff n (f * h) ∈ S := by
  rw [coeff_mul]
  refine S.sum_mem fun p hp ↦ ?_
  rcases hfh p.1 p.2 (Finset.mem_antidiagonal.mp hp) with ⟨h1, h2⟩ | h1 | h1
  · exact S.mul_mem h1 h2
  · rw [h1, zero_mul]
    exact S.zero_mem
  · rw [h1, mul_zero]
    exact S.zero_mem

/-- Factors with constant coefficient `1` do not change the first nonzero coefficient. -/
private theorem coeff_mul_mul_eq {N A : PowerSeries R} (hN : coeff 0 N = 1) {b : ℕ}
    (hA : ∀ i < b, coeff i A = 0) : ∀ i < b + 1, coeff i (N * A * N) = coeff i A := by
  intro i hi
  have hL : ∀ i < 1, coeff i (N - 1) = 0 := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [map_sub, hN, coeff_zero_one, sub_self]
  have e : N * A * N = A + ((N - 1) * A * N + A * (N - 1)) := by noncomm_ring
  have h1 := coeff_mul_eq_zero_of_lt_add (b := 0) (coeff_mul_eq_zero_of_lt_add hL hA) (g := N)
    (by simp) i (by omega)
  rw [e, map_add, map_add, h1, coeff_mul_eq_zero_of_lt_add hA hL i hi, add_zero, add_zero]

/-- If the coefficients of `N` and `A` below order `n` lie in a subalgebra, then so does the
difference of the coefficients of `N * A * N` and `A` of order `n`. -/
private theorem coeff_mul_mul_sub_mem [Algebra ℂ R] (S : Subalgebra ℂ R) {N A : PowerSeries R}
    (hN : coeff 0 N = 1) (hA : coeff 0 A = 0) {n : ℕ} (hNS : ∀ i < n, coeff i N ∈ S)
    (hAS : ∀ i < n, coeff i A ∈ S) : coeff n (N * A * N) - coeff n A ∈ S := by
  have hL0 : coeff 0 (N - 1) = 0 := by rw [map_sub, hN, coeff_zero_one, sub_self]
  have hLS (i : ℕ) (hi : i < n) : coeff i (N - 1) ∈ S := by
    rw [map_sub, coeff_one]
    split_ifs
    exacts [S.sub_mem (hNS i hi) S.one_mem, S.sub_mem (hNS i hi) S.zero_mem]
  have e : N * A * N = A + ((N - 1) * A * N + A * (N - 1)) := by noncomm_ring
  have h1 (k : ℕ) (hk : k ≤ n) : coeff k ((N - 1) * A) ∈ S :=
    coeff_mul_mem_of_or S fun i j hij ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact .inr (.inl hL0)
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact .inr (.inr hA)
      exact .inl ⟨hLS i (by omega), hAS j (by omega)⟩
  have h2 : coeff 0 ((N - 1) * A) = 0 := by
    refine coeff_mul_eq_zero_of_lt_add (a := 0) (b := 1) (by simp) (fun i hi ↦ ?_) 0 (by omega)
    rwa [Nat.lt_one_iff.mp hi]
  rw [e, map_add, add_sub_cancel_left, map_add]
  refine S.add_mem (coeff_mul_mem_of_or S fun i j hij ↦ ?_) (coeff_mul_mem_of_or S fun i j hij ↦ ?_)
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact .inr (.inl h2)
    exact .inl ⟨h1 i (by omega), hNS j (by omega)⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact .inr (.inl hA)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact .inr (.inr hL0)
    exact .inl ⟨hAS i (by omega), hLS j (by omega)⟩

end Algebra

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The energies off the band. If `Q` is close to the projection onto the range of `J` and `K` is
small, then the form of `D + K` is large on the kernel of `Q`. -/
private theorem le_re_inner_of_apply_eq_zero {D K Q : E →L[ℂ] E} (hD : IsSelfAdjoint D)
    (J : X →ₗᵢ[ℂ] E) (hJ : D ∘L J.toContinuousLinearMap = 0) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ y ∈ (LinearMap.range J.toLinearMap)ᗮ, g * ‖y‖ ^ 2 ≤ (⟪y, D y⟫_ℂ).re)
    (hQ : ‖Q - J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap‖ ≤ 1 / 6)
    (hK : ‖K‖ ≤ g / 16) {y : E} (hy : Q y = 0) :
    7 * g / 8 * ‖y‖ ^ 2 ≤ (⟪y, (D + K) y⟫_ℂ).re := by
  set x := adjoint J.toContinuousLinearMap y
  set y' := y - J x
  have hy' : y' ∈ (LinearMap.range J.toLinearMap)ᗮ := sub_apply_mem_orthogonal J y
  have hsplit : y = J x + y' := by simp [y']
  have hDJ (x : X) : D (J x) = 0 := congr($hJ x)
  have hJy : ⟪J x, y'⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hy' _ ⟨x, rfl⟩
  have hDy : ⟪y, D y⟫_ℂ = ⟪y', D y'⟫_ℂ := by
    have h1 : D y = D y' := by rw [hsplit, map_add, hDJ, zero_add]
    have h2 : ⟪J x, D y'⟫_ℂ = 0 := by
      rw [← hD.isSymmetric.apply_clm, hDJ, inner_zero_left]
    rw [h1]
    conv_lhs => rw [hsplit]
    rw [inner_add_left, h2, zero_add]
  have h1 : ‖y‖ ^ 2 = ‖J x‖ ^ 2 + ‖y'‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hJy
  have h2 : ‖J x‖ ≤ 1 / 6 * ‖y‖ := by
    have h := (Q - J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap).le_of_opNorm_le hQ y
    rw [sub_apply, hy, zero_sub, norm_neg] at h
    exact h
  have h3 : -(g / 16 * ‖y‖ ^ 2) ≤ (⟪y, K y⟫_ℂ).re := by
    have h := (Complex.abs_re_le_norm ⟪y, K y⟫_ℂ).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (K.le_of_opNorm_le hK y) (norm_nonneg y)))
    have := (abs_le.mp h).1
    linarith
  rw [add_apply, inner_add_right, Complex.add_re, hDy]
  have h4 := hgap y' hy'
  have h5 : ‖J x‖ ^ 2 ≤ 1 / 36 * ‖y‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by ring)
  nlinarith [mul_le_mul_of_nonneg_left h5 hg.le, mul_nonneg hg.le (sq_nonneg ‖y‖)]

/-- The isometry onto the band. Let `Q` be a projection that commutes with `H` and is close to the
projection onto the range of `J`, and let `S` be self-adjoint with `S (J† Q J) S = 1`. Then
`B = Q J S` is an isometry onto the range of `Q`, and `B† H B = S (J† H Q J) S`. -/
private theorem exists_isometry {H Q : E →L[ℂ] E} (J : X →ₗᵢ[ℂ] E) (hQ : IsStarProjection Q)
    (hHQ : Commute H Q)
    (hQJ : ‖Q - J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap‖ ≤ 1 / 6)
    {S : X →L[ℂ] X} (hS : IsSelfAdjoint S)
    (hSS : S * (adjoint J.toContinuousLinearMap ∘L Q ∘L J.toContinuousLinearMap) * S = 1) :
    ∃ B : X →ₗᵢ[ℂ] E, B.toContinuousLinearMap = Q ∘L J.toContinuousLinearMap ∘L S ∧
      (∀ y, Q y = y → y ∈ LinearMap.range B.toLinearMap) ∧
      adjoint B.toContinuousLinearMap ∘L H ∘L B.toContinuousLinearMap =
        S * (adjoint J.toContinuousLinearMap ∘L (H * Q) ∘L J.toContinuousLinearMap) * S := by
  set J' := J.toContinuousLinearMap
  let B₀ : X →L[ℂ] E := Q ∘L J' ∘L S
  have hQQ : Q ∘L Q = Q := hQ.isIdempotentElem.eq
  have hadj : adjoint B₀ = S ∘L adjoint J' ∘L Q := by
    simp only [B₀, adjoint_comp, hS.adjoint_eq, hQ.isSelfAdjoint.adjoint_eq, comp_assoc]
  have hcomp (T : E →L[ℂ] E) (hT : Q ∘L T ∘L Q = T ∘L Q) :
      adjoint B₀ ∘L T ∘L B₀ = S * (adjoint J' ∘L (T ∘L Q) ∘L J') * S := by
    rw [hadj, ← hT]
    rfl
  have hBB : adjoint B₀ ∘L B₀ = 1 := by
    have h := hcomp 1 (by rw [one_def, id_comp, hQQ])
    rw [one_def, id_comp, id_comp] at h
    rw [h, hSS]
  let B : X →ₗᵢ[ℂ] E := ⟨B₀.toLinearMap, B₀.norm_map_iff_adjoint_comp_self.mpr hBB⟩
  refine ⟨B, rfl, fun y hy ↦ ?_, hcomp H ?_⟩
  · set y' := y - B₀ (adjoint B₀ y)
    have hQB (x : X) : Q (B₀ x) = B₀ x := congr($hQQ (J' (S x)))
    have h1 : Q y' = y' := by rw [map_sub, hy, hQB]
    have h2 : adjoint B₀ y' = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congr($hBB (adjoint B₀ y)).symm
    have h3 : S (adjoint J' y') = 0 := by
      rw [hadj, comp_apply, comp_apply, h1] at h2
      exact h2
    have h4 : adjoint J' y' = 0 := by
      have h := congr($hSS (adjoint J' y'))
      rwa [mul_apply_eq_comp, h3, map_zero, one_apply_eq_self, eq_comm] at h
    have h5 := (Q - J' ∘L adjoint J').le_of_opNorm_le hQJ y'
    rw [sub_apply, comp_apply, h1, h4, map_zero, sub_zero] at h5
    have h6 : y' = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg y'])
    exact ⟨adjoint B₀ y, (sub_eq_zero.mp h6).symm⟩
  · have h : H ∘L Q = Q ∘L H := hHQ.eq
    rw [h, ← comp_assoc, hQQ]

end BottomBand

open BottomBand

/-- **The lowest band of a perturbed matrix as a power series.** Let `D` vanish on the range of the
isometry `J` and be at least `g > 0` on its complement, and let `r ‖V‖ + r ^ 2 ‖W‖ ≤ g / 8`. There
are self-adjoint `F i` with `‖F i‖ ≤ g / r ^ i` such that for `0 < t ≤ r / 2` the partial sums of
`∑ t ^ i F i` are energies of a low band of `D + t V + t ^ 2 W`, with the comparison map `J`. The
first coefficients are `0` and `J† V J`, and the second is explicit if the first ones vanish. If
`W = 0` and the circle integrals `a i` and `m i` of the free resolvent are scalar for `i < n`, then
so are the `F i`, and `F n` is `a n` up to a scalar. `module: bottom-band.main` -/
theorem exists_band_expansion {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [CompleteSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (D V W : E →L[ℂ] E) (hD : IsSelfAdjoint D)
    (hV : IsSelfAdjoint V) (hW : IsSelfAdjoint W) (J : X →ₗᵢ[ℂ] E)
    (hJ : D ∘L J.toContinuousLinearMap = 0) {g r : ℝ} (hg : 0 < g) (hr : 0 < r)
    (hgap : ∀ y ∈ (LinearMap.range J.toLinearMap)ᗮ, g * ‖y‖ ^ 2 ≤ (⟪y, D y⟫_ℂ).re)
    (hrV : r * ‖V‖ + r ^ 2 * ‖W‖ ≤ g / 8) :
    let J' := J.toContinuousLinearMap
    let res : ℂ → E →L[ℂ] E := fun w ↦ Ring.inverse (w • 1 - D)
    let a : ℕ → X →L[ℂ] X := fun i ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ w in C(0, g / 2), w • (adjoint J' ∘L (res w * (V * res w) ^ i) ∘L J')
    let m : ℕ → X →L[ℂ] X := fun i ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ w in C(0, g / 2), adjoint J' ∘L (res w * (V * res w) ^ i) ∘L J'
    ∃ F : ℕ → X →L[ℂ] X, (∀ i, IsSelfAdjoint (F i)) ∧ F 0 = 0 ∧ F 1 = adjoint J' ∘L V ∘L J' ∧
      (∀ i, ‖F i‖ ≤ g / r ^ i) ∧
      (F 1 = 0 → ∀ G : X →L[ℂ] E, D ∘L G = V ∘L J' → adjoint J' ∘L G = 0 →
        F 2 = adjoint J' ∘L (W ∘L J' - V ∘L G)) ∧
      (W = 0 → ∀ n, 0 < n → (∀ i < n, (∃ z : ℂ, a i = z • 1) ∧ ∃ z : ℂ, m i = z • 1) →
        (∀ i < n, ∃ z : ℂ, F i = z • 1) ∧ ∃ z : ℂ, F n = a n + z • 1) ∧
      ∀ t : ℝ, 0 < t → t ≤ r / 2 → ∀ k : ℕ,
        IsBandApproximation (D + (t : ℂ) • V + ((t : ℂ) ^ 2) • W)
          (∑ i ∈ Finset.range (k + 1), ((t : ℂ) ^ i) • F i) J' (2 * t / r)
          (2 * g * (t / r) ^ (k + 1)) (7 * g / 8) := by
  lift g to ℝ≥0 using hg.le
  lift r to ℝ≥0 using hr.le
  intro J' res a m
  have hg' : 0 < g := hg
  have hr' : 0 < r := hr
  obtain ⟨M, A, hM0, hA0, hA1, hMs, hAs, hMn, hAn, hWam, hA2, hval⟩ :=
    exists_band_series D V W hD hV hW J hJ hg' hr' hgap hrV
  obtain ⟨N, hNMN, hN0, hNs, hNn, hNS⟩ :=
    exists_mul_mul_eq_one (norm_id_le (𝕜 := ℂ) (E := X)) hM0 hMs hMn
  have hNn' : absNorm r N ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
    have h := (absNorm_add_le r (N - 1) 1).trans
      (add_le_add hNn (absNorm_one_le r (norm_id_le (𝕜 := ℂ) (E := X))))
    rw [sub_add_cancel, ← ENNReal.coe_one, ← ENNReal.coe_add] at h
    exact h.trans_eq (by norm_num)
  have hMn' : absNorm r M ≤ ((4 / 3 : ℝ≥0) : ℝ≥0∞) := by
    have h := (absNorm_add_le r (M - 1) 1).trans
      (add_le_add hMn (absNorm_one_le r (norm_id_le (𝕜 := ℂ) (E := X))))
    rw [sub_add_cancel, ← ENNReal.coe_one, ← ENNReal.coe_add] at h
    exact h.trans_eq (by norm_num)
  have hNA : absNorm r (N * A) ≤ ((3 / 2 * (g / 6) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul]
    exact (absNorm_mul_le r _ _).trans (mul_le_mul' hNn' hAn)
  have hNM : absNorm r (N * M) ≤ ((3 / 2 * (4 / 3) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul]
    exact (absNorm_mul_le r _ _).trans (mul_le_mul' hNn' hMn')
  have hFn : absNorm r (N * A * N) ≤ ((g : ℝ≥0) : ℝ≥0∞) := by
    refine ((absNorm_mul_le r _ _).trans (mul_le_mul' hNA hNn')).trans ?_
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    linarith
  have hlow := coeff_mul_mul_eq hN0 (A := A) (b := 1) fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    exact hA0
  have hF0 : coeff 0 (N * A * N) = 0 := (hlow 0 (by omega)).trans hA0
  have hF1 : coeff 1 (N * A * N) = coeff 1 A := hlow 1 (by omega)
  refine ⟨fun i ↦ coeff i (N * A * N), fun i ↦ ?_, hF0, hF1.trans hA1, fun i ↦ ?_,
    fun h G hG hG0 ↦ ?_, fun hW0 n hn h ↦ ?_, fun t ht ht' k ↦ ?_⟩
  · have h := star_coeff_mul (star_coeff_mul (fun i ↦ (hNs i).star_eq) fun i ↦ (hAs i).star_eq)
      (fun i ↦ (hNs i).star_eq) i
    rwa [← mul_assoc] at h
  · rw [le_div_iff₀ (by positivity)]
    exact norm_coeff_mul_pow_le hFn i
  · rw [← hA2 G hG hG0]
    refine coeff_mul_mul_eq hN0 (b := 2) (fun i hi ↦ ?_) 2 (by omega)
    interval_cases i
    exacts [hA0, hF1.symm.trans h]
  · have hbot {T : X →L[ℂ] X} : T ∈ (⊥ : Subalgebra ℂ (X →L[ℂ] X)) ↔ ∃ z : ℂ, T = z • 1 := by
      simp only [Algebra.mem_bot, Set.mem_range, Algebra.algebraMap_eq_smul_one, eq_comm]
    have hAS (i : ℕ) (hi : i < n) : coeff i A ∈ (⊥ : Subalgebra ℂ (X →L[ℂ] X)) := by
      rw [(hWam hW0 i).1]
      exact hbot.mpr (h i hi).1
    have hNS' := hNS ⊥ n fun i hi ↦ by
      rw [(hWam hW0 i).2]
      exact hbot.mpr (h i hi).2
    refine ⟨fun i hi ↦ hbot.mp (coeff_mul_mem ⊥ (coeff_mul_mem ⊥ hNS' hAS) hNS' i hi), ?_⟩
    obtain ⟨z, hz⟩ := hbot.mp (coeff_mul_mul_sub_mem ⊥ hN0 hA0 hNS' hAS)
    refine ⟨z, ?_⟩
    rw [← hz, show a n = coeff n A from (hWam hW0 n).1.symm, add_sub_cancel]
  · obtain ⟨Q, hQ, hHQ, hQJ, hMt, hAt⟩ := hval t ht ht'
    have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
    have htr : ‖(t : ℂ)‖ ≤ r := htn.trans_le (ht'.trans (by linarith))
    have fin {f : PowerSeries (X →L[ℂ] X)} {C : ℝ≥0} (h : absNorm r f ≤ C) : absNorm r f ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top h
    set S := ∑' i, (t : ℂ) ^ i • coeff i N
    have hS : IsSelfAdjoint S := isSelfAdjoint_tsum hNs t
    have hSM : S * (adjoint J' ∘L Q ∘L J') * S = 1 := by
      rw [← hMt, ← tsum_pow_smul_coeff_mul (fin hNn') (fin hMn') htr,
        ← tsum_pow_smul_coeff_mul (fin hNM) (fin hNn') htr, hNMN,
        tsum_eq_single 0 fun i hi ↦ by rw [coeff_one, ite_eq_right hi, smul_zero]]
      simp
    have hSA : ∑' i, (t : ℂ) ^ i • coeff i (N * A * N) =
        S * (adjoint J' ∘L ((D + (t : ℂ) • V + ((t : ℂ) ^ 2) • W) * Q) ∘L J') * S := by
      rw [← hAt, ← tsum_pow_smul_coeff_mul (fin hNn') (fin hAn) htr,
        ← tsum_pow_smul_coeff_mul (fin hNA) (fin hNn') htr]
    have htr2 : t / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
    have hQJ' : ‖Q - J' ∘L adjoint J'‖ ≤ 1 / 6 := hQJ.trans (by
      rw [mul_comm, ← div_div]
      linarith)
    obtain ⟨B, hB, hBr, hBH⟩ := exists_isometry J hQ hHQ hQJ' hS hSM
    have hQB (x : X) : Q (B x) = B x := by
      have h : B x = Q (J' (S x)) := congr($hB x)
      rw [h]
      exact congr($(hQ.isIdempotentElem.eq) (J' (S x)))
    refine ⟨B, fun x ↦ hBr _ ?_, ?_, ?_, fun y hy ↦ ?_⟩
    · have h := congr($(hHQ.eq) (B x))
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hQB] at h
      exact h.symm
    · have hS1 : ‖S‖ ≤ 3 / 2 := by
        simpa using norm_tsum_sub_sum_range_le hr' hNn' htr 0
      have hS2 : ‖S - 1‖ ≤ t / r * (3 / 2) := by
        have h := norm_tsum_sub_sum_range_le hr' hNn' htr 1
        rw [htn, pow_one] at h
        simpa [hN0] using h
      have hJ1 : ‖J'‖ ≤ 1 := J.norm_toContinuousLinearMap_le
      have hJJ : adjoint J' ∘L J' = 1 := J'.norm_map_iff_adjoint_comp_self.mp J.norm_map
      have e : B.toContinuousLinearMap - J' =
          (Q - J' ∘L adjoint J') ∘L J' ∘L S + J' ∘L (S - 1) := by
        have h : (J' ∘L adjoint J') ∘L J' ∘L S = J' ∘L S := by
          rw [comp_assoc, ← comp_assoc (adjoint J'), hJJ, one_def, id_comp]
        rw [hB, sub_comp, h, comp_sub, one_def, comp_id]
        abel
      rw [e]
      calc _ ≤ ‖Q - J' ∘L adjoint J'‖ * (‖J'‖ * ‖S‖) + ‖J'‖ * ‖S - 1‖ :=
            (norm_add_le _ _).trans (add_le_add ((opNorm_comp_le _ _).trans
              (by gcongr; exact opNorm_comp_le _ _)) (opNorm_comp_le _ _))
        _ ≤ t / (3 * r) * (1 * (3 / 2)) + 1 * (t / r * (3 / 2)) := by gcongr
        _ = 2 * t / r := by field_simp; norm_num
    · rw [hBH, ← hSA]
      refine (norm_tsum_sub_sum_range_le hr' hFn htr (k + 1)).trans ?_
      rw [htn]
      have : 0 ≤ (t / r) ^ (k + 1) * (g : ℝ) := by positivity
      linarith
    · have hQy : Q y = 0 := by
        obtain ⟨x, hx⟩ := hBr (Q y) congr($(hQ.isIdempotentElem.eq) y)
        have h : ⟪Q y, y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hy _ ⟨x, hx⟩
        have h' : ⟪Q y, Q y⟫_ℂ = ⟪Q y, y⟫_ℂ := by
          rw [← hQ.isSelfAdjoint.isSymmetric.apply_clm]
          exact congr(⟪$(hQ.isIdempotentElem.eq) y, y⟫_ℂ)
        exact inner_self_eq_zero.mp (h'.trans h)
      rw [add_assoc]
      refine le_re_inner_of_apply_eq_zero hD J hJ hg hgap hQJ' ?_ hQy
      have h2 : t ^ 2 ≤ (r : ℝ) ^ 2 / 2 := by nlinarith
      calc ‖(t : ℂ) • V + ((t : ℂ) ^ 2) • W‖ ≤ t * ‖V‖ + t ^ 2 * ‖W‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, norm_smul, norm_pow, htn]
        _ ≤ r / 2 * ‖V‖ + (r : ℝ) ^ 2 / 2 * ‖W‖ := by gcongr
        _ ≤ g / 16 := by linarith

end CftAnyons
