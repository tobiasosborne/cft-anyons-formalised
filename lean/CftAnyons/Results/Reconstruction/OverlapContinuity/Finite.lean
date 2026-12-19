/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ContractiveFactorization
public import CftAnyons.ForMathlib.TracePositivePart
public import Mathlib.Analysis.MeanInequalities

/-! # Finite inequalities for the trace defect, upper tail and fractional overlap -/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap

namespace CftAnyons

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {ι : Type*} [Fintype ι]

local instance : CompleteSpace K := FiniteDimensional.completeSpace ℂ K

omit [FiniteDimensional ℂ K] in
private theorem projection_diagonal_expansion (v : OrthonormalBasis ι ℂ K) (P : K →L[ℂ] K)
    (x : K) :
    (⟪x, P x⟫_ℂ).re = ∑ j, (⟪x, P (v j)⟫_ℂ * ⟪v j, x⟫_ℂ).re := by
  calc
    _ = (⟪x, P (∑ j, ⟪v j, x⟫_ℂ • v j)⟫_ℂ).re := by rw [v.sum_repr']
    _ = _ := by simp [inner_sum, inner_smul_right, Complex.re_sum, mul_comm]

private theorem projection_weight_left (u v : OrthonormalBasis ι ℂ K) (r : ι → ℝ)
    {R P : K →L[ℂ] K} (hR : IsSelfAdjoint R)
    (hr : ∀ i, R (u i) = (r i : ℂ) • u i) (hP : IsStarProjection P) :
    (∑ i, ∑ j, r i * ‖⟪u i, P (v j)⟫_ℂ‖ ^ 2) =
      (LinearMap.trace ℂ K (R * P : K →L[ℂ] K)).re := by
  rw [LinearMap.re_trace_mul_of_eigenbasis u P hR hr]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, hP.re_inner_apply_eq_norm_sq]
  have he (j : ι) : ⟪u i, P (v j)⟫_ℂ = ⟪P (u i), v j⟫_ℂ := by
    simpa only [show P.adjoint = P from hP.isSelfAdjoint.star_eq] using
      (P.adjoint_inner_left (v j) (u i)).symm
  simp_rw [he, v.sum_sq_norm_inner_left]

private theorem projection_weight_right (u v : OrthonormalBasis ι ℂ K) (s : ι → ℝ)
    {S P : K →L[ℂ] K} (hS : IsSelfAdjoint S)
    (hs : ∀ j, S (v j) = (s j : ℂ) • v j) (hP : IsStarProjection P) :
    (∑ i, ∑ j, s j * ‖⟪u i, P (v j)⟫_ℂ‖ ^ 2) =
      (LinearMap.trace ℂ K (S * P : K →L[ℂ] K)).re := by
  rw [LinearMap.re_trace_mul_of_eigenbasis v P hS hs, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, u.sum_sq_norm_inner_right, hP.re_inner_apply_eq_norm_sq]

/-- The trace of the positive part is bounded by the upper tail and (k/L).
`module: overlap-continuity.defect_le` -/
theorem trace_posPart_le_tail (u v : OrthonormalBasis ι ℂ K) (r s : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j) (hr1 : ∑ i, r i = 1) (_hs1 : ∑ j, s j = 1)
    (R S : K →L[ℂ] K) (hR : ∀ i, R (u i) = (r i : ℂ) • u i)
    (hS : ∀ j, S (v j) = (s j : ℂ) • v j) (L : ℝ) (hL : 0 < L) (k : ℝ) (hk : 1 < k) :
    (LinearMap.trace ℂ K ((R - (L : ℂ) • S)⁺ : K →L[ℂ] K)).re ≤
      (∑ i, ∑ j, if k * s j < r i then r i * ‖⟪u i, v j⟫_ℂ‖ ^ 2 else 0) + k / L := by
  have hRp := (u.nonneg_of_apply_eq_smul hr hR).isSelfAdjoint
  have hSp := (v.nonneg_of_apply_eq_smul hs hS).isSelfAdjoint
  have hA := hRp.sub ((show IsSelfAdjoint (L : ℂ) from Complex.conj_ofReal L).smul hSp)
  obtain ⟨P, hP, hp⟩ := hA.exists_isStarProjection_mul_eq_posPart
  let c i j := ‖⟪u i, v j⟫_ℂ‖
  let b i j := ‖⟪u i, P (v j)⟫_ℂ‖
  let w i j := if k * s j < r i then r i * c i j ^ 2 else 0
  have hk0 : 0 < k := by linarith
  have hpoint (i j : ι) :
      2 * (r i * (⟪u i, P (v j)⟫_ℂ * ⟪v j, u i⟫_ℂ).re) ≤
        w i j + r i * b i j ^ 2 + (k / L) * (r i * c i j ^ 2) + L * (s j * b i j ^ 2) := by
    have hc : ‖⟪v j, u i⟫_ℂ‖ = c i j := norm_inner_symm _ _
    have hb : (⟪u i, P (v j)⟫_ℂ * ⟪v j, u i⟫_ℂ).re ≤ b i j * c i j := by
      simpa only [norm_mul, hc] using Complex.re_le_norm (⟪u i, P (v j)⟫_ℂ * ⟪v j, u i⟫_ℂ)
    calc
      _ ≤ 2 * (r i * (b i j * c i j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (hr i)) (by norm_num)
      _ ≤ _ := by
        dsimp only [w]
        split_ifs with h
        · nlinarith [mul_nonneg (hr i) (sq_nonneg (b i j - c i j)),
            mul_nonneg (div_nonneg hk0.le hL.le) (mul_nonneg (hr i) (sq_nonneg (c i j))),
            mul_nonneg hL.le (mul_nonneg (hs j) (sq_nonneg (b i j)))]
        · have hab : 2 * (r i * (b i j * c i j)) ≤
              (k / L) * (r i * c i j ^ 2) + (L / k) * (r i * b i j ^ 2) := by
            have he :
                (k / L) * (r i * c i j ^ 2) + (L / k) * (r i * b i j ^ 2) -
                  2 * (r i * (b i j * c i j)) = r i * (L * b i j - k * c i j) ^ 2 / (k * L) := by
              field_simp
              ring
            rw [← sub_nonneg, he]
            exact div_nonneg (mul_nonneg (hr i) (sq_nonneg _)) (mul_nonneg hk0.le hL.le)
          have hbs : (L / k) * (r i * b i j ^ 2) ≤ L * (s j * b i j ^ 2) := by
            have hr' : r i / k ≤ s j :=
              (div_le_iff₀ hk0).2 (by simpa [mul_comm] using le_of_not_gt h)
            calc
              _ = L * ((r i / k) * b i j ^ 2) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr'
                (sq_nonneg _)) hL.le
          linarith [mul_nonneg (hr i) (sq_nonneg (b i j))]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ ↦
    Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ ↦ hpoint i j
  have ht := LinearMap.re_trace_mul_of_eigenbasis u P hRp hR
  simp_rw [projection_diagonal_expansion v P] at ht
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ht] at hsum
  have hl := projection_weight_left u v r hRp hR hP
  change (∑ i, ∑ j, r i * b i j ^ 2) = _ at hl
  have hn : (∑ i, ∑ j, r i * c i j ^ 2) = 1 := by
    simpa only [c, ← Finset.mul_sum, v.sum_sq_norm_inner_left, u.norm_eq_one, one_pow, mul_one]
      using hr1
  simp_rw [← Finset.mul_sum] at hl hn
  have hs' := projection_weight_right u v s hSp hS hP
  change (∑ i, ∑ j, s j * b i j ^ 2) = _ at hs'
  rw [hl, hs', hn, mul_one] at hsum
  rw [← hp, sub_mul, smul_mul_assoc]
  change ((LinearMap.trace ℂ K) ((R * P : K →L[ℂ] K).toLinearMap -
    (L : ℂ) • (S * P : K →L[ℂ] K).toLinearMap)).re ≤ (∑ i, ∑ j, w i j) + k / L
  simp only [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
  linarith

private theorem fractional_overlap_scalar {a b k t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 1 < k) (ht0 : 0 < t) (ht1 : t < 1) :
    let c := k ^ (-t)
    let w := if k * b < a then a else 0
    0 ≤ a ^ (1 - t) * b ^ t ∧ a ^ (1 - t) * b ^ t ≤ (1 - t) * a + t * b ∧
    (1 - c) * w - t * b ≤ a - a ^ (1 - t) * b ^ t ∧
    a - a ^ (1 - t) * b ^ t ≤ (1 - c) * a + w := by
  dsimp only
  have hk0 : 0 < k := by linarith
  have hc : k ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk.le (by linarith)
  have he : a ^ (1 - t) * (a / k) ^ t = k ^ (-t) * a := by
    rw [Real.div_rpow ha hk0.le, ← mul_div_assoc, ← Real.rpow_add_of_nonneg ha (by linarith) ht0.le,
      sub_add_cancel, Real.rpow_one, Real.rpow_neg hk0.le, div_eq_inv_mul]
  have hq : 0 ≤ a ^ (1 - t) * b ^ t := by positivity
  have ham := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht1.le) ht0.le ha hb
    (sub_add_cancel 1 t)
  refine ⟨hq, ham, ?_, ?_⟩
  · split_ifs with h
    · have hba : b ≤ a / k := (le_div_iff₀ hk0).2 (by simpa only [mul_comm b k] using h.le)
      have h' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hba ht0.le)
        (Real.rpow_nonneg ha (1 - t))
      rw [he] at h'
      nlinarith [mul_nonneg ht0.le hb]
    · nlinarith [mul_nonneg ht0.le ha]
  · split_ifs with h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc) ha]
    · have hab : a / k ≤ b := (div_le_iff₀ hk0).2 (by
        rw [mul_comm b k]
        exact le_of_not_gt h)
      have h' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg ha hk0.le) hab ht0.le)
        (Real.rpow_nonneg ha (1 - t))
      rw [he] at h'
      linarith

private theorem sqrt_apply_norm_sq {A : K →L[ℂ] K} (hA : 0 ≤ A) (x : K) :
    ‖CFC.sqrt A x‖ ^ 2 = (⟪x, A x⟫_ℂ).re := by
  have h := (CFC.sqrt A).apply_norm_sq_eq_inner_adjoint_right x
  change _ = (⟪x, (star (CFC.sqrt A) * CFC.sqrt A) x⟫_ℂ).re at h
  rwa [(CFC.sqrt_nonneg A).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self A hA] at h

private theorem sqrt_apply_eigenvector {A : K →L[ℂ] K} (hA : 0 ≤ A) {x : K} {a : ℝ}
    (hx : A x = (a : ℂ) • x) : CFC.sqrt A x = (↑(√a) : ℂ) • x := by
  rw [CFC.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact rpow_apply_of_apply_eq_smul hA hx

/-- The square root of the upper tail is bounded by the square root of the trace defect
and the threshold ratio. `module: overlap-continuity.tail_le` -/
theorem sqrt_tail_le (u v : OrthonormalBasis ι ℂ K) (r s : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j) (hr1 : ∑ i, r i = 1) (_hs1 : ∑ j, s j = 1)
    (R S : K →L[ℂ] K) (hR : ∀ i, R (u i) = (r i : ℂ) • u i)
    (hS : ∀ j, S (v j) = (s j : ℂ) • v j) (L : ℝ) (hL : 0 < L) (k : ℝ) (hk : 1 < k) :
    √(∑ i, ∑ j, if k * s j < r i then r i * ‖⟪u i, v j⟫_ℂ‖ ^ 2 else 0) ≤
      √((LinearMap.trace ℂ K ((R - (L : ℂ) • S)⁺ : K →L[ℂ] K)).re) + √(L / k) := by
  have hR0 := u.nonneg_of_apply_eq_smul hr hR
  have hS0 := v.nonneg_of_apply_eq_smul hs hS
  have hA := hR0.isSelfAdjoint.sub
    ((show IsSelfAdjoint (L : ℂ) from Complex.conj_ofReal L).smul hS0.isSelfAdjoint)
  have hk0 : 0 < k := by linarith
  let D := (R - (L : ℂ) • S)⁺
  have hD : 0 ≤ D := CFC.posPart_nonneg _
  let X := CFC.sqrt R
  let Y := (↑(√L) : ℂ) • CFC.sqrt S
  let Z := CFC.sqrt D
  have hnorm (x : K) : ‖X x‖ ^ 2 ≤ ‖Y x‖ ^ 2 + ‖Z x‖ ^ 2 := by
    have h := (nonneg_iff_isPositive.mp
      (sub_nonneg.mpr (sub_le_iff_le_add'.mp (CFC.le_posPart hA)))).re_inner_nonneg_right x
    change 0 ≤ Complex.re ⟪x, (((L : ℂ) • S + D) - R) x⟫_ℂ at h
    simp only [sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right,
      inner_smul_right, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at h
    change ‖CFC.sqrt R x‖ ^ 2 ≤ ‖(↑(√L) : ℂ) • CFC.sqrt S x‖ ^ 2 + ‖CFC.sqrt D x‖ ^ 2
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hL.le, sqrt_apply_norm_sq hR0, sqrt_apply_norm_sq hS0,
      sqrt_apply_norm_sq hD]
    linarith
  obtain ⟨W, hW, hWX⟩ :=
    LinearMap.exists_contractive_row_of_norm_sq_le X.toLinearMap Y.toLinearMap Z.toLinearMap hnorm
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ K K).symm.toContinuousLinearMap
  let B := W.comp (e.comp (ContinuousLinearMap.inl ℂ K K))
  let C := W.comp (e.comp (ContinuousLinearMap.inr ℂ K K))
  have hB (x : K) : ‖B x‖ ≤ ‖x‖ := by
    change ‖W (WithLp.toLp 2 (x, 0))‖ ≤ ‖x‖
    refine (W.le_of_opNorm_le hW _).trans_eq ?_
    rw [one_mul]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hC (x : K) : ‖C x‖ ≤ ‖x‖ := by
    change ‖W (WithLp.toLp 2 (0, x))‖ ≤ ‖x‖
    refine (W.le_of_opNorm_le hW _).trans_eq ?_
    rw [one_mul]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hB' (x : K) : ‖B.adjoint x‖ ≤ ‖x‖ := by
    rw [← one_mul ‖x‖]
    apply B.adjoint.le_of_opNorm_le
    change ‖star B‖ ≤ 1
    rw [norm_star, opNorm_le_iff zero_le_one]
    simpa only [one_mul] using hB
  have hX (x : K) : X x = B (Y x) + C (Z x) := by
    change X x = W (e (Y x, 0)) + W (e (0, Z x))
    rw [← map_add, ← map_add]
    rw [Prod.mk_add_mk, add_zero, zero_add]
    change X x = W (WithLp.toLp 2 (Y x, Z x))
    exact (hWX x).symm
  let entries (A : K →L[ℂ] K) : EuclideanSpace ℂ (ι × ι) :=
    WithLp.toLp 2 fun p ↦ if k * s p.2 < r p.1 then ⟪u p.1, A (v p.2)⟫_ℂ else 0
  have hentries (A : K →L[ℂ] K) : ‖entries A‖ ^ 2 =
      ∑ i, ∑ j, if k * s j < r i then ‖⟪u i, A (v j)⟫_ℂ‖ ^ 2 else 0 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ‖if k * s j < r i then ⟪u i, A (v j)⟫_ℂ else 0‖ ^ 2 = _
    split_ifs <;> simp
  have hXentry : ‖entries X‖ ^ 2 =
      ∑ i, ∑ j, if k * s j < r i then r i * ‖⟪u i, v j⟫_ℂ‖ ^ 2 else 0 := by
    rw [hentries]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hx : ⟪u i, X (v j)⟫_ℂ = ⟪X (u i), v j⟫_ℂ :=
      ((CFC.sqrt_nonneg R).isSelfAdjoint.isSymmetric (u i) (v j)).symm
    rw [hx, show X (u i) = (↑(√(r i)) : ℂ) • u i from sqrt_apply_eigenvector hR0 (hR i)]
    split_ifs
    · rw [inner_smul_left, Complex.conj_ofReal, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hr i)]
    · rfl
  have hYentry : ‖entries (B * Y)‖ ^ 2 ≤ L / k := by
    rw [hentries]
    calc
      _ ≤ ∑ i, ∑ j, (L / k) * (r i * ‖⟪u i, B (v j)⟫_ℂ‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with h
        · change ‖⟪u i, B ((↑(√L) : ℂ) • CFC.sqrt S (v j))⟫_ℂ‖ ^ 2 ≤ _
          rw [sqrt_apply_eigenvector hS0 (hS j), map_smul, map_smul, inner_smul_right,
            inner_smul_right, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt hL.le, Real.sq_sqrt (hs j)]
          have hs' : s j ≤ r i / k :=
            (le_div_iff₀ hk0).2 (by simpa only [mul_comm (s j) k] using h.le)
          calc
            _ ≤ L * ((r i / k) * ‖⟪u i, B (v j)⟫_ℂ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' (sq_nonneg _)) hL.le
            _ = _ := by ring
        · exact mul_nonneg (div_nonneg hL.le hk0.le) (mul_nonneg (hr i) (sq_nonneg _))
      _ = (L / k) * ∑ i, r i * ‖B.adjoint (u i)‖ ^ 2 := by
        simp_rw [← Finset.mul_sum, ← B.adjoint_inner_left, v.sum_sq_norm_inner_left]
      _ ≤ L / k := by
        conv_rhs => rw [← mul_one (L / k), ← hr1]
        gcongr with i
        exact mul_le_of_le_one_right (hr i)
          (by simpa [u.norm_eq_one] using (pow_le_pow_left₀ (norm_nonneg _) (hB' (u i)) 2))
  have hZentry : ‖entries (C * Z)‖ ^ 2 ≤ (LinearMap.trace ℂ K D).re := by
    rw [hentries, Finset.sum_comm, LinearMap.trace_eq_sum_inner _ v, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      _ ≤ ∑ i, ‖⟪u i, C (Z (v j))⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs
        · rfl
        · exact sq_nonneg _
      _ = ‖C (Z (v j))‖ ^ 2 := u.sum_sq_norm_inner_right _
      _ ≤ ‖Z (v j)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC _) 2
      _ = _ := sqrt_apply_norm_sq hD _
  have hadd : entries X = entries (B * Y) + entries (C * Z) := by
    ext ⟨i, j⟩
    change (if k * s j < r i then ⟪u i, X (v j)⟫_ℂ else 0) =
      (if k * s j < r i then ⟪u i, B (Y (v j))⟫_ℂ else 0) +
      (if k * s j < r i then ⟪u i, C (Z (v j))⟫_ℂ else 0)
    split_ifs <;> simp [hX, inner_add_right]
  rw [← hXentry, Real.sqrt_sq (norm_nonneg _), hadd, add_comm (√_) (√(L / k))]
  exact (norm_add_le _ _).trans (add_le_add
    (Real.le_sqrt_of_sq_le hYentry) (Real.le_sqrt_of_sq_le hZentry))

omit [FiniteDimensional ℂ K] in
private theorem overlap_weight_sums (u v : OrthonormalBasis ι ℂ K) (r s : ι → ℝ)
    (hr1 : ∑ i, r i = 1) (hs1 : ∑ j, s j = 1) :
    (∑ i, ∑ j, r i * ‖⟪u i, v j⟫_ℂ‖ ^ 2) = 1 ∧
    (∑ i, ∑ j, s j * ‖⟪u i, v j⟫_ℂ‖ ^ 2) = 1 := by
  constructor
  · simpa only [← Finset.mul_sum, v.sum_sq_norm_inner_left, u.norm_eq_one, one_pow, mul_one]
      using hr1
  · rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, u.sum_sq_norm_inner_right, v.norm_eq_one, one_pow, mul_one]
      using hs1

/-- Bounds for the fractional overlap in terms of the upper tail.
`module: overlap-continuity.overlap` -/
theorem fractional_overlap_bounds (u v : OrthonormalBasis ι ℂ K) (r s : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j) (hr1 : ∑ i, r i = 1) (hs1 : ∑ j, s j = 1)
    (R S : K →L[ℂ] K) (hR : ∀ i, R (u i) = (r i : ℂ) • u i)
    (hS : ∀ j, S (v j) = (s j : ℂ) • v j) (k : ℝ) (hk : 1 < k)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    let q := (LinearMap.trace ℂ K (R ^ (1 - t) * S ^ t : K →L[ℂ] K)).re
    let T := ∑ i, ∑ j, if k * s j < r i then r i * ‖⟪u i, v j⟫_ℂ‖ ^ 2 else 0
    0 ≤ q ∧ q ≤ 1 ∧ (1 - k ^ (-t)) * T - t ≤ 1 - q ∧ 1 - q ≤ 1 - k ^ (-t) + T := by
  let m i j := ‖⟪u i, v j⟫_ℂ‖ ^ 2
  let q i j := r i ^ (1 - t) * s j ^ t
  let w i j := if k * s j < r i then r i else 0
  have hm i j : 0 ≤ m i j := sq_nonneg _
  have hwn i j : w i j * m i j = if k * s j < r i then r i * m i j else 0 := by
    dsimp [w]
    split_ifs <;> simp
  have hR0 := u.nonneg_of_apply_eq_smul hr hR
  have hS0 := v.nonneg_of_apply_eq_smul hs hS
  have htr := LinearMap.re_trace_mul_of_eigenbases u v
    (A := R ^ (1 - t)) (B := S ^ t)
    (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := R)))
    (fun i ↦ by
      simpa using rpow_apply_of_apply_eq_smul (t := 1 - t) hR0 (hR i))
    (fun j ↦ by
      simpa using rpow_apply_of_apply_eq_smul (t := t) hS0 (hS j))
  obtain ⟨h₁, h₂⟩ := overlap_weight_sums u v r s hr1 hs1
  change (∑ i, ∑ j, r i * m i j) = 1 at h₁
  change (∑ i, ∑ j, s j * m i j) = 1 at h₂
  simp_rw [← Finset.mul_sum] at h₁
  have hw (i j : ι) := fractional_overlap_scalar (hr i) (hs j) hk ht0 ht1
  dsimp only
  rw [htr]
  change 0 ≤ (∑ i, ∑ j, q i j * m i j) ∧ _ ∧ _ ∧ _
  have htail : (∑ i, ∑ j, if k * s j < r i then r i * ‖⟪u i, v j⟫_ℂ‖ ^ 2 else 0) =
      ∑ i, ∑ j, w i j * m i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hwn i j).symm
  rw [htail]
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hw i j).1 (hm i j), ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, ∑ j, ((1 - t) * r i + t * s j) * m i j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hw i j).2.1 (hm i j)
      _ = 1 := by
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h₁, h₂]
        ring
  · let c := 1 - k ^ (-t)
    have hpoint (i j : ι) : c * w i j - t * s j ≤ r i - q i j := (hw i j).2.2.1
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ ↦
      Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ ↦
        mul_le_mul_of_nonneg_right (hpoint i j) (hm i j)
    simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    rw [h₁, h₂, mul_one] at h
    exact h
  · let c := 1 - k ^ (-t)
    have hpoint (i j : ι) : r i - q i j ≤ c * r i + w i j := (hw i j).2.2.2
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ ↦
      Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ ↦
        mul_le_mul_of_nonneg_right (hpoint i j) (hm i j)
    simp_rw [sub_mul, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h₁, mul_one] at h
    exact h

end CftAnyons
