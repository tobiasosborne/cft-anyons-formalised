/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Reconstruction.MassSeparation

/-!
# The mass functional of a refinement step

Module `mass-functional`. Let `V : K → K'` be a map between a coarse and a fine space, and let
`ξ₊, ξ₋ ∈ K`, `ξ'₊, ξ'₋ ∈ K'` be given, with overlaps `t_s = ⟪ξ'_s, V ξ_s⟫`. The mass functional
of a map `Y : K → K'` is
`Λ(Y) = re (t₋⁻¹ ⟪ξ'₋, Y ξ₋⟫) - re (t₊⁻¹ ⟪ξ'₊, Y ξ₊⟫)`, with Lean's convention `0⁻¹ = 0`.
For eigenvectors of `D` and `D'`, the functional of the defect `E = D' V - V D` is the change of
the splitting. It is bounded by the weighted norm `‖Y W_p‖`, with `W_p = (1 + |D|) ^ (-p)` given
by the real functional calculus. For matched eigenvectors of an isometry `V` it measures the
first-order response of the splitting to a deformation `X = A' V - V A + D' v - v D`, exactly
when `V` intertwines `D` and `D'`, and it takes every real value on a rank-one deformation.

## Main results

* `CftAnyons.inner_defect_eigenvectors`: the overlap of the defect between eigenvectors.
* `CftAnyons.mass_functional_defect`, `CftAnyons.mass_functional_defect_eq_mul`: the functional
  of the defect is the change of the splitting.
* `CftAnyons.abs_mass_functional_le`: the weighted bound.
* `CftAnyons.abs_mass_functional_response_sub_le`,
  `CftAnyons.abs_mass_functional_response_sub_mul_le`: the response to a deformation, up to the
  weighted defect.
* `CftAnyons.mass_functional_response_of_exact`: the exact response for an intertwining `V`.
* `CftAnyons.mass_functional_rankOne`: a rank-one deformation with prescribed functional.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace
open ContinuousLinearMap

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

/-- A self-adjoint operator moves onto the bra of its eigenvector as its real eigenvalue. -/
private lemma inner_apply_of_eigenvector {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D' : K' →L[ℂ] K') (hD' : IsSelfAdjoint D')
    (b' : ℝ) (ξ' : K') (hb' : D' ξ' = (b' : ℂ) • ξ') (y : K') :
    ⟪ξ', D' y⟫_ℂ = (b' : ℂ) * ⟪ξ', y⟫_ℂ := by
  have h := hD'.isSymmetric ξ' y
  simp only [coe_coe] at h
  rw [← h, hb', inner_smul_left, Complex.conj_ofReal]

/-- The overlap of the defect `D' V - V D` between eigenvectors `ξ` of `D` and `ξ'` of a
self-adjoint `D'` is the difference of the eigenvalues times the overlap of `V`.

`module: mass-functional.overlap` -/
theorem inner_defect_eigenvectors {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K)
    (D' : K' →L[ℂ] K') (hD' : IsSelfAdjoint D') (V : K →L[ℂ] K') (b b' : ℝ) (ξ : K) (ξ' : K')
    (hb : D ξ = (b : ℂ) • ξ) (hb' : D' ξ' = (b' : ℂ) • ξ') :
    ⟪ξ', (D' ∘L V - V ∘L D) ξ⟫_ℂ = ((b' - b : ℝ) : ℂ) * ⟪ξ', V ξ⟫_ℂ := by
  rw [sub_apply, comp_apply, comp_apply, inner_sub_right,
    inner_apply_of_eigenvector D' hD' b' ξ' hb', hb, map_smul, inner_smul_right,
    Complex.ofReal_sub, sub_mul]

private lemma re_inv_mul_ofReal_mul {t : ℂ} (ht : t ≠ 0) (c : ℝ) :
    RCLike.re (t⁻¹ * ((c : ℂ) * t)) = c := by
  rw [mul_left_comm, inv_mul_cancel₀ ht, mul_one, RCLike.re_to_complex, Complex.ofReal_re]

/-- For eigenvectors with nonzero overlaps, the mass functional of the defect is the change of the
splitting, `(b'₋ - b'₊) - (b₋ - b₊)`.

`module: mass-functional.defect` -/
theorem mass_functional_defect {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K)
    (D' : K' →L[ℂ] K') (hD' : IsSelfAdjoint D') (V : K →L[ℂ] K') (bp bm bp' bm' : ℝ)
    (ξp ξm : K) (ξp' ξm' : K') (hbp : D ξp = (bp : ℂ) • ξp) (hbm : D ξm = (bm : ℂ) • ξm)
    (hbp' : D' ξp' = (bp' : ℂ) • ξp') (hbm' : D' ξm' = (bm' : ℂ) • ξm')
    (htp : ⟪ξp', V ξp⟫_ℂ ≠ 0) (htm : ⟪ξm', V ξm⟫_ℂ ≠ 0) :
    RCLike.re ((⟪ξm', V ξm⟫_ℂ)⁻¹ * ⟪ξm', (D' ∘L V - V ∘L D) ξm⟫_ℂ) -
      RCLike.re ((⟪ξp', V ξp⟫_ℂ)⁻¹ * ⟪ξp', (D' ∘L V - V ∘L D) ξp⟫_ℂ) =
      (bm' - bp') - (bm - bp) := by
  rw [inner_defect_eigenvectors D D' hD' V bm bm' ξm ξm' hbm hbm',
    inner_defect_eigenvectors D D' hD' V bp bp' ξp ξp' hbp hbp', re_inv_mul_ofReal_mul htm,
    re_inv_mul_ofReal_mul htp]
  ring

/-- With splittings `b₋ - b₊ = m * μ` and `b'₋ - b'₊ = n * μ`, the mass functional of the defect
is `(n - m) * μ`.

`module: mass-functional.defect_mass` -/
theorem mass_functional_defect_eq_mul {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (hD' : IsSelfAdjoint D')
    (V : K →L[ℂ] K') (bp bm bp' bm' : ℝ) (ξp ξm : K) (ξp' ξm' : K')
    (hbp : D ξp = (bp : ℂ) • ξp) (hbm : D ξm = (bm : ℂ) • ξm)
    (hbp' : D' ξp' = (bp' : ℂ) • ξp') (hbm' : D' ξm' = (bm' : ℂ) • ξm')
    (htp : ⟪ξp', V ξp⟫_ℂ ≠ 0) (htm : ⟪ξm', V ξm⟫_ℂ ≠ 0) (μ m n : ℝ) (hm : bm - bp = m * μ)
    (hn : bm' - bp' = n * μ) :
    RCLike.re ((⟪ξm', V ξm⟫_ℂ)⁻¹ * ⟪ξm', (D' ∘L V - V ∘L D) ξm⟫_ℂ) -
      RCLike.re ((⟪ξp', V ξp⟫_ℂ)⁻¹ * ⟪ξp', (D' ∘L V - V ∘L D) ξp⟫_ℂ) = (n - m) * μ := by
  rw [mass_functional_defect D D' hD' V bp bm bp' bm' ξp ξm ξp' ξm' hbp hbm hbp' hbm' htp htm]
  linear_combination hn - hm

private lemma abs_re_inv_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : ℂ) (x y : E) : |RCLike.re (t⁻¹ * ⟪x, y⟫_ℂ)| ≤ ‖t‖⁻¹ * (‖x‖ * ‖y‖) := by
  refine (RCLike.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) (by positivity)

/-- The bound of one term of the mass functional by the weighted norm. -/
private lemma abs_re_inv_mul_inner_le_weighted {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] (D : K →L[ℂ] K) (hD : IsSelfAdjoint D) (b : ℝ) (ξ : K) (ξ' : K')
    (hb : D ξ = (b : ℂ) • ξ) (hξ : ‖ξ‖ = 1) (hξ' : ‖ξ'‖ = 1) (p : ℕ) (t : ℂ)
    (X : K →L[ℂ] K') :
    |RCLike.re (t⁻¹ * ⟪ξ', X ξ⟫_ℂ)| ≤
      ‖t‖⁻¹ * (1 + |b|) ^ p * ‖X ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ := by
  refine (abs_re_inv_mul_inner_le t ξ' (X ξ)).trans ?_
  have h := norm_apply_eigenvector_le_weighted D hD p X b ξ hb
  rw [hξ, mul_one] at h
  rw [hξ', one_mul, mul_assoc, mul_comm ((1 + |b|) ^ p)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- For unit eigenvectors `ξ₊`, `ξ₋` of a self-adjoint `D` and unit `ξ'₊`, `ξ'₋`, the mass
functional of `X` is bounded by `(|t₊|⁻¹ (1 + |b₊|) ^ p + |t₋|⁻¹ (1 + |b₋|) ^ p) ‖X W_p‖`.

`module: mass-functional.bound` -/
theorem abs_mass_functional_le {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] (D : K →L[ℂ] K)
    (hD : IsSelfAdjoint D) (V : K →L[ℂ] K') (bp bm : ℝ) (ξp ξm : K) (ξp' ξm' : K')
    (hbp : D ξp = (bp : ℂ) • ξp) (hbm : D ξm = (bm : ℂ) • ξm) (hξp : ‖ξp‖ = 1)
    (hξm : ‖ξm‖ = 1) (hξp' : ‖ξp'‖ = 1) (hξm' : ‖ξm'‖ = 1) (p : ℕ) (X : K →L[ℂ] K') :
    |RCLike.re ((⟪ξm', V ξm⟫_ℂ)⁻¹ * ⟪ξm', X ξm⟫_ℂ) -
        RCLike.re ((⟪ξp', V ξp⟫_ℂ)⁻¹ * ⟪ξp', X ξp⟫_ℂ)| ≤
      (‖⟪ξp', V ξp⟫_ℂ‖⁻¹ * (1 + |bp|) ^ p + ‖⟪ξm', V ξm⟫_ℂ‖⁻¹ * (1 + |bm|) ^ p) *
        ‖X ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ := by
  refine (abs_sub _ _).trans ((add_le_add
    (abs_re_inv_mul_inner_le_weighted D hD bm ξm ξm' hbm hξm hξm' p _ X)
    (abs_re_inv_mul_inner_le_weighted D hD bp ξp ξp' hbp hξp hξp' p _ X)).trans_eq ?_)
  ring

section Matched

variable {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K']

private lemma ne_zero_of_norm_eq_one {t : ℂ} (ht : ‖t‖ = 1) : t ≠ 0 :=
  norm_ne_zero_iff.mp (ht ▸ one_ne_zero)

omit [FiniteDimensional ℂ K] [FiniteDimensional ℂ K'] in
/-- For matched vectors `V ξ = t ξ'` with `‖ξ'‖ = 1`, the overlap is `t`. -/
private lemma inner_matched (V : K →L[ℂ] K') {ξ : K} {ξ' : K'} {t : ℂ} (hVξ : V ξ = t • ξ')
    (hξ' : ‖ξ'‖ = 1) : ⟪ξ', V ξ⟫_ℂ = t := by
  rw [hVξ, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ']
  simp

/-- An isometry maps matched vectors with `|t| = 1` and `‖ξ'‖ = 1` from a unit vector. -/
private lemma norm_matched (V : K →L[ℂ] K') (hV : V† ∘L V = 1) {ξ : K} {ξ' : K'} {t : ℂ}
    (hVξ : V ξ = t • ξ') (ht : ‖t‖ = 1) (hξ' : ‖ξ'‖ = 1) : ‖ξ‖ = 1 := by
  rw [← (norm_map_iff_adjoint_comp_self V).mpr hV ξ, hVξ, norm_smul, ht, hξ', one_mul]

/-- The adjoint of an isometry maps the fine vector of a matched pair back. -/
private lemma adjoint_apply_matched (V : K →L[ℂ] K') (hV : V† ∘L V = 1) {ξ : K} {ξ' : K'}
    {t : ℂ} (hVξ : V ξ = t • ξ') (ht : ‖t‖ = 1) : (V†) ξ' = (starRingEnd ℂ) t • ξ := by
  have h : t • (V†) ξ' = ξ := by rw [← map_smul, ← hVξ, ← comp_apply, hV, one_apply_eq_self]
  have hc : (starRingEnd ℂ) t * t = 1 := by
    rw [mul_comm, Complex.mul_conj', ht]
    simp
  rw [← h, smul_smul, hc, one_smul]

/-- One term of the mass functional of a deformation `A' V - V A + D' v - v D` at matched
eigenvectors. -/
private lemma re_response_eq (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (hD' : IsSelfAdjoint D')
    (V : K →L[ℂ] K') (hV : V† ∘L V = 1) (b b' : ℝ) (ξ : K) (ξ' : K') (hb : D ξ = (b : ℂ) • ξ)
    (hb' : D' ξ' = (b' : ℂ) • ξ') (t : ℂ) (ht : ‖t‖ = 1) (hVξ : V ξ = t • ξ') (hξ' : ‖ξ'‖ = 1)
    (A : K →L[ℂ] K) (A' : K' →L[ℂ] K') (v : K →L[ℂ] K') :
    RCLike.re ((⟪ξ', V ξ⟫_ℂ)⁻¹ * ⟪ξ', (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) ξ⟫_ℂ) =
      (RCLike.re ⟪ξ', A' ξ'⟫_ℂ - RCLike.re ⟪ξ, A ξ⟫_ℂ) +
        (b' - b) * RCLike.re (t⁻¹ * ⟪ξ', v ξ⟫_ℂ) := by
  have ht0 := ne_zero_of_norm_eq_one ht
  have hA : ⟪ξ', V (A ξ)⟫_ℂ = t * ⟪ξ, A ξ⟫_ℂ := by
    rw [← adjoint_inner_left, adjoint_apply_matched V hV hVξ ht, inner_smul_left,
      Complex.conj_conj]
  have hC : (⟪ξ', V ξ⟫_ℂ)⁻¹ * ⟪ξ', (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) ξ⟫_ℂ =
      (⟪ξ', A' ξ'⟫_ℂ - ⟪ξ, A ξ⟫_ℂ) + ((b' - b : ℝ) : ℂ) * (t⁻¹ * ⟪ξ', v ξ⟫_ℂ) := by
    rw [inner_matched V hVξ hξ']
    simp only [sub_apply, add_apply, comp_apply, inner_sub_right, inner_add_right, hA,
      inner_apply_of_eigenvector D' hD' b' ξ' hb', hb, hVξ, map_smul, inner_smul_right]
    push_cast
    linear_combination (⟪ξ', A' ξ'⟫_ℂ - ⟪ξ, A ξ⟫_ℂ) * inv_mul_cancel₀ ht0
  rw [hC]
  simp only [map_add, map_sub, RCLike.re_to_complex, Complex.re_ofReal_mul]

/-- The remainder of one term of the response is bounded by the weighted defect. -/
private lemma abs_response_remainder_le (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (hD : IsSelfAdjoint D) (V : K →L[ℂ] K') (hV : V† ∘L V = 1) (b b' : ℝ) (ξ : K) (ξ' : K')
    (hb : D ξ = (b : ℂ) • ξ) (hb' : D' ξ' = (b' : ℂ) • ξ') (t : ℂ) (ht : ‖t‖ = 1)
    (hVξ : V ξ = t • ξ') (hξ' : ‖ξ'‖ = 1) (p : ℕ) (v : K →L[ℂ] K') :
    |(b' - b) * RCLike.re (t⁻¹ * ⟪ξ', v ξ⟫_ℂ)| ≤
      (1 + |b|) ^ p * ‖v‖ * ‖(D' ∘L V - V ∘L D) ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ := by
  have hξ := norm_matched V hV hVξ ht hξ'
  have hE : (D' ∘L V - V ∘L D) ξ = (t * ((b' - b : ℝ) : ℂ)) • ξ' := by
    rw [sub_apply, comp_apply, comp_apply, hb, map_smul, hVξ, map_smul, hb', smul_smul,
      smul_smul, ← sub_smul]
    push_cast
    ring_nf
  have h1 : |b' - b| ≤ (1 + |b|) ^ p *
      ‖(D' ∘L V - V ∘L D) ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ := by
    have h := norm_apply_eigenvector_le_weighted D hD p (D' ∘L V - V ∘L D) b ξ hb
    rw [hE, norm_smul, norm_mul, ht, hξ', hξ, Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  have h2 : |RCLike.re (t⁻¹ * ⟪ξ', v ξ⟫_ℂ)| ≤ ‖v‖ := by
    refine (abs_re_inv_mul_inner_le t ξ' (v ξ)).trans ?_
    rw [ht, hξ', inv_one, one_mul, one_mul]
    simpa [hξ] using v.le_opNorm ξ
  rw [abs_mul]
  calc |b' - b| * |RCLike.re (t⁻¹ * ⟪ξ', v ξ⟫_ℂ)|
      ≤ ((1 + |b|) ^ p * ‖(D' ∘L V - V ∘L D) ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖) * ‖v‖ :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma abs_sub_sub_le_of_eq {x y am ap rm rp bm bp : ℝ} (hx : x = am + rm)
    (hy : y = ap + rp) (hm : |rm| ≤ bm) (hp : |rp| ≤ bp) : |(x - y) - (am - ap)| ≤ bp + bm := by
  rw [hx, hy, show am + rm - (ap + rp) - (am - ap) = rm - rp by ring, add_comm]
  exact (abs_sub _ _).trans (add_le_add hm hp)

end Matched

/-- For an isometry `V` with matched unit eigenvectors `V ξ_s = t_s ξ'_s`, `|t_s| = 1`, the mass
functional of `X = A' V - V A + D' v - v D` is the change `(a'₋ - a₋) - (a'₊ - a₊)` of the
expectations of `A'` and `A`, up to `((1 + |b₊|) ^ p + (1 + |b₋|) ^ p) ‖v‖ ‖E W_p‖`.

`module: mass-functional.response` -/
theorem abs_mass_functional_response_sub_le {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') (V : K →L[ℂ] K') (hV : V† ∘L V = 1)
    (bp bm bp' bm' : ℝ) (ξp ξm : K) (ξp' ξm' : K') (hbp : D ξp = (bp : ℂ) • ξp)
    (hbm : D ξm = (bm : ℂ) • ξm) (hbp' : D' ξp' = (bp' : ℂ) • ξp')
    (hbm' : D' ξm' = (bm' : ℂ) • ξm') (tp tm : ℂ) (htp : ‖tp‖ = 1) (htm : ‖tm‖ = 1)
    (hVp : V ξp = tp • ξp') (hVm : V ξm = tm • ξm') (hξp' : ‖ξp'‖ = 1) (hξm' : ‖ξm'‖ = 1)
    (p : ℕ) (A : K →L[ℂ] K) (A' : K' →L[ℂ] K') (v : K →L[ℂ] K') :
    |(RCLike.re ((⟪ξm', V ξm⟫_ℂ)⁻¹ * ⟪ξm', (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) ξm⟫_ℂ) -
        RCLike.re ((⟪ξp', V ξp⟫_ℂ)⁻¹ * ⟪ξp', (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) ξp⟫_ℂ)) -
      ((RCLike.re ⟪ξm', A' ξm'⟫_ℂ - RCLike.re ⟪ξm, A ξm⟫_ℂ) -
        (RCLike.re ⟪ξp', A' ξp'⟫_ℂ - RCLike.re ⟪ξp, A ξp⟫_ℂ))| ≤
      ((1 + |bp|) ^ p + (1 + |bm|) ^ p) * ‖v‖ *
        ‖(D' ∘L V - V ∘L D) ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ := by
  refine (abs_sub_sub_le_of_eq
    (re_response_eq D D' hD' V hV bm bm' ξm ξm' hbm hbm' tm htm hVm hξm' A A' v)
    (re_response_eq D D' hD' V hV bp bp' ξp ξp' hbp hbp' tp htp hVp hξp' A A' v)
    (abs_response_remainder_le D D' hD V hV bm bm' ξm ξm' hbm hbm' tm htm hVm hξm' p v)
    (abs_response_remainder_le D D' hD V hV bp bp' ξp ξp' hbp hbp' tp htp hVp hξp' p v)).trans_eq
    ?_
  ring

/-- With expectation splittings `a₋ - a₊ = m dμ` and `a'₋ - a'₊ = n dμ`, the mass functional of
the deformation is `(n - m) dμ` up to `((1 + |b₊|) ^ p + (1 + |b₋|) ^ p) ‖v‖ ‖E W_p‖`.

`module: mass-functional.response_mass` -/
theorem abs_mass_functional_response_sub_mul_le {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') (V : K →L[ℂ] K') (hV : V† ∘L V = 1)
    (bp bm bp' bm' : ℝ) (ξp ξm : K) (ξp' ξm' : K') (hbp : D ξp = (bp : ℂ) • ξp)
    (hbm : D ξm = (bm : ℂ) • ξm) (hbp' : D' ξp' = (bp' : ℂ) • ξp')
    (hbm' : D' ξm' = (bm' : ℂ) • ξm') (tp tm : ℂ) (htp : ‖tp‖ = 1) (htm : ‖tm‖ = 1)
    (hVp : V ξp = tp • ξp') (hVm : V ξm = tm • ξm') (hξp' : ‖ξp'‖ = 1) (hξm' : ‖ξm'‖ = 1)
    (p : ℕ) (A : K →L[ℂ] K) (A' : K' →L[ℂ] K') (v : K →L[ℂ] K') (dμ m n : ℝ)
    (hdm : RCLike.re ⟪ξm, A ξm⟫_ℂ - RCLike.re ⟪ξp, A ξp⟫_ℂ = m * dμ)
    (hdn : RCLike.re ⟪ξm', A' ξm'⟫_ℂ - RCLike.re ⟪ξp', A' ξp'⟫_ℂ = n * dμ) :
    |(RCLike.re ((⟪ξm', V ξm⟫_ℂ)⁻¹ * ⟪ξm', (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) ξm⟫_ℂ) -
        RCLike.re ((⟪ξp', V ξp⟫_ℂ)⁻¹ * ⟪ξp', (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) ξp⟫_ℂ)) -
      (n - m) * dμ| ≤
      ((1 + |bp|) ^ p + (1 + |bm|) ^ p) * ‖v‖ *
        ‖(D' ∘L V - V ∘L D) ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ := by
  have h := abs_mass_functional_response_sub_le D D' hD hD' V hV bp bm bp' bm' ξp ξm ξp' ξm' hbp
    hbm hbp' hbm' tp tm htp htm hVp hVm hξp' hξm' p A A' v
  rwa [show (RCLike.re ⟪ξm', A' ξm'⟫_ℂ - RCLike.re ⟪ξm, A ξm⟫_ℂ) -
      (RCLike.re ⟪ξp', A' ξp'⟫_ℂ - RCLike.re ⟪ξp, A ξp⟫_ℂ) = (n - m) * dμ by
    linear_combination hdn - hdm] at h

/-- If the isometry `V` intertwines `D` and a self-adjoint `D'`, the mass functional of the
deformation `A' V - V A + D' v - v D` at matched eigenvectors is exactly the change
`(a'₋ - a₋) - (a'₊ - a₊)` of the expectations.

`module: mass-functional.exact` -/
theorem mass_functional_response_of_exact {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (hD' : IsSelfAdjoint D') (V : K →L[ℂ] K') (hV : V† ∘L V = 1) (hE : D' ∘L V = V ∘L D)
    (bp bm : ℝ) (ξp ξm : K) (ξp' ξm' : K') (hbp : D ξp = (bp : ℂ) • ξp)
    (hbm : D ξm = (bm : ℂ) • ξm) (tp tm : ℂ) (htp : ‖tp‖ = 1) (htm : ‖tm‖ = 1)
    (hVp : V ξp = tp • ξp') (hVm : V ξm = tm • ξm') (hξp' : ‖ξp'‖ = 1) (hξm' : ‖ξm'‖ = 1)
    (A : K →L[ℂ] K) (A' : K' →L[ℂ] K') (v : K →L[ℂ] K') :
    RCLike.re ((⟪ξm', V ξm⟫_ℂ)⁻¹ * ⟪ξm', (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) ξm⟫_ℂ) -
        RCLike.re ((⟪ξp', V ξp⟫_ℂ)⁻¹ * ⟪ξp', (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) ξp⟫_ℂ) =
      ((RCLike.re ⟪ξm', A' ξm'⟫_ℂ - RCLike.re ⟪ξm, A ξm⟫_ℂ) -
        (RCLike.re ⟪ξp', A' ξp'⟫_ℂ - RCLike.re ⟪ξp, A ξp⟫_ℂ)) := by
  have heig {b : ℝ} {ξ : K} {ξ' : K'} {t : ℂ} (hb : D ξ = (b : ℂ) • ξ) (ht : ‖t‖ = 1)
      (hVξ : V ξ = t • ξ') : D' ξ' = (b : ℂ) • ξ' := by
    refine smul_right_injective K' (ne_zero_of_norm_eq_one ht) ?_
    simp only
    rw [← map_smul, ← hVξ, ← comp_apply, hE, comp_apply, hb, map_smul, hVξ, smul_comm]
  rw [re_response_eq D D' hD' V hV bm bm ξm ξm' hbm (heig hbm htm hVm) tm htm hVm hξm' A A' v,
    re_response_eq D D' hD' V hV bp bp ξp ξp' hbp (heig hbp htp hVp) tp htp hVp hξp' A A' v]
  ring

/-- For an isometry `V` with `V ξ₋ = t ξ'₋`, `|t| = 1`, `‖ξ'₋‖ = 1` and `ξ₋ ⟂ ξ₊`, the rank-one map
`X_r = r t |ξ'₋⟩⟨ξ₋|` satisfies `V† X_r - X_r† V = 0` and has mass functional `r`.

`module: mass-functional.prescribed` -/
theorem mass_functional_rankOne {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [FiniteDimensional ℂ K'] (V : K →L[ℂ] K') (hV : V† ∘L V = 1) (ξp ξm : K) (ξp' ξm' : K')
    (tm : ℂ) (htm : ‖tm‖ = 1) (hVm : V ξm = tm • ξm') (hξm' : ‖ξm'‖ = 1)
    (hort : ⟪ξm, ξp⟫_ℂ = 0) (r : ℝ) :
    V† ∘L (((r : ℂ) * tm) • InnerProductSpace.rankOne ℂ ξm' ξm) -
        (((r : ℂ) * tm) • InnerProductSpace.rankOne ℂ ξm' ξm)† ∘L V = 0 ∧
      RCLike.re ((⟪ξm', V ξm⟫_ℂ)⁻¹ *
          ⟪ξm', (((r : ℂ) * tm) • InnerProductSpace.rankOne ℂ ξm' ξm) ξm⟫_ℂ) -
        RCLike.re ((⟪ξp', V ξp⟫_ℂ)⁻¹ *
          ⟪ξp', (((r : ℂ) * tm) • InnerProductSpace.rankOne ℂ ξm' ξm) ξp⟫_ℂ) = r := by
  have hadj := adjoint_apply_matched V hV hVm htm
  have hξm := norm_matched V hV hVm htm hξm'
  have ht0 := ne_zero_of_norm_eq_one htm
  refine ⟨?_, ?_⟩
  · ext z
    simp only [sub_apply, comp_apply, smul_apply, map_smulₛₗ, InnerProductSpace.adjoint_rankOne,
      InnerProductSpace.rankOne_apply, hadj, ← adjoint_inner_left, inner_smul_left,
      zero_apply]
    rw [smul_smul, smul_smul, smul_smul, ← sub_smul]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, RingHom.id_apply]
    rw [smul_eq_zero]
    exact Or.inl (by ring)
  · simp only [smul_apply, InnerProductSpace.rankOne_apply, hort, zero_smul, smul_zero,
      inner_zero_right, mul_zero, map_zero, sub_zero, inner_self_eq_norm_sq_to_K, hξm,
      inner_matched V hVm hξm', inner_smul_right, hξm']
    simp only [RCLike.ofReal_one, one_pow, mul_one]
    rw [mul_comm (r : ℂ), ← mul_assoc, inv_mul_cancel₀ ht0, one_mul, RCLike.re_to_complex,
      Complex.ofReal_re]

end CftAnyons
