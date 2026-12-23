/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.PiLpOperatorBlocks
public import Mathlib.Algebra.Star.Subalgebra

/-!
# Approximating vectors by a self-adjoint element of a finite-dimensional operator algebra

Let `M` be a star subalgebra of the operators on a finite-dimensional space, and let `ω m`, `y m`
be finitely many vectors. If there are vectors `y' m` such that every contraction `T` of the
commutant satisfies `⟪y m, T (ω n)⟫ ≈ ⟪ω m, T (y n)⟫` and `⟪y m, T (y n)⟫ ≈ ⟪ω m, T (y' n)⟫`, then
one self-adjoint `x ∈ M` satisfies `x (ω m) ≈ y m`. The bound is explicit and does not depend on
the dimension.
-/

@[expose] public section

open scoped InnerProductSpace

namespace StarSubalgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A best approximation of `y` by `x ω` with `x` self-adjoint in `N`, by its normal equations. -/
private theorem exists_residual (N : StarSubalgebra ℂ (E →L[ℂ] E)) (ω y : E) :
    ∃ x ∈ N, IsSelfAdjoint x ∧ ‖y - x ω‖ ≤ ‖y‖ ∧
      ∀ a ∈ N, IsSelfAdjoint a → (⟪y - x ω, a ω⟫_ℂ).re = 0 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let R : Submodule ℝ E := ((selfAdjoint.submodule ℝ (E →L[ℂ] E)) ⊓
    N.toSubalgebra.toSubmodule.restrictScalars ℝ).map
      ((ContinuousLinearMap.apply ℂ E ω).toLinearMap.restrictScalars ℝ)
  obtain ⟨x, ⟨hxs, hxN⟩, hx⟩ := R.starProjection_apply_mem y
  change x ω = R.starProjection y at hx
  refine ⟨x, hxN, hxs, ?_, fun a ha has ↦ ?_⟩
  · rw [hx, ← R.starProjection_orthogonal_val]
    exact Rᗮ.norm_starProjection_apply_le y
  · rw [hx]
    exact R.starProjection_inner_eq_zero y (a ω) ⟨a, ⟨has, ha⟩, rfl⟩

/-- Steps ⟨2⟩3 to ⟨2⟩7 of `module: recoverable-commutant.main`: the normal equations give a
contraction `D` of the commutant with `D ω ≈ 0` and `D ζ ≈ ζ`, where `ζ` is the residual. -/
private theorem exists_commutant_block (N : StarSubalgebra ℂ (E →L[ℂ] E)) {ω y : E} {x : E →L[ℂ] E}
    (hxN : x ∈ N) (hxs : IsSelfAdjoint x)
    (horth : ∀ a ∈ N, IsSelfAdjoint a → (⟪y - x ω, a ω⟫_ℂ).re = 0) {δ : ℝ}
    (hδ : ∀ T ∈ Set.centralizer (N : Set (E →L[ℂ] E)), ‖T‖ ≤ 1 →
      ‖⟪y, T ω⟫_ℂ - ⟪ω, T y⟫_ℂ‖ ≤ δ) :
    ∃ D ∈ Set.centralizer (N : Set (E →L[ℂ] E)), ‖D‖ ≤ 1 ∧ (∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D w⟫_ℂ) ∧
      (∀ v, ‖D v‖ ^ 2 ≤ (⟪v, D v⟫_ℂ).re) ∧ ‖D ω‖ ^ 2 ≤ δ ∧
      ‖(y - x ω) - D (y - x ω)‖ ^ 2 ≤ δ := by
  set ζ := y - x ω with hζ
  -- the normal equations for all elements of the algebra
  have hall (a : E →L[ℂ] E) (ha : a ∈ N) : ⟪ζ, a ω⟫_ℂ + ⟪ω, a ζ⟫_ℂ = 0 := by
    have hsa {c : E →L[ℂ] E} (hc : c ∈ N) (hcs : IsSelfAdjoint c) :
        ⟪ζ, c ω⟫_ℂ + ⟪ω, c ζ⟫_ℂ = 0 := by
      have h1 : ⟪ω, c ζ⟫_ℂ = starRingEnd ℂ ⟪ζ, c ω⟫_ℂ := by
        rw [inner_conj_symm]
        exact (hcs.isSymmetric ω ζ).symm
      rw [h1, Complex.add_conj, horth c hc hcs]
      simp
    have h1 := hsa (c := a + star a) (add_mem ha (star_mem ha)) (IsSelfAdjoint.add_star_self a)
    have h2 := hsa (c := Complex.I • (a - star a))
      (N.smul_mem (sub_mem ha (star_mem ha)) _) (by
        rw [isSelfAdjoint_iff, star_smul, star_sub, star_star, ← neg_sub a, smul_neg]
        simp)
    simp only [add_apply, sub_apply, smul_apply, inner_add_right, inner_sub_right,
      inner_smul_right] at h1 h2
    have h3 : (⟪ζ, a ω⟫_ℂ + ⟪ω, a ζ⟫_ℂ) - (⟪ζ, star a ω⟫_ℂ + ⟪ω, star a ζ⟫_ℂ) = 0 :=
      (mul_eq_zero.mp (by linear_combination h2 : Complex.I * _ = 0)).resolve_left Complex.I_ne_zero
    linear_combination (h1 + h3) / 2
  -- the projection onto the orbit of `(ω, ζ)`
  let F := PiLp 2 (fun _ : Fin 2 ↦ E)
  let d := ContinuousLinearMap.piLpDiagonal (K := E) (Fin 2)
  let u : F := WithLp.toLp 2 ![ω, ζ]
  let u' : F := WithLp.toLp 2 ![ζ, ω]
  let L : Submodule ℂ F := N.toSubalgebra.toSubmodule.map
    ((ContinuousLinearMap.apply ℂ F u).toLinearMap ∘ₗ d.toAlgHom.toLinearMap)
  let p := L.starProjection
  have hmem (a : E →L[ℂ] E) (ha : a ∈ N) : d a u ∈ L := ⟨a, ha, rfl⟩
  have hinv (a : E →L[ℂ] E) (ha : a ∈ N) : ∀ v ∈ L, d a v ∈ L := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨a * c, N.mul_mem ha hc, ?_⟩
    change d (a * c) u = d a (d c u)
    rw [map_mul, mul_apply_eq_comp]
  have hpu : p u = u := by
    refine L.starProjection_eq_self_iff.mpr ?_
    simpa using hmem 1 (one_mem N)
  have hpu' : p u' = 0 := by
    refine L.starProjection_apply_eq_zero_iff.mpr ((L.mem_orthogonal' _).mpr ?_)
    rintro _ ⟨a, ha, rfl⟩
    change ⟪u', d a u⟫_ℂ = 0
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    exact hall a ha
  have hcomm (a : E →L[ℂ] E) (ha : a ∈ N) : d a * p = p * d a := by
    ext1 v
    refine (L.starProjection_commutes_of_invariant (d a) (hinv a ha) ?_ v).symm
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    exact hinv _ (star_mem ha)
  have hpsymm (v w : F) : ⟪p v, w⟫_ℂ = ⟪v, p w⟫_ℂ := L.inner_starProjection_left_eq_right v w
  have hp1 : ‖p‖ ≤ 1 := L.starProjection_norm_le
  let B := p.piLpBlock
  have hB (m n) : B m n ∈ Set.centralizer (N : Set (E →L[ℂ] E)) := fun a ha ↦
    p.piLpBlock_mul_comm (hcomm a ha) m n
  have hB1 (m n) : ‖B m n‖ ≤ 1 := (p.norm_piLpBlock_le m n).trans hp1
  have hBadj (m n) (v w : E) : ⟪B m n v, w⟫_ℂ = ⟪v, B n m w⟫_ℂ :=
    p.inner_piLpBlock_left hpsymm m n v w
  -- the diagonal blocks are compressions of a projection
  have hdiag (m : Fin 2) (v : E) : ‖p (PiLp.single 2 m v)‖ ^ 2 = (⟪v, B m m v⟫_ℂ).re := by
    have h : ⟪p (PiLp.single 2 m v), p (PiLp.single 2 m v)⟫_ℂ = ⟪v, B m m v⟫_ℂ := by
      rw [hpsymm, L.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem _),
        PiLp.inner_single_left]
      rfl
    rw [← h, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hle (m : Fin 2) (v : E) : ‖B m m v‖ ^ 2 ≤ (⟪v, B m m v⟫_ℂ).re := by
    rw [← hdiag]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ m) 2
  have hrow (v : F) (m : Fin 2) : p v m = B m 0 (v 0) + B m 1 (v 1) := by
    rw [p.apply_eq_sum_piLpBlock, Fin.sum_univ_two]
  -- step ⟨2⟩6
  have e1 : B 1 0 ω = ζ - B 1 1 ζ := by
    have := hrow u 1
    rw [hpu] at this
    exact eq_sub_of_add_eq this.symm
  have e2 : B 0 0 ζ = -B 0 1 ω := by
    have := hrow u' 0
    rw [hpu'] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have e3 : B 1 1 ω = -B 1 0 ζ := by
    have := hrow u' 1
    rw [hpu'] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  -- step ⟨2⟩7
  have hS : (⟪ζ, B 0 0 ζ⟫_ℂ).re + (⟪ζ, ζ - B 1 1 ζ⟫_ℂ).re ≤ δ := by
    let S := (2⁻¹ : ℂ) • (B 1 0 - B 0 1)
    have hSc : S ∈ Set.centralizer (N : Set (E →L[ℂ] E)) := fun a ha ↦ by
      simp only [S, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hB 1 0 a ha, hB 0 1 a ha]
    have hS1 : ‖S‖ ≤ 1 := by
      refine (norm_smul_le _ _).trans ?_
      have := (norm_sub_le (B 1 0) (B 0 1)).trans (add_le_add (hB1 1 0) (hB1 0 1))
      norm_num at this ⊢
      linarith
    have hSadj (v w : E) : ⟪S v, w⟫_ℂ = -⟪v, S w⟫_ℂ := by
      simp only [S, smul_apply, sub_apply, inner_smul_left, inner_smul_right, inner_sub_left,
        inner_sub_right, hBadj]
      simp only [map_inv₀, Complex.conj_ofNat]
      ring
    have hS2 : B 0 0 ζ + (ζ - B 1 1 ζ) = (2 : ℂ) • S ω := by
      rw [e2, ← e1]
      simp only [S, smul_apply, sub_apply, smul_smul]
      norm_num
      abel
    have hre (v w : E) (r : ℂ) (h : ⟪w, v⟫_ℂ = r) : ⟪v, w⟫_ℂ = starRingEnd ℂ r := by
      rw [← h, inner_conj_symm]
    have hx0 : (⟪x ω, S ω⟫_ℂ).re = 0 := by
      have h1 : ⟪S ω, x ω⟫_ℂ = -⟪x ω, S ω⟫_ℂ := by
        have hxS : S (x ω) = x (S ω) := congr($((hSc x hxN).symm) ω)
        rw [hSadj, hxS]
        exact congrArg _ (hxs.isSymmetric ω (S ω)).symm
      have h2 := congrArg Complex.re (hre _ _ _ h1)
      simp only [map_neg, Complex.neg_re, Complex.conj_re] at h2
      linarith
    have hy : 2 * (⟪y, S ω⟫_ℂ).re ≤ δ := by
      have h1 : ⟪ω, S y⟫_ℂ = -starRingEnd ℂ ⟪y, S ω⟫_ℂ := by
        rw [inner_conj_symm, hSadj, neg_neg]
      have h2 := hδ S hSc hS1
      rw [h1, sub_neg_eq_add, Complex.add_conj, Complex.norm_real] at h2
      exact (le_abs_self _).trans h2
    rw [← Complex.add_re, ← inner_add_right, hS2, inner_smul_right, hζ, inner_sub_left, mul_sub,
      Complex.sub_re]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hx0]
    linarith
  -- the block of the complementary projection
  have hcompl (v : E) : ‖v - B 1 1 v‖ ^ 2 ≤ (⟪v, v - B 1 1 v⟫_ℂ).re := by
    have h1 := hle 1 v
    have h2 : (⟪B 1 1 v, v⟫_ℂ).re = (⟪v, B 1 1 v⟫_ℂ).re := by rw [hBadj]
    have h3 := @norm_sub_sq ℂ _ _ _ _ v (B 1 1 v)
    have h4 := @inner_self_eq_norm_sq ℂ _ _ _ _ v
    simp only [RCLike.re_eq_complex_re] at h3 h4
    rw [inner_sub_right, Complex.sub_re]
    linarith
  have hA0 : 0 ≤ (⟪ζ, B 0 0 ζ⟫_ℂ).re := (sq_nonneg _).trans (hle 0 ζ)
  have hD0 : 0 ≤ (⟪ζ, ζ - B 1 1 ζ⟫_ℂ).re := (sq_nonneg _).trans (hcompl ζ)
  refine ⟨B 1 1, hB 1 1, hB1 1 1, hBadj 1 1, hle 1, (hle 1 ω).trans ?_, (hcompl ζ).trans ?_⟩
  · have h : ⟪ω, B 1 1 ω⟫_ℂ = ⟪B 0 0 ζ, ζ⟫_ℂ := by
      rw [e3, e2, inner_neg_right, inner_neg_left, hBadj]
    rw [h, hBadj]
    linarith
  · linarith

/-- Let `N` be a star subalgebra of the operators on a finite-dimensional space. There is a
self-adjoint `x ∈ N`, a best approximation of `y` by the vectors `x ω`, whose error is bounded by
the failure `δ` of the matrix elements of contractions in the commutant to be symmetric between `ω`,
`y` and a further vector `y'`. The operator `x` depends neither on `y'` nor on `δ`. -/
theorem exists_isSelfAdjoint_norm_sub_sq_le (N : StarSubalgebra ℂ (E →L[ℂ] E)) (ω y : E) :
    ∃ x ∈ N, IsSelfAdjoint x ∧ ∀ (y' : E) (δ : ℝ),
      (∀ T ∈ Set.centralizer (N : Set (E →L[ℂ] E)), ‖T‖ ≤ 1 →
        ‖⟪y, T ω⟫_ℂ - ⟪ω, T y⟫_ℂ‖ ≤ δ ∧ ‖⟪y, T y⟫_ℂ - ⟪ω, T y'⟫_ℂ‖ ≤ δ) →
      ‖y - x ω‖ ^ 2 ≤ ‖y‖ * (√δ + √(√δ * ‖y'‖ + δ)) := by
  obtain ⟨x, hxN, hxs, hle, horth⟩ := N.exists_residual ω y
  refine ⟨x, hxN, hxs, fun y' δ h ↦ ?_⟩
  obtain ⟨D, hD, hD1, hDs, hDle, hω, hζ⟩ :=
    N.exists_commutant_block hxN hxs horth fun T hT hT1 ↦ (h T hT hT1).1
  set ζ := y - x ω with hζdef
  have hω' : ‖D ω‖ ≤ √δ := Real.le_sqrt_of_sq_le hω
  have hζ' : ‖ζ - D ζ‖ ≤ √δ := Real.le_sqrt_of_sq_le hζ
  have hy : ‖D y‖ ≤ √(√δ * ‖y'‖ + δ) := by
    refine Real.le_sqrt_of_sq_le ((hDle y).trans ((Complex.re_le_norm _).trans ?_))
    have h1 : ‖⟪ω, D y'⟫_ℂ‖ ≤ √δ * ‖y'‖ := by
      rw [← hDs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hω' (norm_nonneg _))
    linarith [norm_sub_norm_le ⟪y, D y⟫_ℂ ⟪ω, D y'⟫_ℂ, (h D hD hD1).2]
  have h2 : ‖ζ‖ ^ 2 = (⟪ζ, D y⟫_ℂ + ⟪ζ - D ζ, y⟫_ℂ).re := by
    have h3 : ⟪ζ, D y⟫_ℂ + ⟪ζ - D ζ, y⟫_ℂ = ⟪ζ, ζ⟫_ℂ + ⟪ζ, x ω⟫_ℂ := by
      rw [inner_sub_left ζ (D ζ) y, hDs, ← inner_add_right, add_sub_cancel, hζdef,
        sub_add_cancel]
    rw [h3, Complex.add_re, horth x hxN hxs, add_zero]
    exact (@inner_self_eq_norm_sq ℂ _ _ _ _ ζ).symm
  rw [h2]
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have h4 := (norm_inner_le_norm (𝕜 := ℂ) ζ (D y)).trans
    (mul_le_mul hle hy (norm_nonneg _) (norm_nonneg _))
  have h5 := (norm_inner_le_norm (𝕜 := ℂ) (ζ - D ζ) y).trans
    (mul_le_mul_of_nonneg_right hζ' (norm_nonneg _))
  linarith

variable {κ : Type*} [Fintype κ]

/-- The estimate `StarSubalgebra.exists_isSelfAdjoint_norm_sub_sq_le` for finitely many vectors and
one operator: it is the case of the diagonal action of `M` on a finite Hilbert sum. -/
theorem exists_isSelfAdjoint_sum_norm_sub_sq_le (M : StarSubalgebra ℂ (E →L[ℂ] E)) (ω y : κ → E) :
    ∃ x ∈ M, IsSelfAdjoint x ∧ ∀ (y' : κ → E) (δ : ℝ),
      (∀ T ∈ Set.centralizer (M : Set (E →L[ℂ] E)), ‖T‖ ≤ 1 → ∀ m n,
        ‖⟪y m, T (ω n)⟫_ℂ - ⟪ω m, T (y n)⟫_ℂ‖ ≤ δ ∧
          ‖⟪y m, T (y n)⟫_ℂ - ⟪ω m, T (y' n)⟫_ℂ‖ ≤ δ) →
      ∑ m, ‖y m - x (ω m)‖ ^ 2 ≤ √(∑ m, ‖y m‖ ^ 2) * (√(Fintype.card κ ^ 2 * δ) +
        √(√(Fintype.card κ ^ 2 * δ) * √(∑ m, ‖y' m‖ ^ 2) + Fintype.card κ ^ 2 * δ)) := by
  classical
  let d := ContinuousLinearMap.piLpDiagonal (K := E) κ
  let v (z : κ → E) : PiLp 2 (fun _ : κ ↦ E) := WithLp.toLp 2 z
  have hv (z : κ → E) : ‖v z‖ = √(∑ m, ‖z m‖ ^ 2) := PiLp.norm_eq_of_L2 _
  obtain ⟨_, ⟨a, ha, rfl⟩, hs, h⟩ := (M.map d).exists_isSelfAdjoint_norm_sub_sq_le (v ω) (v y)
  change IsSelfAdjoint (d a) at hs
  have hda : d ((2⁻¹ : ℂ) • (a + star a)) = d a := by
    rw [map_smul, map_add, map_star, hs.star_eq, ← two_smul ℂ, smul_smul]
    norm_num
  refine ⟨(2⁻¹ : ℂ) • (a + star a), M.smul_mem (add_mem ha (star_mem ha)) _, ?_, fun y' δ hδ ↦ ?_⟩
  · rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm]
    simp
  · have key := h (v y') (Fintype.card κ ^ 2 * δ) fun T hT hT1 ↦ ?_
    · change ‖v y - d a (v ω)‖ ^ 2 ≤ _ at key
      rw [← hda, PiLp.norm_sq_eq_of_L2, hv, hv] at key
      exact key
    · have hTc (m n) : T.piLpBlock m n ∈ Set.centralizer (M : Set (E →L[ℂ] E)) := fun a ha ↦
        T.piLpBlock_mul_comm (hT (d a) ⟨a, ha, rfl⟩) m n
      have hb (m n) := hδ _ (hTc m n) ((T.norm_piLpBlock_le m n).trans hT1) m n
      have hsum (f : κ → κ → ℂ) (hf : ∀ m n, ‖f m n‖ ≤ δ) :
          ‖∑ m, ∑ n, f m n‖ ≤ Fintype.card κ ^ 2 * δ := by
        refine (norm_sum_le_of_le _ fun m _ ↦ norm_sum_le_of_le _ fun n _ ↦ hf m n).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      simp only [T.inner_apply_eq_sum_piLpBlock, ← Finset.sum_sub_distrib]
      exact ⟨hsum _ fun m n ↦ (hb m n).1, hsum _ fun m n ↦ (hb m n).2⟩

end StarSubalgebra
