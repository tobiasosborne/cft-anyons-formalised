/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SpectralSubspace

/-!
# Spectral subspaces of a self-adjoint operator and the dimension of a gapped low band

Let `T` be a self-adjoint operator on a finite-dimensional complex inner product space. Its
quadratic form is at most `c` on the spectral subspace `spectralSubspaceLE T c` and larger than `c`
on the orthogonal complement. If the form is at most `a` on a subspace `W` and at least `b > a` on
`Wᗮ`, then the spectral subspace has the dimension of `W` and is the same for all levels in
`[a, b)`.

## Main results

* `CftAnyons.commute_starProjection_spectralSubspaceLE`
* `CftAnyons.re_inner_le_of_mem_spectralSubspaceLE`
* `CftAnyons.lt_re_inner_of_mem_orthogonal_spectralSubspaceLE`
* `CftAnyons.norm_apply_le_of_mem_spectralSubspaceLE`
* `CftAnyons.finrank_spectralSubspaceLE_of_gap`
* `CftAnyons.le_re_inner_of_gap`
-/

public section

open Module
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

attribute [local instance] FiniteDimensional.completeSpace_complex

section Coordinates

variable {T : H →L[ℂ] H} (hT : (T : H →ₗ[ℂ] H).IsSymmetric)
include hT

/-- `T` acts diagonally in an orthonormal basis of eigenvectors. -/
private theorem repr_apply (x : H) (i) : (hT.eigenvectorBasis rfl).repr (T x) i =
    hT.eigenvalues rfl i * (hT.eigenvectorBasis rfl).repr x i :=
  hT.eigenvectorBasis_apply_self_apply rfl x i

/-- Parseval's identity in an orthonormal basis of eigenvectors. -/
private theorem norm_sq_eq_sum (x : H) :
    ‖x‖ ^ 2 = ∑ i, ‖(hT.eigenvectorBasis rfl).repr x i‖ ^ 2 := by
  rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]

/-- The norm of `T x` in an orthonormal basis of eigenvectors. -/
private theorem norm_apply_sq_eq_sum (x : H) :
    ‖T x‖ ^ 2 = ∑ i, hT.eigenvalues rfl i ^ 2 * ‖(hT.eigenvectorBasis rfl).repr x i‖ ^ 2 := by
  rw [norm_sq_eq_sum hT]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [repr_apply hT, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The quadratic form of `T` in an orthonormal basis of eigenvectors. -/
private theorem re_inner_eq_sum (x : H) :
    RCLike.re ⟪x, T x⟫_ℂ =
      ∑ i, hT.eigenvalues rfl i * ‖(hT.eigenvectorBasis rfl).repr x i‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis rfl).repr.inner_map_map, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [repr_apply hT, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
  exact_mod_cast RCLike.re_ofReal_mul _ _

end Coordinates

/-- A self-adjoint operator commutes with its spectral projections below a level.
`module: spectral-gap.commute` -/
theorem commute_starProjection_spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (c : ℝ) :
    Commute T (spectralSubspaceLE T c).starProjection := by
  have hT' := hT.isSymmetric
  ext x
  have h := (spectralSubspaceLE T c).starProjection_apply_mem x
  have h' := (spectralSubspaceLE T c).sub_starProjection_mem_orthogonal x
  refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · rw [mem_spectralSubspaceLE_iff hT' rfl] at h ⊢
    intro i hi
    rw [mul_apply_eq_comp, repr_apply hT', h i hi, mul_zero]
  · rw [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, ← map_sub]
    rw [mem_orthogonal_spectralSubspaceLE_iff hT' rfl] at h' ⊢
    intro i hi
    rw [repr_apply hT', h' i hi, mul_zero]

/-- The quadratic form of a self-adjoint operator is at most `c` on the spectral subspace below `c`.
`module: spectral-gap.form_le` -/
theorem re_inner_le_of_mem_spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (c : ℝ) :
    ∀ x ∈ spectralSubspaceLE T c, RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2 := by
  intro x hx
  have hT' := hT.isSymmetric
  rw [re_inner_eq_sum hT', norm_sq_eq_sum hT', Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases lt_or_ge c (hT'.eigenvalues rfl i) with hi | hi
  · simp [(mem_spectralSubspaceLE_iff hT' rfl).1 hx i hi]
  · gcongr

/-- The quadratic form of a self-adjoint operator is larger than `c` on the orthogonal complement of
the spectral subspace below `c`. `module: spectral-gap.form_gt` -/
theorem lt_re_inner_of_mem_orthogonal_spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (c : ℝ) : ∀ x ∈ (spectralSubspaceLE T c)ᗮ, x ≠ 0 → c * ‖x‖ ^ 2 < RCLike.re ⟪x, T x⟫_ℂ := by
  intro x hx hx0
  have hT' := hT.isSymmetric
  have hmem := (mem_orthogonal_spectralSubspaceLE_iff hT' rfl).1 hx
  rw [re_inner_eq_sum hT', norm_sq_eq_sum hT', Finset.mul_sum]
  obtain ⟨k, hk⟩ : ∃ k, (hT'.eigenvectorBasis rfl).repr x k ≠ 0 := by
    by_contra! h
    exact hx0 <| (hT'.eigenvectorBasis rfl).repr.map_eq_zero_iff.1 (PiLp.ext h)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · rcases lt_or_ge c (hT'.eigenvalues rfl i) with hi | hi
    · gcongr
    · simp [hmem i hi]
  · have hc : c < hT'.eigenvalues rfl k := lt_of_not_ge fun hc ↦ hk (hmem k hc)
    gcongr

/-- If the quadratic form of a self-adjoint operator `T` is at least `a`, then `T` is bounded by
`max |a| |c|` on the spectral subspace below `c`. The relation `a ≤ c` is not needed, because the
spectral subspace is trivial for `c < a`. `module: spectral-gap.norm_le` -/
theorem norm_apply_le_of_mem_spectralSubspaceLE (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a c : ℝ)
    (hlow : ∀ y, a * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, T y⟫_ℂ) :
    (∀ x ∈ spectralSubspaceLE T c, ‖T x‖ ≤ max |a| |c| * ‖x‖) ∧
      ‖T ∘L (spectralSubspaceLE T c).starProjection‖ ≤ max |a| |c| := by
  have hT' := hT.isSymmetric
  have hm : 0 ≤ max |a| |c| := (abs_nonneg a).trans (le_max_left _ _)
  have hev (i) : a ≤ hT'.eigenvalues rfl i := by
    have h := hlow (hT'.eigenvectorBasis rfl i)
    rw [re_inner_eq_sum hT'] at h
    simpa [PiLp.single_apply, apply_ite norm, ite_pow] using h
  have key (x) (hx : x ∈ spectralSubspaceLE T c) : ‖T x‖ ≤ max |a| |c| * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_apply_sq_eq_sum hT', norm_sq_eq_sum hT', Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases lt_or_ge c (hT'.eigenvalues rfl i) with hi | hi
    · simp [(mem_spectralSubspaceLE_iff hT' rfl).1 hx i hi]
    · gcongr ?_ * _
      exact sq_le_sq.2 ((abs_le_max_abs_abs (hev i) hi).trans (le_abs_self _))
  refine ⟨key, ContinuousLinearMap.opNorm_le_bound _ hm fun x ↦ ?_⟩
  refine (key _ (Submodule.starProjection_apply_mem _ x)).trans ?_
  gcongr
  exact Submodule.norm_starProjection_apply_le _ x

section Gap

variable (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (W : Submodule ℂ H) (a b : ℝ) (hab : a < b)
  (hW : ∀ x ∈ W, RCLike.re ⟪x, T x⟫_ℂ ≤ a * ‖x‖ ^ 2)
  (hW' : ∀ x ∈ Wᗮ, b * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ)
include hT hab hW hW'

/-- If the quadratic form of a self-adjoint operator `T` is at most `a` on a subspace `W` and at
least `b > a` on `Wᗮ`, then the spectral subspace below `c` is the same for all `c ∈ [a, b)` and has
the dimension of `W`. `module: spectral-gap.count` -/
theorem finrank_spectralSubspaceLE_of_gap :
    ∀ c, a ≤ c → c < b → spectralSubspaceLE T c = spectralSubspaceLE T a ∧
      finrank ℂ (spectralSubspaceLE T c) = finrank ℂ W := by
  have key (c : ℝ) (hac : a ≤ c) (hcb : c < b) :
      finrank ℂ (spectralSubspaceLE T c) = finrank ℂ W := by
    have h₁ : Disjoint W (spectralSubspaceLE T c)ᗮ := by
      refine Submodule.disjoint_def.2 fun x hx hx' ↦ by_contra fun h0 ↦ ?_
      have h := lt_re_inner_of_mem_orthogonal_spectralSubspaceLE T hT c x hx' h0
      have := hW x hx
      have := mul_le_mul_of_nonneg_right hac (sq_nonneg ‖x‖)
      linarith
    have h₂ : Disjoint Wᗮ (spectralSubspaceLE T c) := by
      refine Submodule.disjoint_def.2 fun x hx hx' ↦ by_contra fun h0 ↦ ?_
      have h := (hW' x hx).trans (re_inner_le_of_mem_spectralSubspaceLE T hT c x hx')
      have := mul_lt_mul_of_pos_right hcb (pow_pos (norm_pos_iff.2 h0) 2)
      linarith
    have := Submodule.finrank_add_finrank_le_of_disjoint h₁
    have := Submodule.finrank_add_finrank_le_of_disjoint h₂
    have := (spectralSubspaceLE T c).finrank_add_finrank_orthogonal
    have := W.finrank_add_finrank_orthogonal
    lia
  intro c hac hcb
  refine ⟨(Submodule.eq_of_le_of_finrank_eq (spectralSubspaceLE_mono T hac) ?_).symm, key c hac hcb⟩
  rw [key c hac hcb, key a le_rfl hab]

/-- If the quadratic form of a self-adjoint operator `T` is at most `a` on a subspace `W` and at
least `b > a` on `Wᗮ`, then it is at least `b` on the orthogonal complement of the spectral subspace
below any `c ∈ [a, b)`. `module: spectral-gap.form_ge` -/
theorem le_re_inner_of_gap :
    ∀ c, a ≤ c → c < b → ∀ x ∈ (spectralSubspaceLE T c)ᗮ,
      b * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  intro c hac hcb x hx
  have hT' := hT.isSymmetric
  have gap := finrank_spectralSubspaceLE_of_gap T hT W a b hab hW hW'
  rw [re_inner_eq_sum hT', norm_sq_eq_sum hT', Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases lt_or_ge c (hT'.eigenvalues rfl i) with hi | hi
  · gcongr
    refine le_of_not_gt fun hib ↦ hi.not_ge ?_
    rw [← eigenvectorBasis_mem_spectralSubspaceLE_iff hT' rfl, (gap c hac hcb).1,
      ← (gap _ (hac.trans hi.le) hib).1, eigenvectorBasis_mem_spectralSubspaceLE_iff]
  · simp [(mem_orthogonal_spectralSubspaceLE_iff hT' rfl).1 hx i hi]

end Gap

end CftAnyons
