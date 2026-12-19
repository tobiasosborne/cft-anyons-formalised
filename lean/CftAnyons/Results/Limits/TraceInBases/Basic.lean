/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Testing sums, projections and rank-one operators for traces in bases

Helpers for the module `trace-in-bases`: testing sums over an arbitrary finite
index type, absolute convergence of the diagonal of an operator of finite
extended trace norm in a Hilbert basis, the finite orthogonal projection
formula, and the diagonal sum of a finite sum of rank-one operators.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace ComplexOrder
open Filter

namespace CftAnyons

variable {H K H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Each testing sum over an arbitrary finite index type is at most the
extended trace norm. -/
theorem extendedTraceNorm_testSum_le_fintype {ι : Type*} [Fintype ι] (T : H →L[ℂ] K)
    {e : ι → H} {f : ι → K} (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) :
    ∑ i, ‖⟪f i, T (e i)⟫_ℂ‖ₑ ≤ extendedTraceNorm T := by
  classical
  set φ := (Fintype.equivFin ι).symm with hφ
  have hsum : (∑ i, ‖⟪f i, T (e i)⟫_ℂ‖ₑ) =
      ∑ j, ‖⟪(f ∘ φ) j, T ((e ∘ φ) j)⟫_ℂ‖ₑ :=
    (Equiv.sum_comp φ (fun i ↦ ‖⟪f i, T (e i)⟫_ℂ‖ₑ)).symm
  rw [hsum]
  exact extendedTraceNorm_testSum_le T (he.comp φ φ.injective) (hf.comp φ φ.injective)

/-- The sum of the enorms of the diagonal entries of `T` in a Hilbert basis
is at most the extended trace norm of `T`. -/
theorem tsum_eNorm_inner_le {κ : Type*} (T : H →L[ℂ] H) (b : HilbertBasis κ ℂ H) :
    ∑' n, ‖⟪b n, T (b n)⟫_ℂ‖ₑ ≤ extendedTraceNorm T := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← Finset.sum_coe_sort F (fun n ↦ ‖⟪b n, T (b n)⟫_ℂ‖ₑ)]
  have hon : Orthonormal ℂ (fun i : F ↦ b i) :=
    b.orthonormal.comp ((↑) : F → κ) Subtype.val_injective
  exact extendedTraceNorm_testSum_le_fintype T hon hon

/-- If `T` has finite extended trace norm, its diagonal in a Hilbert basis is
summable, and the sum is bounded by the extended trace norm. -/
theorem summable_inner_hilbertBasis {κ : Type*} (T : H →L[ℂ] H)
    (hT : extendedTraceNorm T ≠ ⊤) (b : HilbertBasis κ ℂ H) :
    Summable (fun n ↦ ⟪b n, T (b n)⟫_ℂ) ∧
      ‖∑' n, ⟪b n, T (b n)⟫_ℂ‖ₑ ≤ extendedTraceNorm T ∧
      ‖∑' n, ⟪b n, T (b n)⟫_ℂ‖ ≤ (extendedTraceNorm T).toReal := by
  have hle := tsum_eNorm_inner_le T b
  have hne : ∑' n, ‖⟪b n, T (b n)⟫_ℂ‖ₑ ≠ ⊤ := ne_top_of_le_ne_top hT hle
  have hbound : ‖∑' n, ⟪b n, T (b n)⟫_ℂ‖ₑ ≤ extendedTraceNorm T :=
    eNorm_tsum_le_tsum_eNorm.trans hle
  refine ⟨Summable.of_eNorm hne, hbound, ?_⟩
  rw [eNorm_eq_ofReal_norm] at hbound
  exact (ENNReal.ofReal_le_iff_le_toReal hT).mp hbound

/-- For a positive operator, the quadratic form takes nonnegative real values
and its norm is its real part. -/
theorem norm_inner_self_of_nonneg (X : H →L[ℂ] H) (hX : 0 ≤ X) (x : H) :
    ‖⟪x, X x⟫_ℂ‖ = (⟪x, X x⟫_ℂ).re ∧ 0 ≤ (⟪x, X x⟫_ℂ).re ∧ (⟪x, X x⟫_ℂ).im = 0 := by
  have hpos : X.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hX
  have hz : 0 ≤ ⟪x, X x⟫_ℂ := hpos.inner_nonneg_right x
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hz
  have hzc : ⟪x, X x⟫_ℂ = ((⟪x, X x⟫_ℂ).re : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      exact him.symm
  refine ⟨?_, hre, him.symm⟩
  nth_rewrite 1 [hzc]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

/-- The orthogonal projection onto the span of a finite orthonormal family
is the sum of the rank-one projections onto its members. -/
theorem starProjection_span_range_eq_sum [CompleteSpace H] {ι : Type*} [Fintype ι]
    {v : ι → H} [CompleteSpace (Submodule.span ℂ (Set.range v))]
    (hv : Orthonormal ℂ v) (x : H) :
    (Submodule.span ℂ (Set.range v)).starProjection x =
      ∑ i, ⟪v i, x⟫_ℂ • v i := by
  classical
  set E : Submodule ℂ H := Submodule.span ℂ (Set.range v) with hE
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · refine sum_mem fun i _ ↦ E.smul_mem _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩
  · rw [Submodule.mem_orthogonal]
    intro w hw
    have key : ∀ i : ι, ⟪v i, x - ∑ j, ⟪v j, x⟫_ℂ • v j⟫_ℂ = 0 := by
      intro i
      rw [inner_sub_right, inner_sum]
      have hterm : (∑ j, ⟪v i, ⟪v j, x⟫_ℂ • v j⟫_ℂ) = ⟪v i, x⟫_ℂ := by
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_right, (orthonormal_iff_ite.mp hv i i)]
          simp
        · intro j _ hji
          rw [inner_smul_right, (orthonormal_iff_ite.mp hv i j)]
          simp [show ¬(i = j) from fun h ↦ hji h.symm]
        · simp
      rw [hterm, sub_self]
    induction hw using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact key i
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul a y _ hy => rw [inner_smul_left, hy, mul_zero]

/-- A finite orthonormal family is an orthonormal basis of its span. -/
theorem exists_orthonormalBasis_span_range {ι : Type*} [Fintype ι] {v : ι → H}
    (hv : Orthonormal ℂ v) :
    ∃ bF : OrthonormalBasis ι ℂ (Submodule.span ℂ (Set.range v)),
      ∀ i, ((bF i : Submodule.span ℂ (Set.range v)) : H) = v i := by
  classical
  set E : Submodule ℂ H := Submodule.span ℂ (Set.range v) with hE
  set vF : ι → E := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ with hvF
  have hon : Orthonormal ℂ vF := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [E.coe_inner]
    exact orthonormal_iff_ite.mp hv i j
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range vF) := by
    intro y _
    have key : ∀ x (hx : x ∈ E), (⟨x, hx⟩ : E) ∈ Submodule.span ℂ (Set.range vF) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          exact Submodule.subset_span ⟨i, Subtype.ext rfl⟩
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul a y _ hy => exact (Submodule.span ℂ (Set.range vF)).smul_mem a hy
    exact key y y.2
  exact ⟨OrthonormalBasis.mk hon hsp, fun i ↦ by
    have h := congrFun (OrthonormalBasis.coe_mk hon hsp) i
    rw [h]⟩

/-- The composition of the inclusion of a complete submodule with its
adjoint is the orthogonal (star) projection onto the submodule. -/
theorem subtype_comp_adjoint_eq_starProjection [CompleteSpace H] (E : Submodule ℂ H)
    [CompleteSpace E] :
    E.subtypeₗᵢ.toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint E.subtypeₗᵢ.toContinuousLinearMap =
      E.starProjection := by
  have hcoe : E.subtypeₗᵢ.toContinuousLinearMap = E.subtypeL := by
    ext x
    rfl
  rw [hcoe, Submodule.adjoint_subtypeL]
  rfl

/-- A finite sum of summable families of complex numbers is summable, with
the expected sum. -/
theorem hasSum_sum_fintype {κ ι : Type*} [Fintype κ] {f : κ → ι → ℂ}
    (hf : ∀ k, Summable (f k)) :
    Summable (fun i ↦ ∑ k, f k i) ∧ ∑' i, (∑ k, f k i) = ∑ k, ∑' i, f k i := by
  classical
  suffices h : ∀ s : Finset κ, HasSum (fun i ↦ ∑ k ∈ s, f k i) (∑ k ∈ s, ∑' i, f k i) by
    have := h Finset.univ
    exact ⟨this.summable, this.tsum_eq⟩
  intro s
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact hasSum_zero
  | insert a s ha ih =>
      have hfun : (fun i ↦ ∑ k ∈ insert a s, f k i) = fun i ↦ f a i + ∑ k ∈ s, f k i := by
        funext i
        rw [Finset.sum_insert ha]
      rw [hfun, Finset.sum_insert ha]
      exact (hf a).hasSum.add ih

/-- The diagonal sum of `V θ_{u,w} V†` in any Hilbert basis is `⟪w, u⟫`,
for every isometry `V`. -/
theorem hasSum_inner_isometry_rankOne [CompleteSpace H] [CompleteSpace H'] {κ' : Type*}
    (V : H →ₗᵢ[ℂ] H') (b' : HilbertBasis κ' ℂ H') (u w : H) :
    HasSum (fun m ↦ ⟪b' m, (V.toContinuousLinearMap ∘L InnerProductSpace.rankOne ℂ u w ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' m)⟫_ℂ) ⟪w, u⟫_ℂ := by
  have hterm : ∀ m, ⟪b' m, (V.toContinuousLinearMap ∘L InnerProductSpace.rankOne ℂ u w ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' m)⟫_ℂ =
      ⟪V w, b' m⟫_ℂ * ⟪b' m, V u⟫_ℂ := by
    intro m
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply]
    rw [map_smul, inner_smul_right]
    congr 1
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hparseval := b'.hasSum_inner_mul_inner (V w) (V u)
  rw [LinearIsometry.inner_map_map] at hparseval
  exact hparseval.congr_fun hterm

/-- The diagonal sum of a conjugated finite sum of rank-one operators. -/
theorem summable_inner_isometry_sum_rankOne [CompleteSpace H] [CompleteSpace H']
    {κ' ι : Type*} [Fintype ι] (V : H →ₗᵢ[ℂ] H') (b' : HilbertBasis κ' ℂ H')
    (u w : ι → H) :
    Summable (fun m ↦ ⟪b' m, (V.toContinuousLinearMap ∘L
        (∑ j, InnerProductSpace.rankOne ℂ (u j) (w j)) ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' m)⟫_ℂ) ∧
      ∑' m, ⟪b' m, (V.toContinuousLinearMap ∘L
        (∑ j, InnerProductSpace.rankOne ℂ (u j) (w j)) ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' m)⟫_ℂ =
        ∑ j, ⟪w j, u j⟫_ℂ := by
  classical
  have hterm : ∀ m, ⟪b' m, (V.toContinuousLinearMap ∘L
        (∑ j, InnerProductSpace.rankOne ℂ (u j) (w j)) ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' m)⟫_ℂ =
      ∑ j, ⟪b' m, (V.toContinuousLinearMap ∘L InnerProductSpace.rankOne ℂ (u j) (w j) ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' m)⟫_ℂ := by
    intro m
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum, inner_sum]
  have hsum := hasSum_sum_fintype
    (f := fun j m ↦ ⟪b' m, (V.toContinuousLinearMap ∘L
      InnerProductSpace.rankOne ℂ (u j) (w j) ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' m)⟫_ℂ)
    (fun j ↦ (hasSum_inner_isometry_rankOne V b' (u j) (w j)).summable)
  have htsumj : ∀ j, ∑' m, ⟪b' m, (V.toContinuousLinearMap ∘L
        InnerProductSpace.rankOne ℂ (u j) (w j) ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap) (b' m)⟫_ℂ =
      ⟪w j, u j⟫_ℂ :=
    fun j ↦ (hasSum_inner_isometry_rankOne V b' (u j) (w j)).tsum_eq
  constructor
  · exact hsum.1.congr (fun m ↦ (hterm m).symm)
  · rw [tsum_congr hterm, hsum.2]
    exact Finset.sum_congr rfl fun j _ ↦ htsumj j

end CftAnyons
