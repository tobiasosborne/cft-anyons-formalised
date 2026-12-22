/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.HilbertBasisEmbedding
import CftAnyons.ForMathlib.StrongConvergenceSpan

/-!
# Countably many isometries with orthogonal ranges

A separable Hilbert space of infinite dimension has a Hilbert basis indexed by `ℕ`, and it is the
orthogonal sum of the ranges of countably many isometries of the space into itself.
-/

@[expose] public section

open Filter TopologicalSpace
open scoped InnerProductSpace Topology

/-- An orthonormal family in a separable inner product space is countable. -/
theorem Orthonormal.countable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [SeparableSpace E] {v : ι → E} (hv : Orthonormal 𝕜 v) :
    Countable ι := by
  have hd : (Set.univ : Set ι).PairwiseDisjoint fun i ↦ Metric.ball (v i) (1 / 2) := by
    refine fun i _ j _ hij ↦ Metric.ball_disjoint_ball ?_
    have h := norm_sub_sq (𝕜 := 𝕜) (v i) (v j)
    rw [hv.1, hv.1, hv.2 hij, map_zero] at h
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v i - v j)]
  exact Set.countable_univ_iff.mp (hd.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
    fun i _ ↦ Metric.nonempty_ball.mpr (by norm_num))

/-- A separable Hilbert space of infinite dimension has a Hilbert basis indexed by `ℕ`. -/
theorem exists_hilbertBasis_nat (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [SeparableSpace E] (hE : ¬FiniteDimensional 𝕜 E) :
    Nonempty (HilbertBasis ℕ 𝕜 E) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  have := b.orthonormal.countable
  have : Infinite w := by
    refine not_finite_iff_infinite.mp fun _ ↦ hE ?_
    have := Fintype.ofFinite w
    exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨f⟩ : Nonempty (ℕ ≃ w) := ⟨(nonempty_denumerable w).some.eqv.symm⟩
  refine ⟨HilbertBasis.mk (b.orthonormal.comp f f.injective) ?_⟩
  rw [f.surjective.range_comp b, b.dense_span]

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The projections onto the ranges of isometries with orthogonal ranges sum strongly to the
identity if they do so on a set with dense span. -/
theorem hasSum_mul_star_apply_of_dense_span {ι : Type*} [DecidableEq ι] {s : ι → E →L[ℂ] E}
    (hs : ∀ i j, star (s i) * s j = if i = j then 1 else 0) {D : Set E}
    (hD : Dense (Submodule.span ℂ D : Set E))
    (h : ∀ x ∈ D, HasSum (fun i ↦ s i (star (s i) x)) x) (x : E) :
    HasSum (fun i ↦ s i (star (s i) x)) x := by
  let P (t : Finset ι) : E →L[ℂ] E := ∑ i ∈ t, s i * star (s i)
  have hP (t : Finset ι) : IsStarProjection (P t) := by
    refine ⟨?_, isSelfAdjoint_sum t fun i _ ↦ .mul_star_self (s i)⟩
    have h (i j : ι) : s i * star (s i) * (s j * star (s j)) =
        if i = j then s i * star (s i) else 0 := by
      rw [mul_assoc, ← mul_assoc (star (s i)), hs]
      split_ifs with e
      · rw [one_mul, e]
      · rw [zero_mul, mul_zero]
    rw [IsIdempotentElem, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [h, Finset.sum_ite_eq, hi, ite_true]
  have hPa (t : Finset ι) (y : E) : P t y = ∑ i ∈ t, s i (star (s i) y) := by
    simp [P, sum_apply]
  simp only [HasSum, SummationFilter.unconditional_filter] at h ⊢
  have := tendsto_apply_of_bounded_of_dense_span (T := P) (S := 1) (l := atTop) (C := 1) hD
    zero_le_one (.of_forall fun t ↦ by
      rw [norm_sub_rev]
      exact (hP t).one_sub.norm_le) (fun y hy ↦ by
        simpa only [hPa, one_apply_eq_self] using h y hy) x
  simpa only [hPa, one_apply_eq_self] using this

/-- On a separable Hilbert space of infinite dimension there are countably many isometries with
mutually orthogonal ranges whose sum is the whole space. -/
theorem exists_isometries_hasSum [SeparableSpace E] (hE : ¬FiniteDimensional ℂ E) :
    ∃ s : ℕ → E →L[ℂ] E, (∀ m n, star (s m) * s n = if m = n then 1 else 0) ∧
      ∀ x, HasSum (fun n ↦ s n (star (s n) x)) x := by
  obtain ⟨b⟩ := exists_hilbertBasis_nat ℂ E hE
  have hJ (n : ℕ) := b.exists_isometry_of_embedding b
    ⟨fun k ↦ Nat.pair n k, fun k l h ↦ (Nat.pair_eq_pair.mp h).2⟩
  choose J hJb hJ₀ using hJ
  have hb (n k : ℕ) : J n (b k) = b (Nat.pair n k) := hJb n k
  have hstar (m n k : ℕ) : star (J m).toContinuousLinearMap (b (Nat.pair n k)) =
      if m = n then b k else 0 := by
    split_ifs with h
    · subst h
      rw [← hb, star_eq_adjoint]
      exact DFunLike.congr_fun (J m).adjoint_comp_self (b k)
    · refine hJ₀ m _ ?_
      rintro ⟨l, hl⟩
      exact h (Nat.pair_eq_pair.mp hl).1
  have hs (m n : ℕ) : star (J m).toContinuousLinearMap * (J n).toContinuousLinearMap =
      if m = n then 1 else 0 := b.ext_clm fun k ↦ by
    rw [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap, hb, hstar]
    split_ifs <;> rfl
  refine ⟨fun n ↦ (J n).toContinuousLinearMap, hs, hasSum_mul_star_apply_of_dense_span hs
    (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [← Nat.pair_unpair j]
  convert hasSum_ite_eq (Nat.unpair j).1 (b (Nat.pair (Nat.unpair j).1 (Nat.unpair j).2)) using 2
    with n
  rw [hstar]
  split_ifs with h
  · rw [LinearIsometry.coe_toContinuousLinearMap, hb, h]
  · exact map_zero _

end ContinuousLinearMap
