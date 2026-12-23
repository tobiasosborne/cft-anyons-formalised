import CftAnyons.Defs.FiniteIndex
import CftAnyons.Defs.FockRepresentation
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

open ContinuousLinearMap
namespace CftAnyons

theorem map_sum' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {κ : Type*} (t : Finset κ)
    (x : κ → H →L[ℂ] H) (hx : ∀ k ∈ t, x k ∈ M) : E (∑ k ∈ t, x k) = ∑ k ∈ t, E (x k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hE.of_mem 0 (zero_mem N)
  | insert k t hk ih =>
    have ht : ∀ j ∈ t, x j ∈ M := fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      hE.map_add _ (hx k (Finset.mem_insert_self k t)) _ (sum_mem ht), ih ht]

/-- module 2, `index`, exactly the statement of briefs/g20-statements.lean -/
theorem IsNormalExpectation.smul_sum_mul_star_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {c : ℝ}
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) {ι : Type*} [Fintype ι] {u s : ι → H →L[ℂ] H}
    (hu : ∀ i, u i ∈ M) (hE₀ : ∀ i j, i ≠ j → E (star (u i) * u j) = 0)
    (hE₁ : ∀ i, E (star (u i) * u i) ≤ 1) (hs : ∀ i, s i ∈ N) (hss : ∀ i, star (s i) * s i = 1)
    (hss' : ∀ i j, i ≠ j → star (s i) * s j = 0) : c • ∑ i, u i * star (u i) ≤ 1 := by
  classical
  set X := ∑ i, u i * star (s i)
  set p := ∑ i, s i * star (s i)
  have hXM : star X * X ∈ M :=
    have h : X ∈ M := sum_mem fun i _ ↦ mul_mem (hu i) (star_mem (hE.le (hs i)))
    mul_mem (star_mem h) h
  have hXX : X * star X = ∑ i, u i * star (u i) := by
    have (i j : ι) : u i * star (s i) * (s j * star (u j)) = if i = j then u i * star (u i) else 0 := by
      rw [mul_assoc, ← mul_assoc (star (s i))]
      split_ifs with h
      · rw [← h, hss, one_mul]
      · rw [hss' i j h, zero_mul, mul_zero]
    simp [X, star_sum, Finset.sum_mul_sum, this]
  have hEX : E (star X * X) = ∑ i, s i * E (star (u i) * u i) * star (s i) := by
    have hx (i j : ι) : star (u i) * u j ∈ M := mul_mem (star_mem (hu i)) (hu j)
    have hterm (i j : ι) : E (s i * (star (u i) * u j) * star (s j)) =
        if i = j then s i * E (star (u i) * u i) * star (s i) else 0 := by
      rw [hE.bimodule _ (hs i) _ (hx i j) _ (star_mem (hs j))]
      split_ifs with h
      · rw [← h]
      · rw [hE₀ i j h, mul_zero, zero_mul]
    have hsum : star X * X = ∑ q : ι × ι, s q.1 * (star (u q.1) * u q.2) * star (s q.2) := by
      simp [X, star_sum, Finset.sum_mul_sum, Fintype.sum_prod_type, mul_assoc]
    rw [hsum, map_sum' hE _ _ fun q _ ↦
      mul_mem (mul_mem (hE.le (hs _)) (hx _ _)) (star_mem (hE.le (hs _)))]
    simp [hterm, Fintype.sum_prod_type]
  have hp : p ≤ 1 := by
    have (i j : ι) : s i * star (s i) * (s j * star (s j)) =
        if i = j then s i * star (s i) else 0 := by
      rw [mul_assoc, ← mul_assoc (star (s i))]
      split_ifs with h
      · rw [← h, hss, one_mul]
      · rw [hss' i j h, zero_mul, mul_zero]
    have hproj : IsStarProjection p :=
      ⟨by simp [IsIdempotentElem, p, Finset.sum_mul_sum, this], by
        simp [isSelfAdjoint_iff, p, star_sum]⟩
    exact hproj.le_one
  have hEp : E (star X * X) ≤ p := by
    rw [hEX]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa using star_right_conjugate_le_conjugate (hE₁ i) (s i)
  have h : c • (star X * X) ≤ 1 := ((hb _ hXM (star_mul_self_nonneg X)).trans hEp).trans hp
  rw [← hXX]
  rcases le_or_gt c 0 with hc | hc
  · exact (smul_nonpos_of_nonpos_of_nonneg hc (mul_star_self_nonneg X)).trans zero_le_one
  -- `c X* X ≤ 1` gives `‖√c X‖ ≤ 1`
  have hn : ‖X‖ ^ 2 ≤ c⁻¹ := by
    have h1 : star X * X ≤ algebraMap ℝ (H →L[ℂ] H) c⁻¹ := by
      have := smul_le_smul_of_nonneg_left h (inv_nonneg.2 hc.le)
      rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← Algebra.algebraMap_eq_smul_one] at this
    have h2 := (CStarAlgebra.norm_le_iff_le_algebraMap _ (inv_nonneg.2 hc.le)
      (star_mul_self_nonneg X)).2 h1
    rwa [CStarRing.norm_star_mul_self, ← sq] at h2
  have h3 : X * star X ≤ algebraMap ℝ (H →L[ℂ] H) c⁻¹ := by
    refine (CStarAlgebra.norm_le_iff_le_algebraMap _ (inv_nonneg.2 hc.le)
      (mul_star_self_nonneg X)).1 ?_
    rwa [CStarRing.norm_self_mul_star, ← sq]
  have := smul_le_smul_of_nonneg_left h3 hc.le
  rwa [Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at this

end CftAnyons
#print axioms CftAnyons.IsNormalExpectation.smul_sum_mul_star_le_one
