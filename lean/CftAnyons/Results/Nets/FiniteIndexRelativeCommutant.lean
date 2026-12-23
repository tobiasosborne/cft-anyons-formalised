/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex
import CftAnyons.ForMathlib.FiniteDimensionalStarSubalgebra
import CftAnyons.ForMathlib.NonnegScalarOperator
import CftAnyons.ForMathlib.VonNeumannAlgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # The relative commutant of an inclusion of finite index is finite-dimensional

On the relative commutant the expectation is a positive functional `f` with `c ‖x‖ ≤ f x` for
`x ≥ 0`. So at most `1 / c` positive elements of norm at least one have a sum of at most one, and
the criterion `StarSubalgebra.finiteDimensional_of_card_le` applies.
-/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A conditional expectation is additive on finite sums. -/
private theorem IsNormalExpectation.map_finset_sum {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {ι : Type*} (s : Finset ι)
    {x : ι → H →L[ℂ] H} (hx : ∀ i, x i ∈ M) : E (∑ i ∈ s, x i) = ∑ i ∈ s, E (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hE.of_mem 0 (zero_mem N)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hE.map_add _ (hx i) _ (sum_mem fun j _ ↦ hx j),
      ih]

/-- If a normal conditional expectation of `M` onto a factor `N` satisfies the Pimsner-Popa
inequality, then every linear space of elements of `M` that commute with `N` is finite-dimensional.
`module: finite-index-relative-commutant.main` -/
theorem IsNormalExpectation.finiteDimensional_of_commute {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) (hN : ∀ z ∈ N, z ∈ N.commutant → ∃ a : ℂ, z = a • 1)
    (T : Submodule ℂ (H →L[ℂ] H)) (hT : ∀ x ∈ T, x ∈ M ∧ x ∈ N.commutant) :
    FiniteDimensional ℂ T := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have : Subsingleton (H →L[ℂ] H) := ⟨fun _ _ ↦ by ext x; exact Subsingleton.elim _ _⟩
    infer_instance
  let R : StarSubalgebra ℂ (H →L[ℂ] H) := M.toStarSubalgebra ⊓ N.commutant.toStarSubalgebra
  have hR : IsClosed (R : Set (H →L[ℂ] H)) := M.isClosed.inter N.commutant.isClosed
  -- on `R` the expectation is scalar
  have hscal x (hx : x ∈ R) : ∃ a : ℂ, E x = a • 1 := by
    have hxM : x ∈ M := hx.1
    have hxN : x ∈ N.commutant := hx.2
    refine hN _ (hE.mem x hxM) (VonNeumannAlgebra.mem_commutant_iff.2 fun n hn ↦ ?_)
    have h₁ := hE.bimodule n hn x hxM 1 (one_mem N)
    have h₂ := hE.bimodule 1 (one_mem N) x hxM n hn
    rw [mul_one, mul_one] at h₁
    rw [one_mul, one_mul] at h₂
    rw [← h₁, ← h₂, VonNeumannAlgebra.mem_commutant_iff.1 hxN n hn]
  have hfin : FiniteDimensional ℂ R := by
    refine StarSubalgebra.finiteDimensional_of_card_le hR (n := ⌊1 / c⌋₊)
      fun k h hhR hh₀ hh₁ hsum ↦ Nat.le_floor ((le_div_iff₀ hc).2 ?_)
    have hhM i : h i ∈ M := (hhR i).1
    have hEh i : E (h i) = ‖E (h i)‖ • 1 := by
      obtain ⟨a, ha⟩ := hscal _ (hhR i)
      exact ContinuousLinearMap.eq_norm_smul_one_of_nonneg (hE.nonneg _ (hhM i) (hh₀ i)) ha
    have hle i : c ≤ ‖E (h i)‖ := by
      have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg (hb _ (hhM i) (hh₀ i))
        (smul_nonneg hc.le (hh₀ i))
      rw [norm_smul, Real.norm_of_nonneg hc.le] at h
      exact (le_mul_of_one_le_right hc.le (hh₁ i)).trans h
    have hsM : ∑ i, h i ∈ M := sum_mem fun i _ ↦ hhM i
    have hE₁ : ∑ i, E (h i) ≤ 1 := by
      have h' := hE.nonneg _ (sub_mem (one_mem M) hsM) (sub_nonneg.2 hsum)
      have h'' := hE.map_add _ (sub_mem (one_mem M) hsM) _ hsM
      rw [sub_add_cancel, hE.of_mem 1 (one_mem N), hE.map_finset_sum _ hhM] at h''
      rw [h'']
      exact le_add_of_nonneg_left h'
    have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hE₁
      (Finset.sum_nonneg fun i _ ↦ hE.nonneg _ (hhM i) (hh₀ i))
    rw [Finset.sum_congr rfl fun i _ ↦ hEh i, ← Finset.sum_smul, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)] at hn
    calc k * c = ∑ _i : Fin k, c := by simp
      _ ≤ ∑ i, ‖E (h i)‖ := Finset.sum_le_sum fun i _ ↦ hle i
      _ ≤ 1 := hn
  have hTR : T ≤ R.toSubalgebra.toSubmodule := fun x hx ↦ hT x hx
  have : FiniteDimensional ℂ R.toSubalgebra.toSubmodule := hfin
  exact Submodule.finiteDimensional_of_le hTR

end CftAnyons
