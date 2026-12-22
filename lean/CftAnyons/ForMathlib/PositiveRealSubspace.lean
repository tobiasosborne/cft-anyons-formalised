/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Positive operators and real subspaces

A positive operator is a norm limit of real polynomials in its square, without constant term. So a
closed real subspace that is invariant under `i A` is invariant under `A`.
-/

@[expose] public section

open Complex

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A closed real subspace that is invariant under the square of a positive operator is invariant
under the operator. -/
theorem apply_mem_of_nonneg_of_mul_self {A : H →L[ℂ] H} (hA : 0 ≤ A) {S : Submodule ℝ H}
    (hS : IsClosed (S : Set H)) (h : ∀ v ∈ S, A (A v) ∈ S) : ∀ v ∈ S, A v ∈ S := by
  let B : NonUnitalStarSubalgebra ℝ (H →L[ℂ] H) :=
    { carrier := {T | (∀ v ∈ S, T v ∈ S) ∧ ∀ v ∈ S, star T v ∈ S}
      add_mem' := fun hx hy ↦ ⟨fun v hv ↦ S.add_mem (hx.1 v hv) (hy.1 v hv),
        fun v hv ↦ by rw [star_add]; exact S.add_mem (hx.2 v hv) (hy.2 v hv)⟩
      zero_mem' := ⟨fun _ _ ↦ S.zero_mem, fun _ _ ↦ by rw [star_zero]; exact S.zero_mem⟩
      mul_mem' := fun hx hy ↦ ⟨fun v hv ↦ hx.1 _ (hy.1 v hv),
        fun v hv ↦ by rw [star_mul]; exact hy.2 _ (hx.2 v hv)⟩
      smul_mem' := fun r _ hx ↦ ⟨fun v hv ↦ S.smul_mem r (hx.1 v hv),
        fun v hv ↦ by rw [star_smul, star_trivial]; exact S.smul_mem r (hx.2 v hv)⟩
      star_mem' := fun hx ↦ ⟨hx.2, by rw [star_star]; exact hx.1⟩ }
  have hB : IsClosed (B : Set (H →L[ℂ] H)) := by
    have hcl : IsClosed {T : H →L[ℂ] H | ∀ v ∈ S, T v ∈ S} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        hS.preimage (ContinuousLinearMap.apply ℂ H v).continuous
    exact hcl.inter (hcl.preimage continuous_star)
  have hsa : IsSelfAdjoint A := .of_nonneg hA
  have hsq : 0 ≤ A * A := hsa.mul_self_nonneg
  have hmem : A ∈ NonUnitalStarAlgebra.elemental ℝ (A * A) := by
    have := cfcₙ_mem_elemental (𝕜 := ℝ) (p := IsSelfAdjoint) Real.sqrt (A * A)
    rwa [← CFC.sqrt_eq_real_sqrt (A * A) hsq, CFC.sqrt_mul_self A hA] at this
  exact (NonUnitalStarAlgebra.elemental.le_of_mem hB
    ⟨h, by rw [(IsSelfAdjoint.of_nonneg hsq).star_eq]; exact h⟩ hmem).1

/-- A closed real subspace that is invariant under `i A` for a positive operator `A` is invariant
under `A`. -/
theorem apply_mem_of_nonneg_of_I_smul {A : H →L[ℂ] H} (hA : 0 ≤ A) {S : Submodule ℝ H}
    (hS : IsClosed (S : Set H)) (h : ∀ v ∈ S, I • A v ∈ S) : ∀ v ∈ S, A v ∈ S :=
  apply_mem_of_nonneg_of_mul_self hA hS fun v hv ↦ by
    simpa [smul_smul] using S.neg_mem (h _ (h v hv))

end ContinuousLinearMap
