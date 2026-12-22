/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Factorization in a von Neumann algebra -/

@[expose] public section

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An element of a von Neumann algebra that is dominated in norm by an element `h` of the algebra
with dense range factors through `h` within the algebra. -/
theorem VonNeumannAlgebra.exists_mul_eq_of_norm_le (M : VonNeumannAlgebra H) {a h : H →L[ℂ] H}
    (ha : a ∈ M) (hh : h ∈ M) (hd : DenseRange h) {C : ℝ} (hC : ∀ ξ, ‖a ξ‖ ≤ C * ‖h ξ‖) :
    ∃ m ∈ M, m * h = a := by
  let m : H →L[ℂ] H := (a : H →ₗ[ℂ] H).extendOfNorm (h : H →ₗ[ℂ] H)
  have hm : m * h = a := ContinuousLinearMap.ext fun ξ ↦
    LinearMap.extendOfNorm_eq (f := (a : H →ₗ[ℂ] H)) (e := (h : H →ₗ[ℂ] H)) hd ⟨C, hC⟩ ξ
  refine ⟨m, ?_, hm⟩
  rw [← M.commutant_commutant, mem_commutant_iff]
  intro u hu
  rw [mem_commutant_iff] at hu
  have hum : u * m * h = m * u * h := by
    rw [mul_assoc, hm, mul_assoc, ← hu h hh, ← mul_assoc, hm, hu a ha]
  exact DFunLike.coe_injective (hd.equalizer (u * m).continuous (m * u).continuous
    (funext fun ξ ↦ congr($hum ξ)))
