/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Exponentials of `i t a` in a C⋆-algebra

Representations of a C⋆-algebra commute with the exponential. The elements `exp (i t a)` for a
self-adjoint `a` have norm at most one, also in the zero algebra, and are continuous in `t`.
-/

@[expose] public section

open NormedSpace (exp)

/-- A unitary of a C⋆-algebra has norm at most one, also in the zero algebra. -/
theorem CStarRing.norm_coe_unitary_le_one {𝔄 : Type*} [CStarAlgebra 𝔄] (u : unitary 𝔄) :
    ‖(u : 𝔄)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial 𝔄 with h | h
  · rw [Subsingleton.elim (u : 𝔄) 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_coe_unitary u).le

/-- A representation of a C⋆-algebra on a Hilbert space is continuous. -/
theorem StarAlgHom.continuous_of_cstarAlgebra {𝔄 E : Type*} [CStarAlgebra 𝔄]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) :
    Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun x ↦
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm

/-- A representation of a C⋆-algebra commutes with the exponential of a scalar multiple. -/
theorem StarAlgHom.map_exp_smul {𝔄 E : Type*} [CStarAlgebra 𝔄] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) (a : 𝔄) (z : ℂ) :
    φ (exp (z • a)) = exp (z • φ a) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  rw [NormedSpace.map_exp φ φ.continuous_of_cstarAlgebra, map_smul]

namespace NormedSpace

/-- For a self-adjoint `a` the element `exp (i t a)` has norm at most one. -/
theorem norm_exp_I_smul_le_one {𝔄 : Type*} [CStarAlgebra 𝔄] {a : 𝔄} (ha : IsSelfAdjoint a)
    (t : ℝ) :
    ‖exp (((t : ℂ) * Complex.I) • a)‖ ≤ 1 := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  have h1 : star (((t : ℂ) * Complex.I) • a) = -(((t : ℂ) * Complex.I) • a) := by
    rw [star_smul, ha.star_eq, ← neg_smul]; congr 1; simp
  have h2 : star (exp (((t : ℂ) * Complex.I) • a)) * exp (((t : ℂ) * Complex.I) • a) = 1 := by
    rw [NormedSpace.star_exp, h1,
      ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, NormedSpace.exp_zero]
  have h3 : ‖exp (((t : ℂ) * Complex.I) • a)‖ * ‖exp (((t : ℂ) * Complex.I) • a)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h2]
    rcases subsingleton_or_nontrivial 𝔄 with h | h
    · rw [Subsingleton.elim (1 : 𝔄) 0, norm_zero]; exact zero_le_one
    · exact CStarRing.norm_one.le
  nlinarith [norm_nonneg (exp (((t : ℂ) * Complex.I) • a))]

/-- The elements `exp (i t a)` are continuous in `t`. -/
theorem continuous_exp_I_smul {𝔄 : Type*} [CStarAlgebra 𝔄] (a : 𝔄) :
    Continuous fun t : ℝ ↦ exp (((t : ℂ) * Complex.I) • a) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (by fun_prop)

/-- A real shift `δ` of the operator multiplies `exp (i t B)` by the phase `exp (i t δ)`. -/
theorem exp_I_smul_add_smul_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (B : E →L[ℂ] E) (t δ : ℝ) :
    exp (((t : ℂ) * Complex.I) • (B + (δ : ℂ) • (1 : E →L[ℂ] E))) =
      Complex.exp (Complex.I * (t * δ : ℝ)) • exp (((t : ℂ) * Complex.I) • B) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have e : ((t : ℂ) * Complex.I) • (B + (δ : ℂ) • (1 : E →L[ℂ] E)) =
      ((t : ℂ) * Complex.I) • B + (Complex.I * (t * δ : ℝ)) • (1 : E →L[ℂ] E) := by
    rw [smul_add, smul_smul]
    congr 2
    push_cast
    ring
  rw [e, NormedSpace.exp_add_of_commute ((Commute.one_right _).smul_right _),
    ← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

end NormedSpace
