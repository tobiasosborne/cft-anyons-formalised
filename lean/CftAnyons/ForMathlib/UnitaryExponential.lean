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

/-- A product of `m` elements of norm at most `M` is bounded in terms of `m` and `M`. -/
theorem CStarRing.norm_prod_ofFn_le {𝔄 : Type*} [CStarAlgebra 𝔄] {M : ℝ} {m : ℕ}
    (f : Fin m → 𝔄) (hf : ∀ i, ‖f i‖ ≤ M) :
    ‖(List.ofFn f).prod‖ ≤ max 1 M ^ m := by
  induction m with
  | zero => simpa using CStarRing.norm_coe_unitary_le_one (1 : unitary 𝔄)
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul ((hf 0).trans (le_max_right _ _))
      (ih _ fun i ↦ hf _) (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))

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

/-- Conjugation with `exp (i t h)` does not increase the norm. -/
theorem norm_conj_exp_le {𝔄 : Type*} [CStarAlgebra 𝔄] {h : 𝔄} (hh : IsSelfAdjoint h) {x : 𝔄}
    {M : ℝ} (hx : ‖x‖ ≤ M) (t : ℝ) :
    ‖exp (((t : ℂ) * Complex.I) • h) * x * exp ((((-t : ℝ) : ℂ) * Complex.I) • h)‖ ≤ M :=
  calc _ ≤ 1 * ‖x‖ * 1 := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_exp_I_smul_le_one hh t) (norm_nonneg _)))
        (norm_exp_I_smul_le_one hh (-t)) (norm_nonneg _) (by positivity))
    _ ≤ M := by rwa [one_mul, mul_one]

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
