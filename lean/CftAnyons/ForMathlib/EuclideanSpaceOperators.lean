/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Signs and scalars of operators on a Euclidean space

The negation and the scalar action that instance search finds for the operators on a
`EuclideanSpace` agree with those of the algebra of operators only up to unfolding, so `neg_mul`,
`smul_mul_assoc` and `smul_smul` do not rewrite. Here are the rules for these instances.
-/

public section

open ContinuousLinearMap

namespace EuclideanSpace

/-- The imaginary unit times an operator `T` with `star T = -T` is self-adjoint. -/
theorem isSelfAdjoint_I_smul_op {ι : Type*} [Fintype ι]
    {T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (h : star T = -T) :
    IsSelfAdjoint (Complex.I • T) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  have h' : inner ℂ (T x) y = -inner ℂ x (T y) := by
    rw [← adjoint_inner_right, ← star_eq_adjoint, h, neg_apply, inner_neg_right]
  change inner ℂ (Complex.I • T x) y = inner ℂ x (Complex.I • T y)
  rw [inner_smul_left, inner_smul_right, h', Complex.conj_I, neg_mul_neg]

-- The negation of operators needs that addition is continuous, which rests on the norm and so on
-- `Fintype ι`.
set_option linter.unusedFintypeInType false

variable {ι : Type*} [Fintype ι] (z : ℂ) (S T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)

/-- The rule `neg_mul` for operators on a Euclidean space. -/
theorem neg_mul_op : -S * T = -(S * T) := rfl

/-- The rule `mul_neg` for operators on a Euclidean space. -/
theorem mul_neg_op : S * -T = -(S * T) := ContinuousLinearMap.ext fun x ↦ map_neg S (T x)

/-- The rule `smul_mul_assoc` for operators on a Euclidean space. -/
theorem smul_mul_op : z • S * T = z • (S * T) := rfl

/-- The rule `mul_smul_comm` for operators on a Euclidean space. -/
theorem mul_smul_op : S * z • T = z • (S * T) :=
  ContinuousLinearMap.ext fun x ↦ map_smul S z (T x)

/-- The rule `smul_neg` for operators on a Euclidean space. -/
theorem smul_neg_op : z • -T = -(z • T) := ContinuousLinearMap.ext fun x ↦ smul_neg z (T x)

/-- The square of the imaginary unit as a scalar on operators on a Euclidean space. -/
theorem I_smul_I_smul_op : Complex.I • Complex.I • T = -T :=
  ContinuousLinearMap.ext fun x ↦ show Complex.I • Complex.I • T x = -T x by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]

variable {S T}

/-- The rule `Commute.smul_right` for operators on a Euclidean space. -/
theorem commute_smul_op (h : Commute S T) : Commute S (z • T) := by
  rw [commute_iff_eq, mul_smul_op, h.eq, smul_mul_op]

end EuclideanSpace
