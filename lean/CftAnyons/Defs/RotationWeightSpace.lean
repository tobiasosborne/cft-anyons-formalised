/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TrivialMobiusNet
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Weight spaces of the rotations

The weight space of `n` consists of the vectors on which the rotation through `θ` acts by
`exp (inθ)`. The rotations have trace-class heat if the weight spaces with `n ≥ 0` have finite
dimension `d n` and `∑ n, d n * exp (-tn)` converges for every `t > 0`.
-/

@[expose] public section

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vectors on which every rotation through `θ` acts by `exp (inθ)`.
`db: rotation-weight-space` -/
def rotationWeightSpace (U : PSL →* unitary (H →L[ℂ] H)) (n : ℤ) : Submodule ℂ H where
  carrier := {ξ | ∀ θ : ℝ, (U (mobiusRot θ) : H →L[ℂ] H) ξ =
    Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) • ξ}
  add_mem' hξ hη θ := by rw [map_add, hξ θ, hη θ, smul_add]
  zero_mem' θ := by rw [map_zero, smul_zero]
  smul_mem' c ξ hξ θ := by rw [map_smul, hξ θ, smul_comm]

/-- The defining property of the weight spaces. `db: rotation-weight-space` -/
theorem mem_rotationWeightSpace {U : PSL →* unitary (H →L[ℂ] H)} {n : ℤ} {ξ : H} :
    ξ ∈ rotationWeightSpace U n ↔ ∀ θ : ℝ, (U (mobiusRot θ) : H →L[ℂ] H) ξ =
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) • ξ :=
  Iff.rfl

/-- The weight spaces of the rotations with nonnegative weight have finite dimension, and their
dimensions have a finite partition function at every `t > 0`. `db: trace-class-rotation-heat` -/
structure HasTraceClassRotationHeat (U : PSL →* unitary (H →L[ℂ] H)) : Prop where
  /-- Every weight space with nonnegative weight has finite dimension. -/
  finiteDimensional : ∀ n : ℕ, FiniteDimensional ℂ (rotationWeightSpace U n)
  /-- The partition function is finite at every positive parameter. -/
  summable : ∀ t : ℝ, 0 < t →
    Summable fun n : ℕ ↦ Module.finrank ℂ (rotationWeightSpace U n) * Real.exp (-(t * n))

/-- The weight space of `0` of the trivial net is the whole space. `db: rotation-weight-space` -/
theorem rotationWeightSpace_trivialMobiusNet_zero :
    rotationWeightSpace trivialMobiusNet.U 0 = ⊤ :=
  (Submodule.eq_top_iff').mpr fun ξ ↦ mem_rotationWeightSpace.mpr fun θ ↦ by simp

/-- The rotations of the trivial net have trace-class heat. `db: trace-class-rotation-heat` -/
theorem trivialMobiusNet_hasTraceClassRotationHeat :
    HasTraceClassRotationHeat trivialMobiusNet.U where
  finiteDimensional _ := inferInstance
  summable t ht := by
    have hgeo : Summable fun n : ℕ ↦ Real.exp (-t) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine hgeo.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    rw [← Real.exp_nat_mul, show (n : ℝ) * -t = -(t * n) by ring]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    exact_mod_cast (Submodule.finrank_le _).trans (Module.finrank_self ℂ).le

end CftAnyons
