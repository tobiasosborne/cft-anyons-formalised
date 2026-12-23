/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.StripUnitary
import CftAnyons.ForMathlib.HilbertBasisDiagonal
import CftAnyons.Results.Limits.SmearedProbe
import CftAnyons.Results.Limits.TraceInBases

/-!
# A heat of the rotations with finite trace gives trace-class heat of the rotations

Module `heat-weight-spaces`. Let `X` be a heat whose strip unitaries are the rotations of a unitary
representation of the Möbius group. The eigenvectors of `X` are total, and a vector of weight `n` is
orthogonal to those with an eigenvalue other than `exp (-n)`, so `X` acts on it by `exp (-n)`. The
finite traces of the powers of `X` then bound the dimensions of the weight spaces.

## Main results

* `CftAnyons.NetDynamics.apply_eq_of_mem_rotationWeightSpace`: the heat on a weight space.
* `CftAnyons.NetDynamics.hasTraceClassRotationHeat`: the rotations have trace-class heat.
* `CftAnyons.LocalMobiusNet.hasUniqueVacuum_of_netDynamics`: the vacuum is unique.
-/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : PSL →* unitary (H →L[ℂ] H)} {Ω : H} {R : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}

namespace NetDynamics

private theorem extendedTraceNorm_ne_top (hX : NetDynamics Ω R X) : extendedTraceNorm X ≠ ⊤ := by
  have h := hX.extendedTraceNorm_rpow_ne_top 1 one_pos
  rwa [CFC.rpow_one X hX.nonneg] at h

/-- An eigenvector of the heat is orthogonal to a vector of weight `n`, unless its eigenvalue is
`exp (-n)`. -/
private theorem smul_inner_eq (hX : NetDynamics Ω R X)
    (hU : ∀ t : ℝ, (U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) {n : ℤ} {ξ ζ : H}
    (hξ : ξ ∈ rotationWeightSpace U n) {y : ℝ} (hy : 0 < y) (hζ : X ζ = (y : ℂ) • ζ) :
    (y : ℂ) * ⟪ζ, ξ⟫_ℂ = (Real.exp (-n) : ℂ) * ⟪ζ, ξ⟫_ℂ := by
  by_cases h₀ : Real.log y + n = 0
  · rw [← Real.exp_log hy, eq_neg_of_add_eq_zero_left h₀]
  have hne : (Real.log y + n : ℂ) ≠ 0 := by exact_mod_cast h₀
  -- the rotation at the time where the two phases differ by a sign
  have h := Unitary.inner_map_map (U (mobiusRot (Real.pi / (Real.log y + n)))) ζ ξ
  rw [mem_rotationWeightSpace.1 hξ, hU, stripUnitary_apply_of_apply_eq_smul X hX.nonneg hX.le_one
    hX.injective y hy ζ hζ, inner_smul_left, inner_smul_right, ← Complex.exp_conj, ← mul_assoc,
    ← Complex.exp_add] at h
  have hexp : (starRingEnd ℂ) (-(((Real.pi / (Real.log y + n) : ℝ) : ℂ) * Real.log y) * Complex.I) +
      n * ((Real.pi / (Real.log y + n) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
  rw [hexp, Complex.exp_pi_mul_I, neg_one_mul] at h
  rw [self_eq_neg.1 h.symm, mul_zero, mul_zero]

/-- A heat whose strip unitaries are the rotations acts on the weight space of `n` by `exp (-n)`.
`module: heat-weight-spaces.eigen` -/
theorem apply_eq_of_mem_rotationWeightSpace (hX : NetDynamics Ω R X)
    (hU : ∀ t : ℝ, (U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) (n : ℤ) {ξ : H}
    (hξ : ξ ∈ rotationWeightSpace U n) : X ξ = (Real.exp (-n) : ℂ) • ξ := by
  have hd := dense_span_eigenvectors_of_extendedTraceNorm X hX.nonneg hX.le_one hX.injective
    hX.extendedTraceNorm_ne_top
  rw [← sub_eq_zero]
  refine hd.eq_zero_of_inner_right ℂ fun ζ hζ ↦ ?_
  have hle : Submodule.span ℂ {ζ : H | ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ X ζ = (y : ℂ) • ζ} ≤
      (ℂ ∙ (X ξ - (Real.exp (-n) : ℂ) • ξ))ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro ζ ⟨y, hy, -, hζ⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
      ← (IsSelfAdjoint.of_nonneg hX.nonneg).isSymmetric.apply_clm ζ ξ, hζ, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, hX.smul_inner_eq hU hξ hy hζ, sub_self]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hζ)

private theorem exp_mul_finrank_le (hX : NetDynamics Ω R X)
    (hU : ∀ t : ℝ, (U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    FiniteDimensional ℂ (rotationWeightSpace U n) ∧
      Real.exp (-(s * n)) * Module.finrank ℂ (rotationWeightSpace U n) ≤
        (extendedTraceNorm (X ^ s)).toReal := by
  refine finrank_le_of_extendedTraceNorm (X ^ s) _ _ (Real.exp_pos _) (fun ξ hξ ↦ ?_)
    (hX.extendedTraceNorm_rpow_ne_top s hs)
  have hξξ : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [ContinuousLinearMap.rpow_apply_of_apply_eq_smul_of_nonneg hX.nonneg hs.le
    (hX.apply_eq_of_mem_rotationWeightSpace hU n hξ), inner_smul_right, ← Real.exp_mul, hξξ,
    Complex.re_ofReal_mul, Complex.ofReal_re, Int.cast_natCast, neg_mul, mul_comm (n : ℝ)]

/-- If the strip unitaries of a heat are the rotations, then the rotations have trace-class heat.
`module: heat-weight-spaces.trace_class` -/
theorem hasTraceClassRotationHeat (hX : NetDynamics Ω R X)
    (hU : ∀ t : ℝ, (U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) :
    HasTraceClassRotationHeat U where
  finiteDimensional n := (hX.exp_mul_finrank_le hU one_pos n).1
  summable t ht := by
    have hgeo : Summable fun n : ℕ ↦ Real.exp (-(t / 2)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine (hgeo.mul_left (extendedTraceNorm (X ^ (t / 2))).toReal).of_nonneg_of_le
      (fun n ↦ by positivity) fun n ↦ ?_
    have h := mul_le_mul_of_nonneg_right (hX.exp_mul_finrank_le hU (half_pos ht) n).2
      (Real.exp_pos (-(t / 2 * n))).le
    rw [← Real.exp_nat_mul, show (n : ℝ) * -(t / 2) = -(t / 2 * n) by ring]
    refine le_of_eq_of_le ?_ h
    rw [show -(t * n) = -(t / 2 * n) + -(t / 2 * n) by ring, Real.exp_add]
    ring

end NetDynamics

/-- If the strip unitaries of a heat for the vacuum are the rotations of a local Möbius-covariant
net, then the invariant vectors are the multiples of the vacuum.
`module: heat-weight-spaces.unique_vacuum` -/
theorem LocalMobiusNet.hasUniqueVacuum_of_netDynamics {A : LocalMobiusNet H}
    (hX : NetDynamics A.vacuum R X)
    (hU : ∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) : A.HasUniqueVacuum := by
  refine fun ξ hξ ↦ hX.eq_smul_vacuum_of_apply_eq ξ ?_
  simpa using hX.apply_eq_of_mem_rotationWeightSpace hU 0
    (mem_rotationWeightSpace.2 fun θ ↦ by simpa using hξ (mobiusRot θ))

end CftAnyons
