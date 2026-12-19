/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.ProtectedBand.Common
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The protected band and complementary heat trace -/

@[expose] public section

open scoped TensorProduct InnerProductSpace
open ContinuousLinearMap TensorProduct NormedSpace

namespace CftAnyons.ReturnRegister

variable {a b : ℝ} {φ : ℝ → ℂ} {n : ℕ} (S : ReturnRegister a b φ n)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

local instance : CompleteSpace (E ⊗[ℂ] S.space) := FiniteDimensional.completeSpace ℂ _

local notation "p" => Submodule.starProjection (ℂ ∙ ReturnRegister.e S)
local notation "Op" => E →L[ℂ] E
local notation "RegOp" => (ReturnRegister.space S) →L[ℂ] (ReturnRegister.space S)

private theorem trace_heat_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H]
    (K R : H →L[ℂ] H) (hK : IsSelfAdjoint K) (hR : IsStarProjection R)
    (hRK : Commute R K) (a : ℝ) (ha : a • R ≤ R * K * R) (β : ℝ) (hβ : 0 ≤ β) :
    (LinearMap.trace ℂ H (↑(R * exp ((-β) • K)))).re ≤
      Module.finrank ℂ H * Real.exp (-β * a) := by
  let : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let B := R * K * R + a • (1 - R)
  have he : a • (1 : H →L[ℂ] H) ≤ B := by
    simpa [B, add_comm (R * K * R), smul_sub] using add_le_add_right ha (a • (1 - R))
  have hs : IsSelfAdjoint B := by
    rw [isSelfAdjoint_iff]
    simp [B, star_mul, star_smul, hR.isSelfAdjoint.star_eq, hK.star_eq, mul_assoc]
  have hB : SemiconjBy R ((-β) • K) ((-β) • B) := by
    apply SemiconjBy.smul_right
    change R * K = B * R
    change R * K = (R * K * R + a • (1 - R)) * R
    rw [add_mul, smul_mul_assoc, hR.one_sub_mul_self, smul_zero, add_zero,
      mul_assoc (R * K), hR.isIdempotentElem.eq, hRK.eq, mul_assoc K,
      hR.isIdempotentElem.eq]
  have hRc : Commute R ((-β) • B) := by
    apply Commute.smul_right
    change R * B = B * R
    simp [B, mul_add, add_mul, hR.mul_one_sub_self,
      hR.one_sub_mul_self, ← mul_assoc, hR.isIdempotentElem.eq, mul_assoc (R * K)]
  have hExp : exp ((-β) • B) ≤ Real.exp (-β * a) • (1 : H →L[ℂ] H) := by
    have hscaled : IsSelfAdjoint ((-β) • B) := by
      rw [isSelfAdjoint_iff]
      simp [star_smul, hs.star_eq]
    rw [← CFC.real_exp_eq_normedSpace_exp hscaled,
      ← cfc_comp_smul (-β) Real.exp B, ← Algebra.algebraMap_eq_smul_one]
    apply (cfc_le_algebraMap_iff _ _ B).mpr
    intro x hx
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hβ)
    exact (algebraMap_le_iff_le_spectrum hs).mp (by rwa [Algebra.algebraMap_eq_smul_one]) x hx
  have hHeat : R * exp ((-β) • K) ≤ Real.exp (-β * a) • (1 : H →L[ℂ] H) := by
    rw [hB.exp_right.eq]
    have hc := hR.isSelfAdjoint.conjugate_le_conjugate hExp
    rw [hRc.exp_right.eq, mul_assoc, hR.isIdempotentElem.eq] at hc
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, hR.isIdempotentElem.eq] at hc
    have hRle : R ≤ 1 := sub_nonneg.mp hR.one_sub.nonneg
    exact hc.trans (smul_le_smul_of_nonneg_left hRle (Real.exp_nonneg _))
  let e := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_sum_inner _ e, Complex.re_sum]
  calc
    _ ≤ ∑ _ : Fin (Module.finrank ℂ H), Real.exp (-β * a) := by
      apply Finset.sum_le_sum
      intro i _
      have hh : 0 ≤ (⟪e i, ((Real.exp (-β * a) • 1) - R * exp ((-β) • K)) (e i)⟫_ℂ).re :=
        (le_def.mp hHeat).re_inner_nonneg_right (e i)
      rw [sub_apply, smul_apply, one_apply_eq_self, ← algebraMap_smul ℂ (Real.exp (-β * a)),
        RCLike.algebraMap_eq_ofReal, inner_sub_right, inner_smul_right] at hh
      have hei : ⟪e i, e i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one]
        norm_num
      rw [hei, mul_one, Complex.sub_re] at hh
      change 0 ≤ Real.exp (-β * a) - _ at hh
      rw [sub_nonneg] at hh
      exact hh
    _ = _ := by simp

/-- The Hamiltonian acts by the data Hamiltonian on the protected band, is self-adjoint,
and has the stated complementary lower bound and heat trace bound.
`module: protected-band.band` -/
theorem hamiltonian_band (_ha : 0 < a) (_hab : a ≤ b)
    (P D : Op) (hP : IsStarProjection P) (hD : 0 ≤ D) (hPD : P * D * P = D) :
    let K := S.hamiltonian P D
    let V := (TensorProduct.mkL ℂ E S.space).flip S.e
    let R : (E ⊗[ℂ] S.space) →L[ℂ] (E ⊗[ℂ] S.space) := 1 - (V ∘L P ∘L V.adjoint)
    (∀ x, P x = x → K (V x) = V (D x)) ∧ IsSelfAdjoint K ∧
      a • R ≤ R * K * R ∧
      ∀ β ≥ (0 : ℝ),
        (LinearMap.trace ℂ (E ⊗[ℂ] S.space) (↑(R * exp ((-β) • K)))).re ≤
          Module.finrank ℂ E * Module.finrank ℂ S.space * Real.exp (-β * a) := by
  dsimp only
  rw [S.band_projection_eq_mapL]
  have hp : IsStarProjection p := isStarProjection_starProjection
  have hsa : IsSelfAdjoint (S.hamiltonian P D) := by
    rw [isSelfAdjoint_iff]
    simp only [hamiltonian, star_add, star_eq_adjoint, adjoint_mapL]
    simp only [← star_eq_adjoint, star_sub, star_one, (IsSelfAdjoint.of_nonneg hD).star_eq,
      hP.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq, S.selfAdjoint₀.star_eq,
      S.selfAdjoint₁.star_eq]
  have hproj : IsStarProjection (mapL P p) := by
    constructor
    · simp [IsIdempotentElem, ← mapL_mul, hP.isIdempotentElem.eq, hp.isIdempotentElem.eq]
    · rw [isSelfAdjoint_iff, star_eq_adjoint, adjoint_mapL, ← star_eq_adjoint, ← star_eq_adjoint,
        hP.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
  obtain ⟨hPD', hDP⟩ := mul_hamiltonian_data_eq hP hPD
  obtain ⟨h1p, hp1⟩ := S.mul_register_projection
  have hright : S.hamiltonian P D * mapL P p = mapL D p := by
    simp [hamiltonian, add_mul, ← mapL_mul, hDP, h1p, hP.one_sub_mul_self, hp.isIdempotentElem.eq]
  have hleft : mapL P p * S.hamiltonian P D = mapL D p := by
    simp [hamiltonian, mul_add, ← mapL_mul, hPD', hp1, hP.mul_one_sub_self, hp.isIdempotentElem.eq]
  have hcomm : Commute (1 - mapL P p) (S.hamiltonian P D) :=
    (Commute.one_left _).sub_left (hleft.trans hright.symm)
  have hR : (1 - mapL P p) = mapL P (1 - p) + mapL (1 - P) (1 : RegOp) := by
    rw [mapL_sub_right, mapL_sub_left, mapL_one_one]
    abel
  have hcomp : (1 - mapL P p) * S.hamiltonian P D * (1 - mapL P p) =
      mapL P S.L₁ + mapL (1 - P) S.L₀ := by
    rw [sub_mul, one_mul, hleft, hamiltonian, add_assoc, add_sub_cancel_left, mul_sub, mul_one]
    simp [add_mul, ← mapL_mul, h1p, hP.one_sub_mul_self]
  have hgap : a • (1 - mapL P p) ≤ (1 - mapL P p) * S.hamiltonian P D * (1 - mapL P p) := by
    rw [hcomp, hR, smul_add, ← algebraMap_smul ℂ a, ← algebraMap_smul ℂ a,
      ← mapL_smul_right, ← mapL_smul_right, algebraMap_smul, algebraMap_smul]
    apply add_le_add
    · rw [← sub_nonneg, ← mapL_sub_right]
      exact mapL_nonneg hP.nonneg (sub_nonneg.mpr S.bounds₁.1)
    · rw [← sub_nonneg, ← mapL_sub_right]
      exact mapL_nonneg hP.one_sub.nonneg (sub_nonneg.mpr S.bounds₀.1)
  refine ⟨?_, hsa, hgap, ?_⟩
  · intro x hx
    change S.hamiltonian P D (x ⊗ₜ[ℂ] S.e) = D x ⊗ₜ[ℂ] S.e
    have he : S.e ∈ (ℂ ∙ S.e) := Submodule.mem_span_singleton_self S.e
    simp [hamiltonian, add_apply, hx,
      Submodule.starProjection_eq_self_iff.mpr he, S.annihilates_e]
  · intro β hβ
    simpa [Module.finrank_tensorProduct] using
      trace_heat_le _ _ hsa hproj.one_sub hcomm a hgap β hβ

end CftAnyons.ReturnRegister
