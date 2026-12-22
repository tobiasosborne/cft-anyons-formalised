/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ProtectedBandHamiltonian
public import CftAnyons.ForMathlib.TensorOperator
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # The protected-band embedding and propagator -/

@[expose] public section

open scoped TensorProduct InnerProductSpace ComplexOrder
open ContinuousLinearMap TensorProduct NormedSpace

namespace CftAnyons.ReturnRegister

variable {a b : ℝ} {φ : ℝ → ℂ} {n : ℕ} (S : ReturnRegister a b φ n)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

local instance : CompleteSpace (E ⊗[ℂ] S.space) := FiniteDimensional.completeSpace ℂ _

local notation "p" => Submodule.starProjection (ℂ ∙ ReturnRegister.e S)
local notation "V" =>
  (flip (TensorProduct.mkL ℂ E (ReturnRegister.space S))) (ReturnRegister.e S)
local notation "Op" => E →L[ℂ] E
local notation "RegOp" => (ReturnRegister.space S) →L[ℂ] (ReturnRegister.space S)
local notation "FullOp" => (E ⊗[ℂ] (ReturnRegister.space S)) →L[ℂ] (E ⊗[ℂ] (ReturnRegister.space S))

/-- The data Hamiltonian is supported on the data projection on both sides.
`db: protected-band-hamiltonian` -/
theorem mul_hamiltonian_data_eq {P D : Op} (hP : IsStarProjection P) (hPD : P * D * P = D) :
    P * D = D ∧ D * P = D := by
  have hp := hP.isIdempotentElem.eq
  constructor
  · calc
      P * D = P * (P * D * P) := by rw [hPD]
      _ = P * D * P := by simp only [← mul_assoc, hp]
      _ = D := hPD
  · calc
      D * P = P * D * P * P := by rw [hPD]
      _ = P * D * P := by rw [mul_assoc (P * D), hp]
      _ = D := hPD

/-- Adjoint of the distinguished-register-vector inclusion on pure tensors.
`db: protected-band-hamiltonian` -/
theorem adjoint_band_inclusion_tmul (x : E) (z : S.space) :
    (V).adjoint (x ⊗ₜ[ℂ] z) = ⟪S.e, z⟫_ℂ • x := by
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left, inner_smul_left]
  change ⟪x ⊗ₜ[ℂ] z, y ⊗ₜ[ℂ] S.e⟫_ℂ = _
  rw [TensorProduct.inner_tmul, inner_conj_symm, mul_comm]

/-- The adjoint of the inclusion intertwines a data operator on the full space with that operator.
`db: protected-band-hamiltonian` -/
theorem adjoint_band_inclusion_comp_mapL_one (A : Op) :
    (V).adjoint ∘L mapL A (1 : RegOp) = A ∘L (V).adjoint := by
  apply ContinuousLinearMap.coe_inj.mp
  apply TensorProduct.ext'
  intro x z
  change (V).adjoint (mapL A (1 : RegOp) (x ⊗ₜ[ℂ] z)) = A ((V).adjoint (x ⊗ₜ[ℂ] z))
  rw [mapL_tmul, adjoint_band_inclusion_tmul, adjoint_band_inclusion_tmul, map_smul,
    one_apply_eq_self]

omit [FiniteDimensional ℂ E] in
/-- The inclusion intertwines a data operator with that operator on the full space.
`db: protected-band-hamiltonian` -/
theorem mapL_one_comp_band_inclusion (A : Op) :
    mapL A (1 : RegOp) ∘L V = V ∘L A := by
  ext x
  change mapL A (1 : RegOp) (x ⊗ₜ[ℂ] S.e) = A x ⊗ₜ[ℂ] S.e
  rw [mapL_tmul, one_apply_eq_self]

/-- The protected band projection is the tensor product of its two factor projections.
`db: protected-band-hamiltonian` -/
theorem band_projection_eq_mapL (P : Op) :
    V ∘L P ∘L (V).adjoint = mapL P p := by
  apply ContinuousLinearMap.coe_inj.mp
  apply TensorProduct.ext'
  intro x z
  change V (P ((V).adjoint (x ⊗ₜ[ℂ] z))) = mapL P p (x ⊗ₜ[ℂ] z)
  rw [adjoint_band_inclusion_tmul, map_smul, map_smul, mapL_tmul,
    Submodule.starProjection_unit_singleton _ S.norm_e]
  change ⟪S.e, z⟫_ℂ • (P x ⊗ₜ[ℂ] S.e) = P x ⊗ₜ[ℂ] (⟪S.e, z⟫_ℂ • S.e)
  rw [tmul_smul]

/-- The register Hamiltonian for the protected data sector vanishes against the distinguished
register projection on either side. `db: protected-band-hamiltonian` -/
theorem mul_register_projection :
    S.L₁ * p = 0 ∧ p * S.L₁ = 0 := by
  have h : S.L₁ * p = 0 := by
    ext z
    simp [Submodule.starProjection_unit_singleton _ S.norm_e, S.annihilates_e]
  refine ⟨h, ?_⟩
  have hp : IsStarProjection p := isStarProjection_starProjection
  simpa [star_mul, hp.isSelfAdjoint.star_eq, S.selfAdjoint₁.star_eq] using congrArg star h

/-- Compression of a tensor product to the distinguished register vector.
`db: protected-band-hamiltonian` -/
theorem adjoint_band_inclusion_comp_mapL (A : Op) (B : RegOp) :
    (V).adjoint ∘L mapL A B ∘L V = ⟪S.e, B S.e⟫_ℂ • A := by
  ext x
  change (V).adjoint (mapL A B (x ⊗ₜ[ℂ] S.e)) = _
  rw [mapL_tmul, adjoint_band_inclusion_tmul, smul_apply]

/-- The propagator of the Hamiltonian is the sum of its three orthogonal blocks.
`db: protected-band-hamiltonian` -/
theorem exp_hamiltonian_blocks (P D : Op) (hP : IsStarProjection P) (hPD : P * D * P = D)
    (c : ℂ) :
    exp (c • S.hamiltonian P D) =
      mapL (P * exp (c • D)) p + mapL P ((1 - p) * exp (c • S.L₁)) +
        mapL (1 - P) (exp (c • S.L₀)) := by
  let : NormedAlgebra ℚ FullOp := .restrictScalars ℚ ℂ _
  have hp : IsStarProjection p := isStarProjection_starProjection
  obtain ⟨h1p, hp1⟩ := S.mul_register_projection
  obtain ⟨hPD', hDP⟩ := mul_hamiltonian_data_eq hP hPD
  have hpadd : p + (1 - p) = 1 := by abel
  have hadd : P + (1 - P) = 1 := by abel
  have hsum : mapL P p + mapL P (1 - p) + mapL (1 - P) (1 : RegOp) = 1 := by
    rw [← mapL_add_right, hpadd, ← mapL_add_left, hadd, mapL_one_one]
  have hB : SemiconjBy (mapL P p) (D.rTensor S.space) (S.hamiltonian P D) := by
    simp [SemiconjBy, hamiltonian, rTensor_eq_mapL, ← one_def, add_mul, ← mapL_mul, hPD', hDP, h1p,
      hp.isIdempotentElem.eq, hP.one_sub_mul_self]
  have hC : SemiconjBy (mapL P (1 - p)) (S.L₁.lTensor E) (S.hamiltonian P D) := by
    simp [SemiconjBy, hamiltonian, lTensor_eq_mapL, ← one_def, add_mul, ← mapL_mul,
      hp.mul_one_sub_self, hP.isIdempotentElem.eq, hP.one_sub_mul_self, mul_sub, sub_mul, h1p, hp1]
  have hF : SemiconjBy (mapL (1 - P) (1 : RegOp)) (S.L₀.lTensor E) (S.hamiltonian P D) := by
    have hDQ : D * (1 - P) = 0 := by simp [mul_sub, hDP]
    simp [SemiconjBy, hamiltonian, lTensor_eq_mapL, ← one_def, add_mul, ← mapL_mul, hDQ,
      hP.mul_one_sub_self, hP.one_sub.isIdempotentElem.eq]
  have hb' := ((hB.smul_right c).exp_right).eq
  have hc' := ((hC.smul_right c).exp_right).eq
  have hf' := ((hF.smul_right c).exp_right).eq
  rw [← rTensor_smul, ← rTensor_exp, rTensor_eq_mapL, ← one_def, ← mapL_mul, mul_one] at hb'
  rw [← lTensor_smul, ← lTensor_exp, lTensor_eq_mapL, ← one_def, ← mapL_mul, mul_one] at hc' hf'
  rw [one_mul] at hf'
  rw [hb', hc', hf', ← mul_add, ← mul_add, hsum, mul_one]

/-- The projection on the register line absorbs the protected-sector exponential.
`db: protected-band-hamiltonian` -/
theorem register_projection_mul_exp (c : ℂ) : p * exp (c • S.L₁) = p := by
  let : NormedAlgebra ℚ RegOp := .restrictScalars ℚ ℂ _
  have hh : SemiconjBy p (c • S.L₁) 0 := by
    simp [SemiconjBy, S.mul_register_projection.2]
  simpa using hh.exp_right.eq

/-- The exponential of the protected-sector register Hamiltonian fixes the distinguished vector.
`db: protected-band-hamiltonian` -/
theorem exp_register_one_apply_e (c : ℂ) : exp (c • S.L₁) S.e = S.e := by
  let : NormedAlgebra ℚ RegOp := .restrictScalars ℚ ℂ _
  have hh : SemiconjBy p 0 (c • S.L₁) := by
    simp [SemiconjBy, S.mul_register_projection.1]
  have h := DFunLike.congr_fun hh.exp_right.eq S.e
  have he : p S.e = S.e := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.mem_span_singleton_self S.e)
  simpa [he] using h.symm

/-- The propagator expressed in the three terms used in the word expansion.
`db: protected-band-hamiltonian` -/
theorem exp_hamiltonian_three_terms (P D : Op) (hP : IsStarProjection P)
    (hPD : P * D * P = D) (c : ℂ) :
    exp (c • S.hamiltonian P D) = mapL (1 - P) (exp (c • S.L₀)) +
      mapL P (exp (c • S.L₁)) + mapL (P * exp (c • D) - P) p := by
  rw [S.exp_hamiltonian_blocks P D hP hPD, sub_mul, one_mul, S.register_projection_mul_exp,
    mapL_sub_right]
  rw [mapL_sub_left (P * exp (c • D)) P]
  abel

/-- The left boundary of a word intertwines the full propagator with the data propagator.
`db: protected-band-hamiltonian` -/
theorem adjoint_band_inclusion_comp_exp (P D : Op) (hP : IsStarProjection P)
    (hPD : P * D * P = D) (c : ℂ) :
    (V).adjoint ∘L mapL P (1 : RegOp) ∘L exp (c • S.hamiltonian P D) =
      (P * exp (c • D)) ∘L (V).adjoint := by
  rw [S.exp_hamiltonian_blocks P D hP hPD]
  apply ContinuousLinearMap.coe_inj.mp
  apply TensorProduct.ext'
  intro x z
  have hp := hP.isIdempotentElem.eq
  have hm : P * (P * exp (c • D)) = P * exp (c • D) := by rw [← mul_assoc, hp]
  change ((V).adjoint ∘L (mapL P (1 : RegOp) *
    (mapL (P * exp (c • D)) p + mapL P ((1 - p) * exp (c • S.L₁)) +
      mapL (1 - P) (exp (c • S.L₀))))) (x ⊗ₜ[ℂ] z) = _
  rw [mul_add, mul_add, ← mapL_mul, ← mapL_mul, ← mapL_mul]
  simp only [hm, hp, hP.mul_one_sub_self, one_mul, mapL_zero_left, add_zero, coe_comp,
    Function.comp_apply, coe_coe, add_apply, map_add, mapL_tmul, adjoint_band_inclusion_tmul,
    map_smul, Submodule.starProjection_unit_singleton _ S.norm_e]
  have hnorm : ⟪S.e, S.e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, S.norm_e]; simp
  rw [inner_smul_right, hnorm, mul_one]
  have he : ⟪S.e, ((1 - p) * exp (c • S.L₁)) z⟫_ℂ = 0 := by
    rw [mul_def, comp_apply, sub_apply, one_apply_eq_self,
      inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self S.e), sub_self]
  rw [he, zero_smul, add_zero]

/-- The right boundary of a word intertwines the full propagator with the data propagator.
`db: protected-band-hamiltonian` -/
theorem exp_comp_band_inclusion (P D : Op) (hP : IsStarProjection P) (hPD : P * D * P = D)
    (c : ℂ) :
    exp (c • S.hamiltonian P D) ∘L mapL P (1 : RegOp) ∘L V =
      V ∘L (P * exp (c • D)) := by
  let : NormedAlgebra ℚ Op := .restrictScalars ℚ ℂ _
  rw [S.exp_hamiltonian_blocks P D hP hPD]
  ext x
  have he : p S.e = S.e := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.mem_span_singleton_self S.e)
  have hc : Commute P (exp (c • D)) := by
    apply Commute.exp_right (Commute.smul_right _ c)
    exact (mul_hamiltonian_data_eq hP hPD).1.trans (mul_hamiltonian_data_eq hP hPD).2.symm
  have hm : P * exp (c • D) * P = P * exp (c • D) := by
    rw [mul_assoc, ← hc.eq, ← mul_assoc, hP.isIdempotentElem.eq]
  change (show FullOp from (mapL (P * exp (c • D)) p +
      mapL P ((1 - p) * exp (c • S.L₁)) + mapL (1 - P) (exp (c • S.L₀))) *
    mapL P (1 : RegOp)) (x ⊗ₜ[ℂ] S.e) = _
  rw [add_mul, add_mul, ← mapL_mul, ← mapL_mul, ← mapL_mul]
  simp [hm, hP.one_sub_mul_self, hP.isIdempotentElem.eq, he,
    S.exp_register_one_apply_e]

end CftAnyons.ReturnRegister
