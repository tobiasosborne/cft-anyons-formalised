/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitaryFusion.Trace

/-! # The trace and the trace form of the unit object -/

@[expose] public section

universe v u

open scoped CategoryTheory.DaggerCategory

namespace CategoryTheory.ExactPairing

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- For the pairing of the unit with itself by unitors, the trace of an endomorphism of the unit is
that endomorphism. `db: standard-solution` -/
theorem trace_unitPairing (f : 𝟙_ C ⟶ 𝟙_ C) :
    @trace C _ _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit f = f := by
  change (ρ_ (𝟙_ C)).hom† ≫ (𝟙_ C) ◁ f ≫ (ρ_ (𝟙_ C)).hom = f
  rw [← unitors_equal, DaggerCategory.dagger_leftUnitor_hom, leftUnitor_naturality]
  simp

/-- The identity of the unit object has norm one in the trace form of every standard pairing of the
unit with itself. `db: standard-solution` -/
theorem traceForm_id_unit [ExactPairing (𝟙_ C) (𝟙_ C)] [IsStandard (𝟙_ C) (𝟙_ C)] :
    traceForm (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) = 1 := by
  let x := unitScalar ((λ_ (𝟙_ C)).inv ≫ ε_ (𝟙_ C) (𝟙_ C))
  let y := unitScalar (η_ (𝟙_ C) (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom)
  have hε : ε_ (𝟙_ C) (𝟙_ C) = x • (λ_ (𝟙_ C)).hom := by
    rw [← Category.comp_id (λ_ (𝟙_ C)).hom, ← Linear.comp_smul, unitScalar_smul_id]
    simp
  have hη : η_ (𝟙_ C) (𝟙_ C) = y • (λ_ (𝟙_ C)).inv := by
    rw [← Category.id_comp (λ_ (𝟙_ C)).inv, ← Linear.smul_comp, unitScalar_smul_id]
    simp
  have hxy : x * y = 1 := by
    have h := evaluation_coevaluation (𝟙_ C) (𝟙_ C)
    rw [hε, hη] at h
    have h' : (x * y) • 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) := by
      have hc : (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
          𝟙_ C ◁ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv := by monoidal
      simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul, smul_smul, hc] at h
      have h₂ := congrArg (fun f ↦ (λ_ (𝟙_ C)).inv ≫ f ≫ (ρ_ (𝟙_ C)).hom) h
      simpa [mul_comm] using h₂
    simpa using congrArg unitScalar h'
  have h₁ : trace (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = (star x * x) • 𝟙 (𝟙_ C) := by
    simp [trace, hε, smul_smul, mul_comm]
  have h₂ : trace (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = (y * star y) • 𝟙 (𝟙_ C) := by
    rw [IsStandard.trace_eq]
    simp [hη, smul_smul, mul_comm]
  have h₃ : star x * x = y * star y := by
    simpa using congrArg unitScalar (h₁.symm.trans h₂)
  have h₄ : (star x * x) * (star x * x) = 1 := by
    nth_rw 2 [h₃]
    calc _ = star (x * y) * (x * y) := by rw [star_mul]; ring
      _ = 1 := by simp [hxy]
  have h₅ : star x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [traceForm, DaggerCategory.dagger_id, Category.comp_id, h₁, map_smul, unitScalar_id,
    smul_eq_mul, mul_one]
  rw [h₅] at h₄ ⊢
  norm_cast at h₄ ⊢
  nlinarith [sq_nonneg ‖x‖]

end CategoryTheory.ExactPairing
