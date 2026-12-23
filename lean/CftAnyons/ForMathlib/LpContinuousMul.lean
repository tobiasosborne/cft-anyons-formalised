/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-! # Multiplication of square integrable functions by continuous functions -/

@[expose] public section

open MeasureTheory

/-- On a compact space with a finite measure the continuous functions act on the square integrable
functions by multiplication. The action is unital, multiplicative and additive, and the complex
conjugate of a function acts by the adjoint. -/
theorem ContinuousMap.exists_mul_Lp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopologyEither X ℂ] (μ : Measure X)
    [IsFiniteMeasure μ] :
    ∃ M : C(X, ℂ) → Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ, (∀ m f, M m f =ᵐ[μ] fun t ↦ m t * f t) ∧
      (∀ f, M 1 f = f) ∧ (∀ m m' f, M (m * m') f = M m (M m' f)) ∧
      (∀ m m' f, M (m + m') f = M m f + M m' f) ∧
      ∀ m m' f g, (∀ t, starRingEnd ℂ (m t) = m' t) →
        inner ℂ (M m f) g = inner ℂ f (M m' g) := by
  have hmem (m : C(X, ℂ)) (f : Lp ℂ 2 μ) : MemLp (fun t ↦ m t * f t) 2 μ :=
    (Lp.memLp f).of_le_mul (c := ‖m‖)
      (m.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (.of_forall fun t ↦ by rw [norm_mul]; gcongr; exact m.norm_coe_le_norm t)
  let M (m : C(X, ℂ)) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun f := (hmem m f).toLp
      map_add' f g := Lp.ext <| by
        filter_upwards [(hmem m (f + g)).coeFn_toLp, (hmem m f).coeFn_toLp, (hmem m g).coeFn_toLp,
          Lp.coeFn_add (hmem m f).toLp (hmem m g).toLp, Lp.coeFn_add f g] with t h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, Pi.add_apply, mul_add]
      map_smul' c f := Lp.ext <| by
        filter_upwards [(hmem m (c • f)).coeFn_toLp, (hmem m f).coeFn_toLp,
          Lp.coeFn_smul c (hmem m f).toLp, Lp.coeFn_smul c f] with t h₁ h₂ h₃ h₄
        rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂, h₄, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
  have hM (m f) : M m f =ᵐ[μ] fun t ↦ m t * f t := (hmem m f).coeFn_toLp
  refine ⟨M, hM, fun f ↦ Lp.ext ?_, fun m m' f ↦ Lp.ext ?_, fun m m' f ↦ Lp.ext ?_,
    fun m m' f g h ↦ ?_⟩
  · filter_upwards [hM 1 f] with t h
    rw [h, ContinuousMap.one_apply, one_mul]
  · filter_upwards [hM (m * m') f, hM m (M m' f), hM m' f] with t h₁ h₂ h₃
    rw [h₁, h₂, h₃, ContinuousMap.mul_apply, mul_assoc]
  · filter_upwards [hM (m + m') f, hM m f, hM m' f, Lp.coeFn_add (M m f) (M m' f)]
      with t h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, ContinuousMap.add_apply, add_mul]
  · rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hM m f, hM m' g] with t h₁ h₂
    rw [h₁, h₂]
    simp only [RCLike.inner_apply, map_mul, h]
    ring
