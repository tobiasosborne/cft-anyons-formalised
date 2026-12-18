/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! # Measurable fields of linear isometric equivalences on L² -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace InnerProduct

namespace MeasureTheory.Lp

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem memLp_fibre (A : α → E ≃ₗᵢ[ℂ] F)
    (hA : StronglyMeasurable fun x ↦ (A x).toLinearIsometry.toContinuousLinearMap)
    (f : Lp E 2 μ) : MemLp (fun x ↦ A x (f x)) 2 μ :=
  (Lp.memLp f).congr_norm
    ((ContinuousLinearMap.apply ℂ F).flip.aestronglyMeasurable_comp₂
      hA.aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x ↦ (A x).norm_map (f x) |>.symm)

private noncomputable def fibreIso (A : α → E ≃ₗᵢ[ℂ] F)
    (hA : StronglyMeasurable fun x ↦ (A x).toLinearIsometry.toContinuousLinearMap) :
    Lp E 2 μ →ₗᵢ[ℂ] Lp F 2 μ where
  toFun f := (memLp_fibre A hA f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_fibre A hA (f + g)),
      MemLp.coeFn_toLp (memLp_fibre A hA f), MemLp.coeFn_toLp (memLp_fibre A hA g),
      Lp.coeFn_add f g, Lp.coeFn_add ((memLp_fibre A hA f).toLp _)
        ((memLp_fibre A hA g).toLp _)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅]
    change A x ((f + g) x) = _ + _
    rw [h₂, h₃, h₄, Pi.add_apply, map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_fibre A hA (c • f)),
      MemLp.coeFn_toLp (memLp_fibre A hA f), Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_fibre A hA f).toLp _)] with x h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₄]
    change A x ((c • f) x) = c • _
    rw [h₂, h₃]
    change A x (c • f x) = c • A x (f x)
    exact map_smul (A x) c (f x)
  norm_map' f := by
    change ‖(memLp_fibre A hA f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (memLp_fibre A hA f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f) (Filter.Eventually.of_forall fun x ↦ (A x).norm_map (f x))

private theorem measurable_inverse (A : α → E ≃ₗᵢ[ℂ] F)
    (hA : StronglyMeasurable fun x ↦ (A x).toLinearIsometry.toContinuousLinearMap) :
    StronglyMeasurable fun x ↦ (A x).symm.toLinearIsometry.toContinuousLinearMap := by
  convert ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable hA using 1
  funext x
  exact ((A x).adjoint_eq_symm).symm

/-- A strongly measurable family of isometric equivalences acts on square-integrable functions. -/
@[no_expose] noncomputable def pointwiseIsometryEquiv (A : α → E ≃ₗᵢ[ℂ] F)
    (hA : StronglyMeasurable fun x ↦ (A x).toLinearIsometry.toContinuousLinearMap) :
    Lp E 2 μ ≃ₗᵢ[ℂ] Lp F 2 μ :=
  LinearIsometryEquiv.ofSurjective (fibreIso A hA) fun f ↦ by
    let B := fun x ↦ (A x).symm
    let hB := measurable_inverse A hA
    refine ⟨fibreIso B hB f, ?_⟩
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_fibre A hA (fibreIso B hB f)),
      MemLp.coeFn_toLp (memLp_fibre B hB f)] with x hx hy
    change ((memLp_fibre A hA (fibreIso B hB f)).toLp _) x = f x
    rw [hx]
    change A x (((memLp_fibre B hB f).toLp _) x) = f x
    rw [hy]
    exact (A x).apply_symm_apply (f x)

/-- The induced equivalence acts fibrewise on representatives almost everywhere. -/
theorem coeFn_pointwiseIsometryEquiv (A : α → E ≃ₗᵢ[ℂ] F)
    (hA : StronglyMeasurable fun x ↦ (A x).toLinearIsometry.toContinuousLinearMap)
    (f : Lp E 2 μ) : pointwiseIsometryEquiv A hA f =ᵐ[μ] fun x ↦ A x (f x) :=
  MemLp.coeFn_toLp (memLp_fibre A hA f)

end MeasureTheory.Lp
