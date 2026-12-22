/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.LpIndicatorCLM
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! # Weighted composition operators on `L²`

A map `τ` and a weight `w` with `∫ |w|² (F ∘ τ) dμ = ∫ F dν` for every `F ≥ 0` give the isometry
`f ↦ w • (f ∘ τ)` from `L²(ν)` to `L²(μ)`. This is the operator form of a change of variables.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α β E 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {τ : α → β} {w : α → 𝕜}

private theorem eLpNorm_weightedComp (hτ : QuasiMeasurePreserving τ μ ν)
    (hw : AEStronglyMeasurable w μ)
    (h : ∀ F : β → ℝ≥0∞, Measurable F → ∫⁻ x, ‖w x‖ₑ ^ 2 * F (τ x) ∂μ = ∫⁻ y, F y ∂ν) {f : β → E}
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm (fun x ↦ w x • f (τ x)) 2 μ = eLpNorm f 2 ν := by
  have hF : AEMeasurable (fun y ↦ ‖f y‖ₑ ^ 2) ν := hf.eNorm.pow_const 2
  have hg : AEStronglyMeasurable (fun x ↦ w x • f (τ x)) μ :=
    hw.smul (hf.comp_quasiMeasurePreserving hτ)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, eNorm_smul, mul_pow]
  congr 1
  rw [lintegral_congr_ae hF.ae_eq_mk, ← h _ hF.measurable_mk]
  apply lintegral_congr_ae
  filter_upwards [hτ.ae hF.ae_eq_mk] with x hx
  rw [hx]

private theorem memLp_weightedComp (hτ : QuasiMeasurePreserving τ μ ν)
    (hw : AEStronglyMeasurable w μ)
    (h : ∀ F : β → ℝ≥0∞, Measurable F → ∫⁻ x, ‖w x‖ₑ ^ 2 * F (τ x) ∂μ = ∫⁻ y, F y ∂ν)
    (f : Lp E 2 ν) : MemLp (fun x ↦ w x • f (τ x)) 2 μ :=
  (eLpNorm_weightedComp hτ hw h (Lp.aestronglyMeasurable f)).trans_lt (Lp.eLpNorm_lt_top f)

/-- The isometry `f ↦ w • (f ∘ τ)` of a change of variables `τ` with weight `w`. -/
@[no_expose] noncomputable def weightedComp (hτ : QuasiMeasurePreserving τ μ ν)
    (hw : AEStronglyMeasurable w μ)
    (h : ∀ F : β → ℝ≥0∞, Measurable F → ∫⁻ x, ‖w x‖ₑ ^ 2 * F (τ x) ∂μ = ∫⁻ y, F y ∂ν) :
    Lp E 2 ν →ₗᵢ[𝕜] Lp E 2 μ where
  toFun f := (memLp_weightedComp hτ hw h f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [hτ.ae (Lp.coeFn_add f g)] with x hx
    rw [hx, Pi.add_apply, Pi.add_apply, smul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [hτ.ae (Lp.coeFn_smul c f)] with x hx
    rw [hx, Pi.smul_apply, Pi.smul_apply, smul_comm]
  norm_map' f := by
    change ‖(memLp_weightedComp hτ hw h f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_weightedComp hτ hw h (Lp.aestronglyMeasurable f)]

/-- The isometry acts on representatives by `w • (f ∘ τ)` almost everywhere. -/
theorem coeFn_weightedComp (hτ : QuasiMeasurePreserving τ μ ν)
    (hw : AEStronglyMeasurable w μ)
    (h : ∀ F : β → ℝ≥0∞, Measurable F → ∫⁻ x, ‖w x‖ₑ ^ 2 * F (τ x) ∂μ = ∫⁻ y, F y ∂ν)
    (f : Lp E 2 ν) : weightedComp hτ hw h f =ᵐ[μ] fun x ↦ w x • f (τ x) :=
  MemLp.coeFn_toLp (memLp_weightedComp hτ hw h f)

/-- The isometry carries the multiplication by the indicator of a set to the multiplication by the
indicator of its preimage. -/
theorem weightedComp_indicatorCLM (hτ : QuasiMeasurePreserving τ μ ν)
    (hw : AEStronglyMeasurable w μ)
    (h : ∀ F : β → ℝ≥0∞, Measurable F → ∫⁻ x, ‖w x‖ₑ ^ 2 * F (τ x) ∂μ = ∫⁻ y, F y ∂ν)
    {s : Set β} (hs : MeasurableSet s) (hs' : MeasurableSet (τ ⁻¹' s)) (f : Lp E 2 ν) :
    weightedComp hτ hw h (indicatorCLM 𝕜 hs f) =
      indicatorCLM 𝕜 hs' (weightedComp hτ hw h f) := by
  classical
  apply Lp.ext
  filter_upwards [coeFn_weightedComp hτ hw h (indicatorCLM 𝕜 hs f), coeFn_weightedComp hτ hw h f,
    hτ.ae (coeFn_indicatorCLM 𝕜 hs f), coeFn_indicatorCLM 𝕜 hs' (weightedComp hτ hw h f)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄, Set.indicator_apply, Set.indicator_apply, h₂]
  simp only [Set.mem_preimage, smul_ite, smul_zero]

end MeasureTheory.Lp
