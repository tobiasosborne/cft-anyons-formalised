/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcIsometryComp
public import CftAnyons.ForMathlib.FunctionalCalculusIntertwining
public import CftAnyons.Results.Limits.HeatFunctions.Trace

/-! # Continuous functions of the heats in a heat limit

The embedded heats are positive contractions converging in operator norm, so
continuous functions of them converge uniformly on compact families of
functions. For a function vanishing at `0`, a function of an embedded heat is
the embedding of the same function of the heat itself.
-/

@[expose] public section

open Filter Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- In a heat limit, `j_i g(X_i) j_i† → J g(X) J†` in operator norm, uniformly
for `g` in a compact set of continuous functions on `[0, 1]` vanishing at `0`.
`module: heat-functions.functions` -/
theorem HeatLimit.tendsto_cfc (P : HeatLimit l K G 𝓗) (𝒦 : Set C(Set.Icc (0 : ℝ) 1, ℂ))
    (h𝒦 : IsCompact 𝒦) (h0 : ∀ g ∈ 𝒦, g 0 = 0) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ g ∈ 𝒦,
      ‖(P.emb i).toContinuousLinearMap ∘L
            cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) (P.heat i) ∘L
            ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
          P.limitEmb.toContinuousLinearMap ∘L
            cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) P.limitHeat ∘L
            ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖ < ε := by
  set Y : ι → G →L[ℂ] G := fun i ↦ (P.emb i).toContinuousLinearMap ∘L P.heat i ∘L
    ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap with hYdef
  set Y₀ : G →L[ℂ] G := P.limitEmb.toContinuousLinearMap ∘L P.limitHeat ∘L
    ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap with hY₀def
  have hnorm : Tendsto (fun i ↦ ‖Y i - Y₀‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (by
      simpa only [hYdef, hY₀def] using P.tendsto_heat_and_trace.1)
  have hR : Tendsto (fun i ↦ ‖Y i ∘L (1 : G →L[ℂ] G) - (1 : G →L[ℂ] G) ∘L Y₀‖) l
      (𝓝 0) := by
    simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp] using hnorm
  have key := ContinuousLinearMap.eventually_norm_cfc_comp_sub_lt (fun i ↦ Y i)
    (fun i ↦ ContinuousLinearMap.nonneg_isometry_comp_adjoint (P.emb i) (P.heat_nonneg i))
    (fun i ↦ ContinuousLinearMap.isometry_comp_adjoint_le_one (P.emb i) (P.heat_le_one i))
    Y₀
    (ContinuousLinearMap.nonneg_isometry_comp_adjoint P.limitEmb P.limitHeat_nonneg)
    (ContinuousLinearMap.isometry_comp_adjoint_le_one P.limitEmb P.limitHeat_le_one)
    (fun _ ↦ (1 : G →L[ℂ] G)) ‖(1 : G →L[ℂ] G)‖ (.of_forall fun _ ↦ le_rfl) hR 𝒦 h𝒦
  intro ε hε
  filter_upwards [key ε hε] with i hi g hg
  have hfcont : Continuous (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) :=
    ((continuous_IccExtend_iff (h := zero_le_one)).2 g.continuous).comp
      Complex.continuous_re
  have hf0 : (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) 0 = 0 := by
    simp only [Complex.zero_re,
      Set.IccExtend_of_mem zero_le_one _ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)]
    exact h0 g hg
  have hcfc_i : cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) (Y i) =
      (P.emb i).toContinuousLinearMap ∘L
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) (P.heat i) ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap :=
    ContinuousLinearMap.cfc_isometry_comp_adjoint (P.emb i)
      (IsSelfAdjoint.of_nonneg (P.heat_nonneg i)) hfcont hf0
  have hcfc₀ : cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) Y₀ =
      P.limitEmb.toContinuousLinearMap ∘L
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) P.limitHeat ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap :=
    ContinuousLinearMap.cfc_isometry_comp_adjoint P.limitEmb
      (IsSelfAdjoint.of_nonneg P.limitHeat_nonneg) hfcont hf0
  have hi' : ‖cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) (Y i) ∘L
        (1 : G →L[ℂ] G) -
      (1 : G →L[ℂ] G) ∘L cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) Y₀‖ <
      ε := hi g hg
  simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp] at hi'
  rw [hcfc_i, hcfc₀] at hi'
  exact hi'

end CftAnyons
