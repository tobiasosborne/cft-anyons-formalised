/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.HeatBands.Band
public import CftAnyons.Results.Limits.HeatBands.Convergence
public import CftAnyons.Results.Limits.HeatBands.LimitTail
public import CftAnyons.Results.Limits.HeatFunctions
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The stage trace tails in a heat limit

At a regular threshold the stage trace tails converge to the tail of the
limit: the trace of the stage heat converges by `heat-functions`, and the
trace of the banded part converges because its conjugates by the comparison
isometries converge in operator norm with ranges in a fixed finite
dimension bound. The stage tail is monotone in the threshold, so one small
regular threshold from the limit tail estimate controls all smaller ones.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

private theorem adjoint_toContinuousLinearMap_apply'' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →ₗᵢ[ℂ] F) (y : E) :
    ContinuousLinearMap.adjoint V.toContinuousLinearMap (V.toContinuousLinearMap y) = y := by
  have h := DFunLike.congr_fun (LinearIsometry.adjoint_comp_self V) y
  rwa [ContinuousLinearMap.comp_apply] at h

private theorem isometry_comp_comp_eq_mul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →ₗᵢ[ℂ] F) (S T : E →L[ℂ] E) :
    V.toContinuousLinearMap ∘L (S ∘L T) ∘L
        ContinuousLinearMap.adjoint V.toContinuousLinearMap =
      (V.toContinuousLinearMap ∘L S ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap) *
        (V.toContinuousLinearMap ∘L T ∘L
          ContinuousLinearMap.adjoint V.toContinuousLinearMap) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
    adjoint_toContinuousLinearMap_apply'']

/-- Step <1>15: the stage trace tail decreases as the threshold decreases. -/
private theorem trace_tail_le_of_le (P : HeatLimit l K G 𝓗) (i : ι) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) :
    (LinearMap.trace ℂ (K i)
        ((P.heat i ∘L (1 - energyBand (P.heat i) r) : K i →L[ℂ] K i) :
          K i →ₗ[ℂ] K i)).re ≤
      (LinearMap.trace ℂ (K i)
        ((P.heat i ∘L (1 - energyBand (P.heat i) s) : K i →L[ℂ] K i) :
          K i →ₗ[ℂ] K i)).re :=
  trace_comp_one_sub_energyBand_le_of_le (P.heat_nonneg i) (P.heat_le_one i) hr hrs
    (continuousOn_indicator_heat P i hr) (continuousOn_indicator_heat P i (hr.trans_le hrs))

/-- Step <1>14: at a regular threshold `s`, the stage trace tails converge
to the extended trace norm of the limit tail. -/
private theorem tendsto_trace_tail_at (P : HeatLimit l K G 𝓗) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hreg : s ∉ spectrum ℝ P.limitHeat) :
    Tendsto (fun i ↦ (LinearMap.trace ℂ (K i)
        ((P.heat i ∘L (1 - energyBand (P.heat i) s) : K i →L[ℂ] K i) :
          K i →ₗ[ℂ] K i)).re) l
      (𝓝 (extendedTraceNorm
        (P.limitHeat ∘L (1 - energyBand P.limitHeat s))).toReal) := by
  classical
  obtain ⟨w𝓗, b, -⟩ := exists_hilbertBasis ℂ 𝓗
  obtain ⟨wG, c, -⟩ := exists_hilbertBasis ℂ G
  have hχX := continuousOn_indicator_limitHeat P hs0
  have hXPpos : 0 ≤ P.limitHeat ∘L energyBand P.limitHeat s :=
    nonneg_comp_energyBand P.limitHeat_nonneg P.limitHeat_le_one hχX
  have hYpos : 0 ≤ P.limitHeat ∘L (1 - energyBand P.limitHeat s) :=
    nonneg_comp_one_sub_energyBand P.limitHeat_nonneg P.limitHeat_le_one hχX
  have hXadd : P.limitHeat ∘L energyBand P.limitHeat s +
      P.limitHeat ∘L (1 - energyBand P.limitHeat s) = P.limitHeat := by
    ext x
    simp
  have hsplit : extendedTraceNorm P.limitHeat =
      extendedTraceNorm (P.limitHeat ∘L energyBand P.limitHeat s) +
        extendedTraceNorm (P.limitHeat ∘L (1 - energyBand P.limitHeat s)) := by
    rw [extendedTraceNorm_eq_tsum P.limitHeat P.limitHeat_nonneg b,
      extendedTraceNorm_eq_tsum _ hXPpos b, extendedTraceNorm_eq_tsum _ hYpos b,
      ← tsum_add]
    refine tsum_congr fun n ↦ ?_
    have hinner : ⟪b n, P.limitHeat (b n)⟫_ℂ =
        ⟪b n, (P.limitHeat ∘L energyBand P.limitHeat s) (b n)⟫_ℂ +
          ⟪b n, (P.limitHeat ∘L (1 - energyBand P.limitHeat s)) (b n)⟫_ℂ := by
      rw [← inner_add_right, ← add_apply, hXadd]
    rw [eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm,
      (norm_inner_self_of_nonneg _ P.limitHeat_nonneg _).1,
      (norm_inner_self_of_nonneg _ hXPpos _).1,
      (norm_inner_self_of_nonneg _ hYpos _).1, hinner, Complex.add_re,
      ENNReal.ofReal_add (norm_inner_self_of_nonneg _ hXPpos _).2.1
        (norm_inner_self_of_nonneg _ hYpos _).2.1]
  have hXPfin : extendedTraceNorm (P.limitHeat ∘L energyBand P.limitHeat s) ≠ ⊤ :=
    ne_top_of_le_ne_top P.extendedTraceNorm_limitHeat_ne_top (by
      rw [hsplit]; exact le_self_add)
  have hYfin : extendedTraceNorm (P.limitHeat ∘L (1 - energyBand P.limitHeat s)) ≠ ⊤ :=
    ne_top_of_le_ne_top P.extendedTraceNorm_limitHeat_ne_top (by
      rw [hsplit]; exact le_add_self)
  have hsplitR : (extendedTraceNorm P.limitHeat).toReal =
      (extendedTraceNorm (P.limitHeat ∘L energyBand P.limitHeat s)).toReal +
        (extendedTraceNorm (P.limitHeat ∘L (1 - energyBand P.limitHeat s))).toReal := by
    rw [hsplit, ENNReal.toReal_add hXPfin hYfin]
  have hAi : ∀ i, (P.emb i).toContinuousLinearMap ∘L
        (P.heat i ∘L energyBand (P.heat i) s) ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap =
      ((P.emb i).toContinuousLinearMap ∘L P.heat i ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) *
        ((P.emb i).toContinuousLinearMap ∘L energyBand (P.heat i) s ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) :=
    fun i ↦ isometry_comp_comp_eq_mul _ _ _
  have hA0 : P.limitEmb.toContinuousLinearMap ∘L
        (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap =
      (P.limitEmb.toContinuousLinearMap ∘L P.limitHeat ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) *
        (P.limitEmb.toContinuousLinearMap ∘L energyBand P.limitHeat s ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) :=
    isometry_comp_comp_eq_mul _ _ _
  have htend_A : Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap ∘L
        (P.heat i ∘L energyBand (P.heat i) s) ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) l
      (𝓝 (P.limitEmb.toContinuousLinearMap ∘L
        (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap)) := by
    rw [hA0]
    exact ((P.tendsto_heat_and_trace.1).mul
      (P.tendsto_energyBand s hs0 hs1 hreg).1).congr fun i ↦ (hAi i).symm
  have hTband : ∀ i, extendedTraceNorm (P.heat i ∘L energyBand (P.heat i) s) ≠ ⊤ := by
    intro i
    refine ne_top_of_le_ne_top ?_ (extendedTraceNorm_le_finrank_mul _)
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_of_lt eNorm_lt_top)
  have hτAi : ∀ i, (∑' n, ⟪c n, ((P.emb i).toContinuousLinearMap ∘L
        (P.heat i ∘L energyBand (P.heat i) s) ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) (c n)⟫_ℂ) =
      LinearMap.trace ℂ (K i)
        ((P.heat i ∘L energyBand (P.heat i) s : K i →L[ℂ] K i) : K i →ₗ[ℂ] K i) := by
    intro i
    rw [(summable_inner_of_extendedTraceNorm _ (hTband i)
      (stdOrthonormalBasis ℂ (K i)).toHilbertBasis (P.emb i) c).2.2.2, tsum_fintype]
    have hcoe : ∀ n, (stdOrthonormalBasis ℂ (K i)).toHilbertBasis n =
        stdOrthonormalBasis ℂ (K i) n :=
      fun n ↦ congrFun (OrthonormalBasis.coe_toHilbertBasis _) n
    rw [Finset.sum_congr rfl (fun n _ ↦ by rw [hcoe n] :
      ∀ n ∈ Finset.univ, ⟪(stdOrthonormalBasis ℂ (K i)).toHilbertBasis n,
        (P.heat i ∘L energyBand (P.heat i) s)
          ((stdOrthonormalBasis ℂ (K i)).toHilbertBasis n)⟫_ℂ =
        ⟪stdOrthonormalBasis ℂ (K i) n,
          (P.heat i ∘L energyBand (P.heat i) s) (stdOrthonormalBasis ℂ (K i) n)⟫_ℂ)]
    exact (LinearMap.trace_eq_sum_inner _ _).symm
  have hkeyX := summable_inner_of_extendedTraceNorm
    (P.limitHeat ∘L energyBand P.limitHeat s) hXPfin b P.limitEmb c
  have hτA : (∑' n, ⟪c n, (P.limitEmb.toContinuousLinearMap ∘L
        (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) (c n)⟫_ℂ) =
      ((extendedTraceNorm (P.limitHeat ∘L energyBand P.limitHeat s)).toReal : ℂ) := by
    have hz : ∀ n, ⟪b n, (P.limitHeat ∘L energyBand P.limitHeat s) (b n)⟫_ℂ =
        ((⟪b n, (P.limitHeat ∘L energyBand P.limitHeat s) (b n)⟫_ℂ).re : ℂ) := by
      intro n
      have him := (norm_inner_self_of_nonneg _ hXPpos (b n)).2.2
      exact Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact him)
    have hsummre : Summable (fun n ↦
        (⟪b n, (P.limitHeat ∘L energyBand P.limitHeat s) (b n)⟫_ℂ).re) :=
      Complex.summable_ofReal.mp (hkeyX.1.congr hz)
    have htoReal : (∑' n, (⟪b n, (P.limitHeat ∘L energyBand P.limitHeat s) (b n)⟫_ℂ).re) =
        (extendedTraceNorm (P.limitHeat ∘L energyBand P.limitHeat s)).toReal := by
      have h := extendedTraceNorm_eq_tsum _ hXPpos b
      have hterm : ∀ n, ‖⟪b n, (P.limitHeat ∘L energyBand P.limitHeat s) (b n)⟫_ℂ‖ₑ =
          ENNReal.ofReal (⟪b n, (P.limitHeat ∘L energyBand P.limitHeat s) (b n)⟫_ℂ).re := by
        intro n
        rw [eNorm_eq_ofReal_norm, (norm_inner_self_of_nonneg _ hXPpos _).1]
      rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ (norm_inner_self_of_nonneg _ hXPpos _).2.1) hsummre] at h
      rw [h]
      exact (ENNReal.toReal_ofReal (tsum_nonneg fun n ↦
        (norm_inner_self_of_nonneg _ hXPpos _).2.1)).symm
    rw [hkeyX.2.2.2, tsum_congr hz, ← Complex.ofReal_tsum, htoReal]
  set d : ℕ := Module.finrank ℂ
    (LinearMap.range (energyBand P.limitHeat s : 𝓗 →ₗ[ℂ] 𝓗)) with hddef
  have hfindim_Pb : FiniteDimensional ℂ
      (LinearMap.range (energyBand P.limitHeat s).toLinearMap) :=
    (finite_spectrum_of_extendedTraceNorm P.limitHeat P.limitHeat_nonneg
      P.limitHeat_le_one P.extendedTraceNorm_limitHeat_ne_top s hs0).2 hreg
  have hev_bound : ∀ᶠ i in l,
      ‖(∑' n, ⟪c n, ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) (c n)⟫_ℂ) -
        ∑' n, ⟪c n, (P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) (c n)⟫_ℂ‖ ≤
      ((2 * d : ℕ) : ℝ) * ‖(P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
        P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖ := by
    filter_upwards [(P.tendsto_energyBand s hs0 hs1 hreg).2] with i hrank_i
    have hle : LinearMap.range ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
        P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap ≤
        LinearMap.range ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap).toLinearMap ⊔
        LinearMap.range (P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap := by
      have h2 : ((P.emb i).toContinuousLinearMap ∘L
            (P.heat i ∘L energyBand (P.heat i) s) ∘L
            ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
          P.limitEmb.toContinuousLinearMap ∘L
            (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
            ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap =
          ((P.emb i).toContinuousLinearMap ∘L
            (P.heat i ∘L energyBand (P.heat i) s) ∘L
            ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap).toLinearMap +
          (-(P.limitEmb.toContinuousLinearMap ∘L
            (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
            ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap)).toLinearMap := by
        ext x
        simp [sub_eq_add_neg]
      have hneg : LinearMap.range
          (-(P.limitEmb.toContinuousLinearMap ∘L
            (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
            ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap)).toLinearMap =
          LinearMap.range (P.limitEmb.toContinuousLinearMap ∘L
            (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
            ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
        · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
      rw [h2]
      exact (LinearMap.range_add_le _ _).trans (sup_le_sup_left hneg.le _)
    have hfindim_XPb : FiniteDimensional ℂ
        (LinearMap.range (P.limitHeat ∘L energyBand P.limitHeat s).toLinearMap) := by
      have := hfindim_Pb
      exact Submodule.finiteDimensional_of_le
        (range_comp_energyBand_le P.limitHeat_nonneg hχX)
    have : FiniteDimensional ℂ
        (LinearMap.range ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap).toLinearMap) :=
      LinearIsometry.finiteDimensional_range_toContinuousLinearMap_comp_adjoint _ _
    have : FiniteDimensional ℂ
        (LinearMap.range (P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap) := by
      have := hfindim_XPb
      exact LinearIsometry.finiteDimensional_range_toContinuousLinearMap_comp_adjoint _ _
    have : FiniteDimensional ℂ (LinearMap.range
        ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
        P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap) :=
      Submodule.finiteDimensional_of_le hle
    have e1 : Module.finrank ℂ (LinearMap.range ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap).toLinearMap) ≤ d := by
      rw [LinearIsometry.finrank_range_toContinuousLinearMap_comp_adjoint]
      exact (Submodule.finrank_mono (range_comp_energyBand_le (P.heat_nonneg i)
        (continuousOn_indicator_heat P i hs0))).trans_eq hrank_i
    have e2 : Module.finrank ℂ (LinearMap.range (P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap) ≤ d := by
      rw [LinearIsometry.finrank_range_toContinuousLinearMap_comp_adjoint]
      exact Submodule.finrank_mono (range_comp_energyBand_le P.limitHeat_nonneg hχX)
    have hfinrankD : Module.finrank ℂ (LinearMap.range
        ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
        P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap) ≤
        2 * d := by
      have esup := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap).toLinearMap)
        (LinearMap.range (P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).toLinearMap)
      have hmono := Submodule.finrank_mono hle
      omega
    have hDfin : extendedTraceNorm ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
        P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (extendedTraceNorm_le_finrank_mul _)
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_of_lt eNorm_lt_top)
    have hτD := (summable_inner_of_extendedTraceNorm _ hDfin c LinearIsometry.id c).2.1
    have hτsplit : (∑' n, ⟪c n, ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
        P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) (c n)⟫_ℂ) =
        (∑' n, ⟪c n, ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) (c n)⟫_ℂ) -
        ∑' n, ⟪c n, (P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) (c n)⟫_ℂ := by
      have hterm : ∀ n, ⟪c n, ((P.emb i).toContinuousLinearMap ∘L
            (P.heat i ∘L energyBand (P.heat i) s) ∘L
            ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
          P.limitEmb.toContinuousLinearMap ∘L
            (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
            ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) (c n)⟫_ℂ =
          ⟪c n, ((P.emb i).toContinuousLinearMap ∘L
            (P.heat i ∘L energyBand (P.heat i) s) ∘L
            ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) (c n)⟫_ℂ -
          ⟪c n, (P.limitEmb.toContinuousLinearMap ∘L
            (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
            ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) (c n)⟫_ℂ := by
        intro n
        rw [sub_apply, inner_sub_right]
      rw [tsum_congr hterm]
      exact (((summable_inner_of_extendedTraceNorm _ (hTband i)
          (stdOrthonormalBasis ℂ (K i)).toHilbertBasis (P.emb i)
          c).2.2.1.hasSum.sub hkeyX.2.2.1.hasSum).tsum_eq)
    have hle_e : ‖(∑' n, ⟪c n, ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) (c n)⟫_ℂ) -
        ∑' n, ⟪c n, (P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) (c n)⟫_ℂ‖ₑ ≤
        ((2 * d : ℕ) : ℝ≥0∞) * ‖(P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
        P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖ₑ := by
      rw [← hτsplit]
      refine (hτD.trans (extendedTraceNorm_le_finrank_mul _)).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfinrankD) bot_le
    rw [eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle_e
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_e
  have htend_norm : Tendsto (fun i ↦ ‖(∑' n, ⟪c n, ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) (c n)⟫_ℂ) -
        ∑' n, ⟪c n, (P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) (c n)⟫_ℂ‖)
      l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_bound ?_
    have h0 : Tendsto (fun i ↦ ‖(P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
        P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖) l (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp htend_A
    have hmul := h0.const_mul ((2 * d : ℕ) : ℝ)
    rwa [mul_zero] at hmul
  have htend_τ : Tendsto (fun i ↦ ∑' n, ⟪c n, ((P.emb i).toContinuousLinearMap ∘L
          (P.heat i ∘L energyBand (P.heat i) s) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) (c n)⟫_ℂ) l
      (𝓝 (∑' n, ⟪c n, (P.limitEmb.toContinuousLinearMap ∘L
          (P.limitHeat ∘L energyBand P.limitHeat s) ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) (c n)⟫_ℂ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  have htend_trband : Tendsto (fun i ↦
        (LinearMap.trace ℂ (K i)
          ((P.heat i ∘L energyBand (P.heat i) s : K i →L[ℂ] K i) :
            K i →ₗ[ℂ] K i)).re) l
      (𝓝 (extendedTraceNorm (P.limitHeat ∘L energyBand P.limitHeat s)).toReal) := by
    have hτ : Tendsto (fun i ↦ LinearMap.trace ℂ (K i)
          ((P.heat i ∘L energyBand (P.heat i) s : K i →L[ℂ] K i) :
            K i →ₗ[ℂ] K i)) l
        (𝓝 ((extendedTraceNorm
          (P.limitHeat ∘L energyBand P.limitHeat s)).toReal : ℂ)) := by
      rw [← hτA]
      exact htend_τ.congr fun i ↦ hτAi i
    have hre := (Complex.continuous_re.tendsto _).comp hτ
    rwa [Complex.ofReal_re] at hre
  have hsplit_i : ∀ i, (LinearMap.trace ℂ (K i)
        ((P.heat i ∘L (1 - energyBand (P.heat i) s) : K i →L[ℂ] K i) :
          K i →ₗ[ℂ] K i)).re =
      (LinearMap.trace ℂ (K i) ((P.heat i : K i →L[ℂ] K i) : K i →ₗ[ℂ] K i)).re -
        (LinearMap.trace ℂ (K i)
          ((P.heat i ∘L energyBand (P.heat i) s : K i →L[ℂ] K i) :
            K i →ₗ[ℂ] K i)).re := by
    intro i
    have hop : P.heat i ∘L (1 - energyBand (P.heat i) s) =
        P.heat i - P.heat i ∘L energyBand (P.heat i) s := by
      ext x
      simp
    have htr : LinearMap.trace ℂ (K i)
          ((P.heat i ∘L (1 - energyBand (P.heat i) s) : K i →L[ℂ] K i) :
            K i →ₗ[ℂ] K i) =
        LinearMap.trace ℂ (K i) ((P.heat i : K i →L[ℂ] K i) : K i →ₗ[ℂ] K i) -
          LinearMap.trace ℂ (K i)
            ((P.heat i ∘L energyBand (P.heat i) s : K i →L[ℂ] K i) :
              K i →ₗ[ℂ] K i) := by
      rw [hop]
      exact map_sub _ _ _
    rw [htr, Complex.sub_re]
  have hsub := P.tendsto_heat_and_trace.2.sub htend_trband
  rw [show (extendedTraceNorm P.limitHeat).toReal -
        (extendedTraceNorm (P.limitHeat ∘L energyBand P.limitHeat s)).toReal =
      (extendedTraceNorm (P.limitHeat ∘L (1 - energyBand P.limitHeat s))).toReal by
    linarith] at hsub
  exact hsub.congr fun i ↦ (hsplit_i i).symm

/-- For every `ε > 0` there is a threshold `r₀ ∈ (0, 1]` such that at every
smaller positive threshold the stage trace tails are eventually at most `ε`.
`module: heat-bands.tail` -/
theorem HeatLimit.trace_tail (P : HeatLimit l K G 𝓗) (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ r ∈ Set.Ioc 0 r₀, ∀ᶠ i in l,
      (LinearMap.trace ℂ (K i)
        ((P.heat i ∘L (1 - energyBand (P.heat i) r) : K i →L[ℂ] K i) :
          K i →ₗ[ℂ] K i)).re ≤ ε := by
  obtain ⟨s, hsIoc, hsreg, htail_lt⟩ := exists_extendedTraceNorm_tail_lt P.limitHeat
    P.limitHeat_nonneg P.limitHeat_le_one P.extendedTraceNorm_limitHeat_ne_top
    (ε / 2) (half_pos hε)
  have htoReal : (extendedTraceNorm
      (P.limitHeat ∘L (1 - energyBand P.limitHeat s))).toReal < ε / 2 := by
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_lt htail_lt)
      ENNReal.ofReal_ne_top).mpr htail_lt
    rwa [ENNReal.toReal_ofReal (half_pos hε).le] at h
  have htend := tendsto_trace_tail_at P hsIoc.1 hsIoc.2 hsreg
  have hev : ∀ᶠ i in l, (LinearMap.trace ℂ (K i)
        ((P.heat i ∘L (1 - energyBand (P.heat i) s) : K i →L[ℂ] K i) :
          K i →ₗ[ℂ] K i)).re < ε :=
    htend.eventually (Iio_mem_nhds (by linarith))
  refine ⟨s, hsIoc, fun r hr ↦ ?_⟩
  filter_upwards [hev] with i hi
  exact (trace_tail_le_of_le P i hr.1 hr.2).trans hi.le

end CftAnyons
