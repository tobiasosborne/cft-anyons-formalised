/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HasWeakLimit
public import CftAnyons.Defs.NoEscape
public import CftAnyons.ForMathlib.ContinuousLinearMapBounds
public import CftAnyons.ForMathlib.FiniteRankWeakLimit
public import CftAnyons.ForMathlib.IndicatorCfc
public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import CftAnyons.Results.Limits.HeatBands
public import CftAnyons.Results.Limits.HeatFunctions

/-! # No escape to high energy gives full output convergence

A bounded family of probes on a heat limit with a weak physical limit `b` that does not escape to
high energy converges to `b` in full output. Full output convergence holds if and only if `B_i`,
`B_i† B_i` and `B_i B_i†` have the weak physical limits `b`, `b† b` and `b b†`. Both hold along
every filter.

The low energy bands of the limit heat exhaust every vector. Applied to the input `ξ` and to the
output `c ξ`, this gives one band that nearly contains both; bands converge in norm, and a band of
finite rank turns the weak limit into a norm limit.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- Step <1>6: matrix elements of `j S† T j†`. -/
private theorem inner_emb_adjoint_comp (P : HeatLimit l K G 𝓗) (i : ι) (S T : K i →L[ℂ] K i)
    (y z : G) :
    ⟪z, (P.emb i).toContinuousLinearMap (ContinuousLinearMap.adjoint S (T
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap y)))⟫_ℂ =
      ⟪(P.emb i).toContinuousLinearMap
          (S (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap z)),
        (P.emb i).toContinuousLinearMap
          (T (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap y))⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  exact ((P.emb i).inner_map_map _ _).symm

/-- Step <1>9: the adjoints have the adjoint weak limit. -/
private theorem hasWeakLimit_adjoint {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗} (h : P.HasWeakLimit C c) :
    P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (C i)) (ContinuousLinearMap.adjoint c) := by
  intro ξ η
  have h1 := (Complex.continuous_conj.tendsto _).comp (h η ξ)
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right] at h1
  refine h1.congr fun i ↦ ?_
  rw [Function.comp_apply, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Step <1>10: full output for one family is the convergence of the outputs and of the adjoint
outputs. -/
private theorem fullOutput_unit_iff (P : HeatLimit l K G 𝓗) (B : ∀ i, K i →L[ℂ] K i)
    (hB : ∃ M : ℝ, ∀ i, ‖B i‖ ≤ M) (b : 𝓗 →L[ℂ] 𝓗) :
    P.FullOutput (Θ := Unit) (fun _ ↦ B) (fun _ ↦ b) ↔
      (∀ ξ, Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap (B i
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ)))) l
        (𝓝 (P.limitEmb.toContinuousLinearMap (b ξ)))) ∧
      ∀ ξ, Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap (ContinuousLinearMap.adjoint (B i)
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ)))) l
        (𝓝 (P.limitEmb.toContinuousLinearMap (ContinuousLinearMap.adjoint b ξ))) := by
  simp only [Metric.tendsto_nhds, dist_eq_norm]
  constructor
  · exact fun h ↦ ⟨fun ξ ε hε ↦ (h.tendsto ξ ε hε).mono fun i hi ↦ hi (),
      fun ξ ε hε ↦ (h.tendsto_adjoint ξ ε hε).mono fun i hi ↦ hi ()⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨M, hM⟩ := hB
    exact ⟨⟨max M ‖b‖, fun _ i ↦ (hM i).trans (le_max_left _ _), fun _ ↦ le_max_right _ _⟩,
      fun ξ ↦ (Set.finite_range _).totallyBounded, fun ξ ↦ (Set.finite_range _).totallyBounded,
      fun ξ ε hε ↦ (h1 ξ ε hε).mono fun i hi _ ↦ hi,
      fun ξ ε hε ↦ (h2 ξ ε hε).mono fun i hi _ ↦ hi⟩

/-- Step <1>12: output convergence gives the weak limit and the square limit. -/
private theorem hasWeakLimit_of_tendsto {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗}
    (h : ∀ ξ, Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap (C i
      (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
        (P.limitEmb.toContinuousLinearMap ξ)))) l
      (𝓝 (P.limitEmb.toContinuousLinearMap (c ξ)))) :
    P.HasWeakLimit C c ∧
      P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (C i) ∘L C i)
        (ContinuousLinearMap.adjoint c ∘L c) := by
  have hJ (x y : 𝓗) : ⟪P.limitEmb.toContinuousLinearMap x, P.limitEmb.toContinuousLinearMap y⟫_ℂ =
      ⟪x, y⟫_ℂ := P.limitEmb.inner_map_map x y
  refine ⟨fun ξ η ↦ ?_, fun ξ η ↦ ?_⟩
  · have h1 := (tendsto_const_nhds (x := P.limitEmb.toContinuousLinearMap η)).inner (𝕜 := ℂ) (h ξ)
    rwa [hJ] at h1
  · have h1 := (h η).inner (𝕜 := ℂ) (h ξ)
    rw [hJ, ← ContinuousLinearMap.adjoint_inner_right] at h1
    exact h1.congr fun i ↦ (inner_emb_adjoint_comp P i (C i) (C i) _ _).symm

/-- Step <1>13: the weak limit and the square limit give output convergence. -/
private theorem tendsto_of_hasWeakLimit {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗} (h : P.HasWeakLimit C c)
    (h2 : P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (C i) ∘L C i)
      (ContinuousLinearMap.adjoint c ∘L c)) (ξ : 𝓗) :
    Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap (C i
      (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
        (P.limitEmb.toContinuousLinearMap ξ)))) l
      (𝓝 (P.limitEmb.toContinuousLinearMap (c ξ))) := by
  set v : ι → G := fun i ↦ (P.emb i).toContinuousLinearMap (C i
    (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
      (P.limitEmb.toContinuousLinearMap ξ)))
  have hJ : ‖P.limitEmb.toContinuousLinearMap (c ξ)‖ = ‖c ξ‖ := P.limitEmb.norm_map _
  have hsq : Tendsto (fun i ↦ ‖v i‖ ^ 2) l (𝓝 (‖c ξ‖ ^ 2)) := by
    have h3 := (Complex.continuous_re.tendsto _).comp (h2 ξ ξ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at h3
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    refine h3.congr fun i ↦ ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg Complex.re (inner_emb_adjoint_comp P i (C i) (C i) _ _)
  have hre : Tendsto (fun i ↦ RCLike.re ⟪v i, P.limitEmb.toContinuousLinearMap (c ξ)⟫_ℂ) l
      (𝓝 (‖c ξ‖ ^ 2)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [inner_re_symm (v _)]
    exact (Complex.continuous_re.tendsto _).comp (h ξ (c ξ))
  have hlim : Tendsto (fun i ↦ ‖v i - P.limitEmb.toContinuousLinearMap (c ξ)‖ ^ 2) l (𝓝 0) := by
    simp only [norm_sub_sq (𝕜 := ℂ), hJ]
    convert (hsq.sub (hre.const_mul 2)).add_const (‖c ξ‖ ^ 2) using 2
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq] using hlim.sqrt

/-- A bounded family of probes on a heat limit along any filter converges to `b` in full output if
and only if `B_i`, `B_i† B_i` and `B_i B_i†` have the weak physical limits `b`, `b† b` and `b b†`.
`module: output-from-bands.squares` -/
theorem HeatLimit.fullOutput_iff_squares (P : HeatLimit l K G 𝓗) (B : ∀ i, K i →L[ℂ] K i)
    (hB : ∃ M : ℝ, ∀ i, ‖B i‖ ≤ M) (b : 𝓗 →L[ℂ] 𝓗) :
    P.FullOutput (Θ := Unit) (fun _ ↦ B) (fun _ ↦ b) ↔
      P.HasWeakLimit B b ∧
      P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (B i) ∘L B i)
        (ContinuousLinearMap.adjoint b ∘L b) ∧
      P.HasWeakLimit (fun i ↦ B i ∘L ContinuousLinearMap.adjoint (B i))
        (b ∘L ContinuousLinearMap.adjoint b) := by
  rw [fullOutput_unit_iff P B hB b]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (hasWeakLimit_of_tendsto h2).2
    simp only [ContinuousLinearMap.adjoint_adjoint] at h3
    exact ⟨(hasWeakLimit_of_tendsto h1).1, (hasWeakLimit_of_tendsto h1).2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨tendsto_of_hasWeakLimit h1 h2, tendsto_of_hasWeakLimit (hasWeakLimit_adjoint h1) ?_⟩
    simpa only [ContinuousLinearMap.adjoint_adjoint] using h3

/-- Step <1>2: there are regular thresholds below every positive one. -/
private theorem exists_regular_le {X : 𝓗 →L[ℂ] 𝓗} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hT : extendedTraceNorm X ≠ ⊤) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q ∈ Set.Ioc 0 ρ, q ∉ spectrum ℝ X := by
  obtain ⟨q, hq, hqn⟩ := (Set.Icc_infinite (half_lt_self hρ)).exists_notMem_finite
    (finite_spectrum_of_extendedTraceNorm X h0 h1 hT (ρ / 2) (half_pos hρ)).1
  exact ⟨q, ⟨(half_pos hρ).trans_le hq.1, hq.2⟩, fun h ↦ hqn ⟨h, hq.1⟩⟩

/-- Step <1>1: the complement of a band is a projection, at every threshold. -/
private theorem isStarProjection_one_sub_energyBand {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (X : H →L[ℂ] H) (r : ℝ) :
    IsStarProjection (1 - energyBand X r) :=
  (isStarProjection_cfc_indicator_Ici X r).one_sub

private theorem norm_one_sub_energyBand_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (X : H →L[ℂ] H) (r : ℝ) :
    ‖1 - energyBand X r‖ ≤ 1 :=
  IsStarProjection.norm_le _ (isStarProjection_one_sub_energyBand X r)

/-- Step <1>4: the low bands of an injective heat exhaust every vector. -/
private theorem exists_forall_norm_sub_energyBand_le {X : 𝓗 →L[ℂ] 𝓗} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (hT : extendedTraceNorm X ≠ ⊤) (ξ : 𝓗) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Set.Ioc (0 : ℝ) 1, s ∉ spectrum ℝ X ∧
      ∀ q ≤ s, q ∉ spectrum ℝ X → ‖ξ - energyBand X q ξ‖ ≤ ε := by
  have hsa : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  obtain ⟨ζ, hζ⟩ := (hsa.denseRange_of_injective hinj).exists_dist_lt ξ (half_pos hε)
  rw [dist_eq_norm] at hζ
  have hζ1 : 0 < ‖ζ‖ + 1 := by positivity
  obtain ⟨s, hs, hreg, htail⟩ := exists_extendedTraceNorm_tail_lt X h0 h1 hT
    (ε / 2 / (‖ζ‖ + 1)) (by positivity)
  have hnorm : ‖(1 - energyBand X s) * X‖ ≤ ε / 2 / (‖ζ‖ + 1) := by
    have hstar : star (X * (1 - energyBand X s)) = (1 - energyBand X s) * X := by
      rw [star_mul, hsa.star_eq, (isStarProjection_one_sub_energyBand X s).isSelfAdjoint.star_eq]
    rw [← hstar, norm_star, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
    exact (extendedTraceNorm_isNorm 0 (X * (1 - energyBand X s)) 1).1.trans htail.le
  have hsξ : ‖ξ - energyBand X s ξ‖ ≤ ε := by
    have hsplit : ξ - energyBand X s ξ =
        (1 - energyBand X s) (ξ - X ζ) + ((1 - energyBand X s) * X) ζ := by
      change _ = _ + (1 - energyBand X s) (X ζ)
      rw [← map_add, sub_add_cancel]
      rfl
    rw [hsplit]
    have e1 := (1 - energyBand X s).le_of_opNorm_le (norm_one_sub_energyBand_le X s) (ξ - X ζ)
    have e2 := ((1 - energyBand X s) * X).le_of_opNorm_le hnorm ζ
    have e3 : ε / 2 / (‖ζ‖ + 1) * ‖ζ‖ ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hζ1]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hε).le
    linarith [norm_add_le ((1 - energyBand X s) (ξ - X ζ)) (((1 - energyBand X s) * X) ζ)]
  refine ⟨s, hs, hreg, fun q hqs hq ↦ ?_⟩
  have hnest : energyBand X q (energyBand X s ξ) = energyBand X s ξ :=
    DFunLike.congr_fun (cfc_indicator_Ici_mul_cfc_indicator_Ici hqs hq hreg) ξ
  have hsplit : ξ - energyBand X q ξ = (1 - energyBand X q) (ξ - energyBand X s ξ) := by
    change _ = (ξ - energyBand X s ξ) - energyBand X q (ξ - energyBand X s ξ)
    rw [map_sub, hnest, sub_sub_sub_cancel_right]
  rw [hsplit]
  have e1 := (1 - energyBand X q).le_of_opNorm_le (norm_one_sub_energyBand_le X q)
    (ξ - energyBand X s ξ)
  linarith

/-- The embedded bands applied to a fixed vector of the limit space: step <1>7 before norms. -/
private theorem tendsto_norm_sub_energyBand (P : HeatLimit l K G 𝓗) {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (hreg : s ∉ spectrum ℝ P.limitHeat) (ξ : 𝓗) :
    Tendsto (fun i ↦ ‖(1 - energyBand (P.heat i) s)
      (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
        (P.limitEmb.toContinuousLinearMap ξ))‖) l (𝓝 ‖ξ - energyBand P.limitHeat s ξ‖) := by
  have hband := ((ContinuousLinearMap.apply ℂ G
    (P.limitEmb.toContinuousLinearMap ξ)).continuous.tendsto _).comp
      (P.tendsto_energyBand s hs.1 hs.2 hreg).1
  have hJ : ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap
      (P.limitEmb.toContinuousLinearMap ξ) = ξ :=
    DFunLike.congr_fun (LinearIsometry.adjoint_comp_self P.limitEmb) ξ
  have h := ((P.tendsto_proj ξ).sub hband).norm
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
    hJ] at h
  have hlim : ‖P.limitEmb ξ - P.limitEmb.toContinuousLinearMap (energyBand P.limitHeat s ξ)‖ =
      ‖ξ - energyBand P.limitHeat s ξ‖ := by
    rw [LinearIsometry.coe_toContinuousLinearMap, ← map_sub, P.limitEmb.norm_map]
  rw [hlim] at h
  refine h.congr fun i ↦ ?_
  rw [LinearIsometry.coe_toContinuousLinearMap, ← map_sub, (P.emb i).norm_map]
  rfl

/-- Step <1>8: one direction of full output, for a general family. -/
private theorem tendsto_of_noEscape {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ‖C i‖ ≤ M) (hw : P.HasWeakLimit C c)
    (hE : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ q₀ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ q ∈ Set.Ioc 0 q₀, ∀ᶠ i in l,
        ‖(1 - energyBand (P.heat i) q) ∘L C i ∘L energyBand (P.heat i) r‖ ≤ ε) (ξ : 𝓗) :
    Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap (C i
      (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
        (P.limitEmb.toContinuousLinearMap ξ)))) l
      (𝓝 (P.limitEmb.toContinuousLinearMap (c ξ))) := by
  have hX0 := P.limitHeat_nonneg
  have hX1 := P.limitHeat_le_one
  have hT := P.extendedTraceNorm_limitHeat_ne_top
  set J := P.limitEmb.toContinuousLinearMap with hJdef
  have hJn (x : 𝓗) : ‖J x‖ = ‖x‖ := P.limitEmb.norm_map x
  set u : ∀ i, K i := fun i ↦ ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (J ξ)
    with hu
  set v : ι → G := fun i ↦ (P.emb i).toContinuousLinearMap (C i (u i)) with hv
  have hjn (i : ι) (x : K i) : ‖(P.emb i).toContinuousLinearMap x‖ = ‖x‖ := (P.emb i).norm_map x
  have hun (i : ι) : ‖u i‖ ≤ ‖ξ‖ := by
    have h := (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap).le_of_opNorm_le
      ((LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _).trans_le
        (P.emb i).norm_toContinuousLinearMap_le) (J ξ)
    rwa [one_mul, hJn] at h
  have hvn (i : ι) : ‖v i‖ ≤ M * ‖ξ‖ := by
    rw [hv, hjn]
    exact ((C i).le_of_opNorm_le (hM i) _).trans (mul_le_mul_of_nonneg_left (hun i) hM0)
  rw [Metric.tendsto_nhds]
  intro ε' hε'
  set ε : ℝ := ε' / (2 * (‖ξ‖ + 2 * M + 3)) with hεdef
  have hpos : 0 < ‖ξ‖ + 2 * M + 3 := by positivity
  have hε : 0 < ε := by positivity
  have hεε' : (‖ξ‖ + 2 * M + 3) * ε < ε' := by
    have : (‖ξ‖ + 2 * M + 3) * ε = ε' / 2 := by rw [hεdef]; field_simp
    linarith
  -- step <2>1: the input band
  obtain ⟨s, hs, hsreg, hsξ⟩ :=
    exists_forall_norm_sub_energyBand_le hX0 hX1 P.limitHeat_injective hT ξ hε
  have hin : ∀ᶠ i in l, ‖(1 - energyBand (P.heat i) s) (u i)‖ < 2 * ε :=
    (tendsto_norm_sub_energyBand P hs hsreg ξ).eventually_lt_const
      ((hsξ s le_rfl hsreg).trans_lt (by linarith))
  -- step <2>2: the output band
  obtain ⟨s', hs', -, hs'c⟩ :=
    exists_forall_norm_sub_energyBand_le hX0 hX1 P.limitHeat_injective hT (c ξ) hε
  obtain ⟨q₀, hq₀, hesc⟩ := hE s hs ε hε
  obtain ⟨q, hq, hqreg⟩ := exists_regular_le hX0 hX1 hT (lt_min hq₀.1 hs'.1)
  have hqc := hs'c q (hq.2.trans (min_le_right _ _)) hqreg
  have hq1 : q ≤ 1 := hq.2.trans ((min_le_left _ _).trans hq₀.2)
  have hout := hesc q ⟨hq.1, hq.2.trans (min_le_left _ _)⟩
  -- step <2>4: the output bands converge
  have hband : ∀ᶠ i in l, ‖(P.emb i).toContinuousLinearMap ∘L energyBand (P.heat i) q ∘L
      ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
      J ∘L energyBand P.limitHeat q ∘L ContinuousLinearMap.adjoint J‖ < ε / (M * ‖ξ‖ + 1) := by
    have h := Metric.tendsto_nhds.mp (P.tendsto_energyBand q hq.1 hq1 hqreg).1
      (ε / (M * ‖ξ‖ + 1)) (by positivity)
    simpa only [dist_eq_norm] using h
  -- step <2>5: the weak limit becomes a norm limit in the output band
  have hweak : ∀ᶠ i in l, ‖energyBand P.limitHeat q (ContinuousLinearMap.adjoint J (v i)) -
      energyBand P.limitHeat q (c ξ)‖ < ε := by
    have := (finite_spectrum_of_extendedTraceNorm P.limitHeat hX0 hX1 hT q hq.1).2 hqreg
    have h := (energyBand P.limitHeat q).tendsto_apply_of_tendsto_inner
      (w := fun i ↦ ContinuousLinearMap.adjoint J (v i)) (w₀ := c ξ) (l := l) (fun η ↦ by
        simp only [ContinuousLinearMap.adjoint_inner_right]
        exact hw ξ η)
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp h ε hε
  filter_upwards [hin, hout, hband, hweak] with i hin hout hband hweak
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hεε'
  set E := energyBand (P.heat i) q
  set Es := energyBand (P.heat i) s
  set Q := energyBand P.limitHeat q
  set D := (P.emb i).toContinuousLinearMap ∘L E ∘L
      ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
      J ∘L Q ∘L ContinuousLinearMap.adjoint J with hD
  have hjj : ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (v i) = C i (u i) :=
    DFunLike.congr_fun (LinearIsometry.adjoint_comp_self (P.emb i)) _
  have e1 : ‖((1 - E) ∘L C i ∘L Es) (u i)‖ ≤ ε * ‖ξ‖ :=
    (ContinuousLinearMap.le_of_opNorm_le _ hout _).trans
      (mul_le_mul_of_nonneg_left (hun i) hε.le)
  have e2 : ‖(1 - E) (C i ((1 - Es) (u i)))‖ ≤ M * (2 * ε) := by
    have h1 := (1 - E).le_of_opNorm_le (norm_one_sub_energyBand_le (P.heat i) q)
      (C i ((1 - Es) (u i)))
    have h2 := (C i).le_of_opNorm_le (hM i) ((1 - Es) (u i))
    have h3 := mul_le_mul_of_nonneg_left hin.le hM0
    linarith
  have e3 : ‖D (v i)‖ ≤ ε := by
    have h1 := D.le_of_opNorm_le hband.le (v i)
    have h2 : ε / (M * ‖ξ‖ + 1) * ‖v i‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left ((hvn i).trans (by linarith)) hε.le
    exact h1.trans h2
  have hsplit : v i - J (c ξ) =
      (P.emb i).toContinuousLinearMap
        (((1 - E) ∘L C i ∘L Es) (u i) + (1 - E) (C i ((1 - Es) (u i)))) + D (v i) +
      J (Q (ContinuousLinearMap.adjoint J (v i)) - Q (c ξ)) - J (c ξ - Q (c ξ)) := by
    have h1 : ((1 - E) ∘L C i ∘L Es) (u i) + (1 - E) (C i ((1 - Es) (u i))) =
        C i (u i) - E (C i (u i)) := by
      change (1 - E) (C i (Es (u i))) + (1 - E) (C i (u i - Es (u i))) = _
      rw [← map_add, ← map_add, add_sub_cancel]
      rfl
    have h2 : D (v i) = (P.emb i).toContinuousLinearMap (E (C i (u i))) -
        J (Q (ContinuousLinearMap.adjoint J (v i))) := by
      rw [← hjj]
      rfl
    rw [h1, h2, map_sub, map_sub, map_sub]
    change (P.emb i).toContinuousLinearMap (C i (u i)) - _ = _
    abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have t1 := norm_add₃_le (a := (P.emb i).toContinuousLinearMap
        (((1 - E) ∘L C i ∘L Es) (u i) + (1 - E) (C i ((1 - Es) (u i))))) (b := D (v i))
      (c := J (Q (ContinuousLinearMap.adjoint J (v i)) - Q (c ξ)))
  rw [hjn, hJn] at t1
  rw [hJn]
  have t2 := norm_add_le (((1 - E) ∘L C i ∘L Es) (u i)) ((1 - E) (C i ((1 - Es) (u i))))
  linarith

/-- A bounded family of probes on a heat limit along any filter, with weak physical limit `b`, that
does not escape to high energy converges to `b` in full output.
`module: output-from-bands.escape` -/
theorem HeatLimit.fullOutput_of_noEscape (P : HeatLimit l K G 𝓗) (B : ∀ i, K i →L[ℂ] K i)
    (hB : ∃ M : ℝ, ∀ i, ‖B i‖ ≤ M) (b : 𝓗 →L[ℂ] 𝓗) (hw : P.HasWeakLimit B b)
    (hE : P.NoEscape B) :
    P.FullOutput (Θ := Unit) (fun _ ↦ B) (fun _ ↦ b) := by
  refine (fullOutput_unit_iff P B hB b).mpr ?_
  obtain ⟨M, hM⟩ := hB
  have hM' (i : ι) : ‖B i‖ ≤ max M 0 := (hM i).trans (le_max_left _ _)
  refine ⟨tendsto_of_noEscape (le_max_right M 0) hM' hw fun r hr ε hε ↦ ?_,
    tendsto_of_noEscape (le_max_right M 0)
      (fun i ↦ (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (B i)).trans_le (hM' i))
      (hasWeakLimit_adjoint hw) fun r hr ε hε ↦ ?_⟩
  · obtain ⟨q₀, hq₀, h⟩ := hE r hr ε hε
    exact ⟨q₀, hq₀, fun q hq ↦ (h q hq).mono fun i hi ↦ hi.1⟩
  · obtain ⟨q₀, hq₀, h⟩ := hE r hr ε hε
    exact ⟨q₀, hq₀, fun q hq ↦ (h q hq).mono fun i hi ↦ hi.2⟩

end CftAnyons
