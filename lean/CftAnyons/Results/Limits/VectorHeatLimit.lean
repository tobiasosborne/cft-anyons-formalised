/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EnergyBand
public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.ForMathlib.DensePointwiseLimit
public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import CftAnyons.Results.Limits.HeatBands
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Heats that follow the vector comparisons

Let `X` be a positive contraction of finite extended trace norm. If bounded operators `W i`
converge strongly to `W₀` and are uniformly bounded, then `W i X (W i)†` converges to `W₀ X W₀†` in
extended trace norm. Hence stage heats that are close to `Λ i X (Λ i)†`, for contractions `Λ i`
whose embeddings converge strongly to an isometry `J`, converge in extended trace norm to `J X J†`
and form a heat limit. Uniformly bounded operators that agree with the embedded stage heats on the
earlier stages then converge strongly to `J X J†`. The first three results hold along any filter.

An energy band `E` of finite rank splits `X` into `X (1 - E)`, of small extended trace norm, and
`E X E`. Strong convergence of `W i` is norm convergence of `W i E`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace CftAnyons

variable {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

omit [CompleteSpace G] in
/-- Step <1>2: strong convergence to `0` is norm convergence on the range of a projection of
finite rank. -/
private theorem tendsto_eNorm_comp_projection {ι : Type*} {l : Filter ι} {E : 𝓗 →L[ℂ] 𝓗}
    (hE : IsStarProjection E) [FiniteDimensional ℂ (LinearMap.range E.toLinearMap)]
    {T : ι → 𝓗 →L[ℂ] G} (hT : ∀ ξ, Tendsto (fun i ↦ T i ξ) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖T i ∘L E‖ₑ) l (𝓝 0) := by
  rw [← tendsto_zero_iff_eNorm_tendsto_zero]
  obtain ⟨_, hE'⟩ := isStarProjection_iff_eq_starProjection_range.mp hE
  let b := stdOrthonormalBasis ℂ (LinearMap.range E.toLinearMap)
  have hsum (i : ι) : T i ∘L E = ∑ a, InnerProductSpace.rankOne ℂ (T i (b a)) (b a : 𝓗) := by
    conv_lhs => rw [hE', b.starProjection_eq_sum_rankOne]
    simp only [ContinuousLinearMap.comp_finsetSum, InnerProductSpace.comp_rankOne]
  simp only [hsum]
  suffices h : ∀ a, Tendsto (fun i ↦ InnerProductSpace.rankOne ℂ (T i (b a)) (b a : 𝓗)) l (𝓝 0) by
    simpa using tendsto_finsetSum Finset.univ fun a _ ↦ h a
  intro a
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using (hT (b a)).norm.mul_const ‖(b a : 𝓗)‖

private theorem extendedTraceNorm_sub_le (S T : 𝓗 →L[ℂ] G) :
    extendedTraceNorm (S - T) ≤ extendedTraceNorm S + extendedTraceNorm T := by
  have h := (extendedTraceNorm_isNorm S ((-1 : ℂ) • T) 0).2.1
  rw [(extendedTraceNorm_isNorm T T (-1)).2.2.1] at h
  simpa [sub_eq_add_neg] using h

private theorem eNorm_adjoint (U : 𝓗 →L[ℂ] G) : ‖U†‖ₑ = ‖U‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]

/-- Steps <1>5 and <1>6: the bound of the difference at one index. -/
private theorem extendedTraceNorm_conj_sub_le {X E : 𝓗 →L[ℂ] 𝓗} (hE : IsStarProjection E)
    (hEX : E * X = X * E) {U W : 𝓗 →L[ℂ] G} {c : ℝ≥0∞} (hU : ‖U‖ₑ ≤ c) (hW : ‖W‖ₑ ≤ c) :
    extendedTraceNorm (U ∘L X ∘L U† - W ∘L X ∘L W†) ≤
      (c * extendedTraceNorm (X ∘L (1 - E)) * c + c * extendedTraceNorm (X ∘L (1 - E)) * c) +
        (‖(U - W) ∘L E‖ₑ * extendedTraceNorm X * c +
          c * extendedTraceNorm X * ‖(U - W) ∘L E‖ₑ) := by
  have hcut {V : 𝓗 →L[ℂ] G} (hV : ‖V‖ₑ ≤ c) : ‖V ∘L E‖ₑ ≤ c := by
    refine le_trans ?_ hV
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((V.opNorm_comp_le E).trans ?_)
    exact mul_le_of_le_one_right (norm_nonneg _) (IsStarProjection.norm_le E hE)
  have hEE (x : 𝓗) : E (E x) = E x := DFunLike.congr_fun hE.isIdempotentElem x
  have hEXx (x : 𝓗) : E (X x) = X (E x) := DFunLike.congr_fun hEX x
  have hadj : E† = E := hE.isSelfAdjoint
  have hsplit : U ∘L X ∘L U† - W ∘L X ∘L W† =
      (U ∘L (X ∘L (1 - E)) ∘L U† - W ∘L (X ∘L (1 - E)) ∘L W†) +
        (((U - W) ∘L E) ∘L X ∘L (U ∘L E)† + (W ∘L E) ∘L X ∘L ((U - W) ∘L E)†) := by
    ext x
    simp only [ContinuousLinearMap.adjoint_comp, hadj, map_sub, ContinuousLinearMap.comp_apply,
      sub_apply, add_apply, one_apply_eq_self, hEXx, hEE]
    abel
  rw [hsplit]
  refine (extendedTraceNorm_isNorm _ _ 0).2.1.trans (add_le_add
    ((extendedTraceNorm_sub_le _ _).trans (add_le_add ?_ ?_))
    ((extendedTraceNorm_isNorm _ _ 0).2.1.trans (add_le_add ?_ ?_)))
  all_goals refine (extendedTraceNorm_comp_comp_le _ _ _).trans ?_
  all_goals rw [eNorm_adjoint]
  · gcongr
  · gcongr
  · gcongr
    exact hcut hU
  · gcongr
    exact hcut hW

/-- Conjugation of a positive contraction of finite extended trace norm by uniformly bounded
operators is continuous from strong convergence to convergence in extended trace norm.
`module: vector-heat-limit.conjugation` -/
theorem tendsto_extendedTraceNorm_conj_sub {ι : Type*} {l : Filter ι}
    (W : ι → 𝓗 →L[ℂ] G) (W₀ : 𝓗 →L[ℂ] G) (C : ℝ) (hC : ∀ i, ‖W i‖ ≤ C)
    (hW : ∀ ξ, Tendsto (fun i ↦ W i ξ) l (𝓝 (W₀ ξ)))
    (X : 𝓗 →L[ℂ] 𝓗) (h0 : 0 ≤ X) (h1 : X ≤ 1) (hT : extendedTraceNorm X ≠ ⊤) :
    Tendsto (fun i ↦ extendedTraceNorm (W i ∘L X ∘L (W i)† - W₀ ∘L X ∘L W₀†)) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hC0 : 0 ≤ C := by
    obtain ⟨i⟩ := l.nonempty_of_neBot
    exact (norm_nonneg _).trans (hC i)
  have hW₀ : ‖W₀‖ ≤ C := W₀.opNorm_le_bound hC0 fun ξ ↦
    le_of_tendsto' (hW ξ).norm fun i ↦ (W i).le_of_opNorm_le (hC i) ξ
  have hc {V : 𝓗 →L[ℂ] G} (hV : ‖V‖ ≤ C) : ‖V‖ₑ ≤ ENNReal.ofReal C := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hV
  set c := ENNReal.ofReal C
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  -- the size `δ` of the tail
  have hδ : Tendsto (fun δ : ℝ ↦ c * ENNReal.ofReal δ * c + c * ENNReal.ofReal δ * c)
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        nhdsWithin_le_nhds
    have h' := ENNReal.Tendsto.mul_const (b := c)
      (ENNReal.Tendsto.const_mul (a := c) h (Or.inr hctop)) (Or.inr hctop)
    simpa using h'.add h'
  obtain ⟨δ, hδε, hδ0⟩ := ((ENNReal.tendsto_nhds_zero.mp hδ (ε / 2) (ENNReal.half_pos hε.ne')).and
    self_mem_nhdsWithin).exists
  obtain ⟨s, hs, hsX, htail⟩ := exists_extendedTraceNorm_tail_lt X h0 h1 hT δ hδ0
  have hE : IsStarProjection (energyBand X s) := isStarProjection_energyBand h0 hsX
  have : FiniteDimensional ℂ (LinearMap.range (energyBand X s).toLinearMap) :=
    (finite_spectrum_of_extendedTraceNorm X h0 h1 hT s hs.1).2 hsX
  have hsa : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  have hEX : energyBand X s * X = X * energyBand X s := by
    have h := cfc_commute_cfc (Set.indicator (Set.Ici s) (1 : ℝ → ℝ)) id X
    rwa [cfc_id ℝ X] at h
  have hd : Tendsto (fun i ↦ ‖(W i - W₀) ∘L energyBand X s‖ₑ) l (𝓝 0) :=
    tendsto_eNorm_comp_projection hE fun ξ ↦ by simpa using (hW ξ).sub_const (W₀ ξ)
  have hd' : Tendsto (fun i ↦ ‖(W i - W₀) ∘L energyBand X s‖ₑ * extendedTraceNorm X * c +
      c * extendedTraceNorm X * ‖(W i - W₀) ∘L energyBand X s‖ₑ) l (𝓝 0) := by
    simpa using (ENNReal.Tendsto.mul_const (b := c)
      (ENNReal.Tendsto.mul_const hd (Or.inr hT)) (Or.inr hctop)).add
        (ENNReal.Tendsto.const_mul hd (Or.inr (ENNReal.mul_ne_top hctop hT)))
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hd' (ε / 2) (ENNReal.half_pos hε.ne')] with i hi
  refine (extendedTraceNorm_conj_sub_le hE hEX (hc (hC i)) (hc hW₀)).trans ?_
  rw [← ENNReal.add_halves ε]
  refine add_le_add (le_trans ?_ hδε) hi
  gcongr

/-- Heats that follow the vector comparisons converge in extended trace norm: if `X i` is close to
`Λ i X₀ (Λ i)†` and `j i (Λ i ξ) → J ξ` for every `ξ`, then the embedded heats converge to
`J X₀ J†`. `module: vector-heat-limit.heat` -/
theorem tendsto_extendedTraceNorm_heat_of_comparison {ι : Type*} {l : Filter ι} {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
    (j : ∀ i, K i →ₗᵢ[ℂ] G) (J : 𝓗 →ₗᵢ[ℂ] G) (Λ : ∀ i, 𝓗 →L[ℂ] K i) (hΛ : ∀ i, ‖Λ i‖ ≤ 1)
    (hJ : ∀ ξ, Tendsto (fun i ↦ j i (Λ i ξ)) l (𝓝 (J ξ)))
    (X : ∀ i, K i →L[ℂ] K i) (X₀ : 𝓗 →L[ℂ] 𝓗) (h0 : 0 ≤ X₀) (h1 : X₀ ≤ 1)
    (hT : extendedTraceNorm X₀ ≠ ⊤)
    (hX : Tendsto (fun i ↦ extendedTraceNorm (X i - Λ i ∘L X₀ ∘L (Λ i)†)) l (𝓝 0)) :
    Tendsto (fun i ↦ extendedTraceNorm
      ((j i).toContinuousLinearMap ∘L X i ∘L (j i).toContinuousLinearMap† -
        J.toContinuousLinearMap ∘L X₀ ∘L J.toContinuousLinearMap†)) l (𝓝 0) := by
  have hW (i : ι) : ‖(j i).toContinuousLinearMap ∘L Λ i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦
      ((j i).norm_map _).trans_le ((Λ i).le_of_opNorm_le (hΛ i) ξ)
  have hconj := tendsto_extendedTraceNorm_conj_sub (fun i ↦ (j i).toContinuousLinearMap ∘L Λ i)
    J.toContinuousLinearMap 1 hW hJ X₀ h0 h1 hT
  have hsum := hX.add hconj
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun i ↦ ?_
  have hsplit : (j i).toContinuousLinearMap ∘L X i ∘L (j i).toContinuousLinearMap† -
        J.toContinuousLinearMap ∘L X₀ ∘L J.toContinuousLinearMap† =
      (j i).toContinuousLinearMap ∘L (X i - Λ i ∘L X₀ ∘L (Λ i)†) ∘L
          (j i).toContinuousLinearMap† +
        (((j i).toContinuousLinearMap ∘L Λ i) ∘L X₀ ∘L ((j i).toContinuousLinearMap ∘L Λ i)† -
          J.toContinuousLinearMap ∘L X₀ ∘L J.toContinuousLinearMap†) := by
    ext x
    simp [ContinuousLinearMap.adjoint_comp]
  simp only [hsplit]
  refine (extendedTraceNorm_isNorm _ _ 0).2.1.trans_eq ?_
  rw [extendedTraceNorm_isometry_comp]

section HeatLimit

local instance instCompleteSpaceVectorHeatLimit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

/-- Injective positive contractions on finite-dimensional stages that follow the vector
comparisons form a heat limit. `module: vector-heat-limit.heat_limit` -/
theorem exists_heatLimit_of_comparison {ι : Type*} {l : Filter ι} {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, FiniteDimensional ℂ (K i)]
    (j : ∀ i, K i →ₗᵢ[ℂ] G) (J : 𝓗 →ₗᵢ[ℂ] G) (Λ : ∀ i, 𝓗 →L[ℂ] K i) (hΛ : ∀ i, ‖Λ i‖ ≤ 1)
    (hJ : ∀ ξ, Tendsto (fun i ↦ j i (Λ i ξ)) l (𝓝 (J ξ)))
    (X : ∀ i, K i →L[ℂ] K i) (hX0 : ∀ i, 0 ≤ X i) (hX1 : ∀ i, X i ≤ 1)
    (hXinj : ∀ i, Function.Injective (X i))
    (X₀ : 𝓗 →L[ℂ] 𝓗) (h0 : 0 ≤ X₀) (h1 : X₀ ≤ 1) (hinj : Function.Injective X₀)
    (hT : extendedTraceNorm X₀ ≠ ⊤)
    (hX : Tendsto (fun i ↦ extendedTraceNorm (X i - Λ i ∘L X₀ ∘L (Λ i)†)) l (𝓝 0)) :
    ∃ P : HeatLimit l K G 𝓗, P.heat = X ∧ P.limitHeat = X₀ ∧ P.emb = j ∧ P.limitEmb = J :=
  ⟨{ heat := X
     heat_nonneg := hX0
     heat_le_one := hX1
     heat_injective := hXinj
     limitHeat := X₀
     limitHeat_nonneg := h0
     limitHeat_le_one := h1
     limitHeat_injective := hinj
     emb := j
     limitEmb := J
     extendedTraceNorm_limitHeat_ne_top := hT
     tendsto_extendedTraceNorm :=
      tendsto_extendedTraceNorm_heat_of_comparison j J Λ hΛ hJ X X₀ h0 h1 hT hX },
    rfl, rfl, rfl, rfl⟩

end HeatLimit

/-- Uniformly bounded operators that agree with the embedded stage heats on the ranges of the
earlier stages converge strongly to the embedded limit heat, if the union of the ranges is dense.
`module: vector-heat-limit.represented` -/
theorem tendsto_represented_heat {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)] [∀ k, CompleteSpace (K k)]
    (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : 𝓗 →ₗᵢ[ℂ] G) (X : ∀ k, K k →L[ℂ] K k) (X₀ : 𝓗 →L[ℂ] 𝓗)
    (h3 : Tendsto (fun k ↦ extendedTraceNorm
      ((j k).toContinuousLinearMap ∘L X k ∘L (j k).toContinuousLinearMap† -
        J.toContinuousLinearMap ∘L X₀ ∘L J.toContinuousLinearMap†)) atTop (𝓝 0))
    (hdense : Dense (⋃ k, Set.range (j k)))
    (Y : ℕ → G →L[ℂ] G) (C : ℝ) (hY : ∀ k, ‖Y k‖ ≤ C)
    (hagree : ∀ m k, m ≤ k → ∀ ψ : K m,
      Y k (j m ψ) = j k (X k (((j k).toContinuousLinearMap†) (j m ψ)))) :
    ∀ ζ : G, Tendsto (fun k ↦ Y k ζ) atTop (𝓝 (J (X₀ ((J.toContinuousLinearMap†) ζ)))) := by
  set S := J.toContinuousLinearMap ∘L X₀ ∘L J.toContinuousLinearMap†
  have hnorm : Tendsto (fun k ↦
      (j k).toContinuousLinearMap ∘L X k ∘L (j k).toContinuousLinearMap† - S) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_eNorm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ zero_le)
      fun k ↦ (extendedTraceNorm_isNorm 0 _ 0).1
  have hC : 0 ≤ C := (norm_nonneg _).trans (hY 0)
  have hbound (k : ℕ) : ‖Y k - S‖ ≤ C + ‖S‖ := (norm_sub_le _ _).trans (by gcongr; exact hY k)
  intro ζ
  change Tendsto (fun k ↦ Y k ζ) atTop (𝓝 (S ζ))
  rw [← tendsto_sub_nhds_zero_iff]
  refine hdense.tendsto_nhds_const_of_eventually_dist_le (f := fun k ζ ↦ Y k ζ - S ζ)
    (add_nonneg hC (norm_nonneg S)) (Eventually.of_forall fun k x x' ↦ ?_) (fun x hx ↦ ?_) ζ
  · have h := (Y k - S).le_of_opNorm_le (hbound k) (x - x')
    rwa [map_sub, sub_apply, sub_apply, ← dist_eq_norm, ← dist_eq_norm] at h
  · obtain ⟨m, ψ, rfl⟩ := Set.mem_iUnion.mp hx
    have h := ((ContinuousLinearMap.apply ℂ G (j m ψ)).continuous.tendsto 0).comp hnorm
    rw [map_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    simp [hagree m k hk ψ]

end CftAnyons
