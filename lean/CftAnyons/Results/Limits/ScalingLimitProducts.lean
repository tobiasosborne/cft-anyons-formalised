/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.TimeResolutionFamily
public import CftAnyons.Defs.TimeTranslate
public import CftAnyons.Defs.VacuumScalingLimit
import CftAnyons.ForMathlib.FourierDilation
import CftAnyons.ForMathlib.UnitaryExponential
import CftAnyons.Results.Limits.AveragedProbes
import CftAnyons.Results.Limits.OutputWords
import CftAnyons.Results.Limits.ScalingLimitProducts.Stages
import CftAnyons.Results.Limits.TimeResolution
import CftAnyons.Results.Limits.VacuumScalingLimit
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Products of time translates and of averages in a vacuum scaling limit

This is L57 §§2 and 3 for any vacuum scaling limit. Ordered products of time translates of stage
observables converge on the physical space with their adjoints, uniformly for bounded times, if the
observables do. Observables that commute with the projection to the physical space and the local
representatives of a net satisfy this hypothesis. For all other bounded observables one resolves the
time: there is one sequence of widths, and every slower one, for which the averaged evolutions
converge to that projection, and products of averaged observables converge to products of
compressions. The products are stated for the represented dynamics `σ k (exp (i t (h k)))`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Topology
open NormedSpace (exp)

namespace CftAnyons

local instance instCompleteSpaceScalingLimitProducts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

open ScalingLimitProducts

/-- Ordered products of time translates of bounded stage observables that converge on the physical
space with their adjoints converge there with their adjoints, uniformly for independent times in a
bounded interval. This is for the represented dynamics `σ k (exp (i t (h k)))`;
`IsVacuumScalingLimit.eventually_norm_represented_sub_lt` gives the same limits for the dynamics
`exp (i t π(h k))` of the stages.
`module: scaling-limit-products.words` -/
theorem IsVacuumScalingLimit.tendsto_words {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) {m : ℕ} (x : Fin m → ∀ k, O.𝔄 k)
    (M : ℝ) (hM : ∀ i k, ‖x i k‖ ≤ M)
    (b : Fin m → H →L[ℂ] H) (hb : ∀ i ξ, Tendsto (fun k ↦ σ k (x i k) (J ξ)) atTop (𝓝 (J (b i ξ))))
    (hb' : ∀ i ξ, Tendsto (fun k ↦ σ k (star (x i k)) (J ξ)) atTop (𝓝 (J (adjoint (b i) ξ))))
    (T : ℝ) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ T) →
      let y : O.𝔄 k := (List.ofFn fun i ↦ exp (((t i : ℂ) * Complex.I) • h k) * x i k *
        exp (((-t i : ℂ) * Complex.I) • h k)).prod
      let b' : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i) (b i)).prod
      ‖σ k y (J ξ) - J (b' ξ)‖ < ε ∧ ‖σ k (star y) (J ξ) - J (adjoint b' ξ)‖ < ε := by
  obtain ⟨δ, P, hδ0, hδ, rfl, rfl, rfl, hP⟩ := Q.exists_heatLimit hh hdyn
  have h0 (k) := hP k ▸ P.heat_nonneg k
  refine eventually_words P Q T (fun i t k ↦ exp (((t : ℂ) * Complex.I) • h k) * x i k *
    exp (((-t : ℂ) * Complex.I) • h k)) (fun i t ↦ timeTranslate P.limitHeat t (b i)) M
    (fun i t k ↦ ?_) (fun i ↦ ?_) ξ hε
  · simpa only [Complex.ofReal_neg] using NormedSpace.norm_conj_exp_le (hh k) (hM i k) t
  · have h1 : P.FullOutput (Θ := Unit) (fun _ k ↦ O.π k (x i k)) (fun _ ↦ b i) := by
      refine ⟨⟨max M 0, fun _ k ↦ ((NonUnitalStarAlgHom.norm_apply_le (O.π k) _).trans
        (hM i k)).trans (le_max_left _ _), fun _ ↦ ?_⟩, fun ξ ↦ (Set.finite_range _).totallyBounded,
        fun ξ ↦ (Set.finite_range _).totallyBounded, fun ξ ε hε ↦ ?_, fun ξ ε hε ↦ ?_⟩
      · refine opNorm_le_bound _ (le_max_right _ _) fun ξ ↦ ?_
        rw [← P.limitEmb.norm_map, ← P.limitEmb.norm_map ξ]
        exact le_of_tendsto (hb i ξ).norm (.of_forall fun k ↦ le_of_opNorm_le _
          (((NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans (hM i k)).trans (le_max_left _ _)) _)
      · filter_upwards [Metric.tendsto_nhds.1 (tendsto_stage Q _ M (hM i) _ (hb i ξ)) ε hε]
          with k hk _
        rwa [dist_eq_norm] at hk
      · filter_upwards [Metric.tendsto_nhds.1 (tendsto_stage Q _ M
          (fun k ↦ (norm_star _).trans_le (hM i k)) _ (hb' i ξ)) ε hε] with k hk _
        rwa [dist_eq_norm, map_star, star_eq_adjoint] at hk
    have h2 := (h1.timeTranslate T).reindex fun t : Set.Icc (-T) T ↦ ((), t)
    simp only [hP] at h2
    simpa only [timeTranslate_exp_map _ (hh _) _ (h0 _)] using h2

/-- A fixed observable whose representative commutes with the projection to the physical space
satisfies the hypotheses of `words` with its compression.
`module: scaling-limit-products.reducing` -/
theorem IsVacuumScalingLimit.reducing {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) {m : ℕ} (x : ∀ k, O.𝔄 k)
    (hx : ∀ k, m ≤ k → x (k + 1) = O.α k (x k))
    (hred : Commute (σ m (x m)) (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap)) :
    let b := adjoint J.toContinuousLinearMap ∘L σ m (x m) ∘L J.toContinuousLinearMap
    (∃ M, ∀ k, ‖x k‖ ≤ M) ∧ (∀ ξ, Tendsto (fun k ↦ σ k (x k) (J ξ)) atTop (𝓝 (J (b ξ)))) ∧
      ∀ ξ, Tendsto (fun k ↦ σ k (star (x k)) (J ξ)) atTop (𝓝 (J (adjoint b ξ))) := by
  intro b
  have hs (k) (hk : m ≤ k) : σ k (x k) = σ m (x m) := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hx k hk, Q.rep_step, ih]
  have hJJ (ξ) : adjoint J.toContinuousLinearMap (J ξ) = ξ := ext_inner_left ℂ fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]; exact J.inner_map_map _ _
  have hred' : Commute (σ m (star (x m)))
      (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap) := by
    have h1 := hred.star_star
    rw [← map_star] at h1
    have h2 : star (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap) =
        J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap := by
      rw [star_eq_adjoint, adjoint_comp, adjoint_adjoint]
    rwa [h2] at h1
  have key (y : G →L[ℂ] G)
      (hy : Commute y (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap)) (ξ) :
      J (adjoint J.toContinuousLinearMap (y (J ξ))) = y (J ξ) := by
    have := (DFunLike.congr_fun hy.eq (J ξ)).symm
    change J (adjoint J.toContinuousLinearMap (y (J ξ))) =
      y (J (adjoint J.toContinuousLinearMap (J ξ))) at this
    rwa [hJJ] at this
  refine ⟨?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · have hn (k) (hk : m ≤ k) : ‖x k‖ = ‖x m‖ := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [hx k hk, ← ih]
        exact NonUnitalStarAlgHom.norm_map (O.α k) (O.injective_α k) _
    refine ⟨∑ i ∈ Finset.range (m + 1), ‖x i‖, fun k ↦ ?_⟩
    rcases le_total m k with hk | hk
    · rw [hn k hk]
      exact Finset.single_le_sum (f := fun i ↦ ‖x i‖) (fun i _ ↦ norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_self m))
    · exact Finset.single_le_sum (f := fun i ↦ ‖x i‖) (fun i _ ↦ norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    rw [hs k hk]
    exact key _ hred ξ
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    have hb : adjoint b =
        adjoint J.toContinuousLinearMap ∘L σ m (star (x m)) ∘L J.toContinuousLinearMap := by
      simp only [b, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, map_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.comp_assoc]
    rw [map_star, hs k hk, ← map_star, hb]
    exact key _ hred' ξ


/-- The local representatives of L42 (2) satisfy the hypotheses of `words`: every operator of the
net in `I₀` has bounded stage representatives, eventually supported in any larger arc.
`module: scaling-limit-products.representatives` -/
theorem IsVacuumScalingLimit.representatives {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hrep : L.Represents A) ⦃I₀ I : ProperArc⦄
    (hI : I₀.CompactlyInside I) (a : H →L[ℂ] H) (ha : a ∈ A.algebras I₀) :
    ∃ (x : ∀ k, O.𝔄 k) (M : ℝ), (∀ᶠ k in atTop, x k ∈ L.arc k I) ∧ (∀ k, ‖x k‖ ≤ M) ∧
      (∀ ξ, Tendsto (fun k ↦ σ k (x k) (J ξ)) atTop (𝓝 (J (a ξ)))) ∧
      ∀ ξ, Tendsto (fun k ↦ σ k (star (x k)) (J ξ)) atTop (𝓝 (J (adjoint a ξ))) := by
  obtain ⟨x, M, h1, h2, h3, h4⟩ := hrep hI a ha
  have key (y : ∀ k, O.𝔄 k) (hy : ∀ k, ‖y k‖ ≤ M) (a : H →L[ℂ] H)
      (h : ∀ ξ, Tendsto (fun k ↦ ‖O.π k (y k) (S.Λ k ξ) - S.Λ k (a ξ)‖) atTop (𝓝 0)) (ξ : H) :
      Tendsto (fun k ↦ σ k (y k) (J ξ)) atTop (𝓝 (J (a ξ))) := by
    have e1 : Tendsto (fun k ↦ σ k (y k) (J ξ - j k (S.Λ k ξ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k ↦ M * ‖J ξ - j k (S.Λ k ξ)‖) (fun k ↦ ?_) ?_
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          ((NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans (hy k)) (norm_nonneg _))
      · have := ((tendsto_const_nhds (x := J ξ)).sub (Q.tendsto_emb ξ)).norm.const_mul M
        simpa using this
    have e2 : Tendsto (fun k ↦ j k (O.π k (y k) (S.Λ k ξ) - S.Λ k (a ξ))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ ((j k).norm_map _).le) (h ξ)
    have := (e1.add e2).add (Q.tendsto_emb (a ξ))
    simp only [zero_add] at this
    refine this.congr fun k ↦ ?_
    rw [map_sub, map_sub, Q.rep_emb]
    abel
  exact ⟨x, M, h1, h2, key x h2 a h3, key _ (fun k ↦ (norm_star _).trans_le (h2 k)) _ h4⟩


/-- There is one sequence of widths tending to zero such that it and every slower one resolve the
physical space, on the stages.
`module: scaling-limit-products.resolution` -/
theorem IsVacuumScalingLimit.exists_timeResolution {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) (f : ℝ → ℂ) (hf : Integrable f) (hf1 : ∫ u, f u = 1) :
    ∃ ε₀ : ℕ → ℝ, (∀ k, 0 < ε₀ k) ∧ Tendsto ε₀ atTop (𝓝 0) ∧
      ∀ η : ℕ → ℝ, (∀ k, ε₀ k ≤ η k) → Tendsto η atTop (𝓝 0) →
        IsTimeResolution (fun k ↦ O.π k (h k)) j J f η := by
  obtain ⟨δ, P, hδ0, hδ, rfl, rfl, rfl, hP⟩ := Q.exists_heatLimit hh hdyn
  obtain ⟨ε₁, h1, h1', h1r⟩ := P.exists_time_resolution f hf hf1
  have hfc := integrable_conj hf
  obtain ⟨ε₂, h2, h2', h2r⟩ := P.exists_time_resolution (fun t ↦ starRingEnd ℂ (f t)) hfc
    (by rw [integral_conj, hf1, map_one])
  refine ⟨fun k ↦ max (ε₁ k) (ε₂ k), fun k ↦ lt_max_of_lt_left (h1 k),
    by simpa using h1'.max h2', fun η hη hη0 g hg ζ ↦ ?_⟩
  have hpos (k) : 0 < η k := (lt_max_of_lt_left (h1 k)).trans_le (hη k)
  rcases hg with rfl | rfl
  · exact (tendsto_average_iff P hh hδ hP hf hpos hη0 ζ _).1
      (h1r η (fun k ↦ (le_max_left _ _).trans (hη k)) hη0 ζ)
  · exact (tendsto_average_iff P hh hδ hP hfc hpos hη0 ζ _).1
      (h2r η (fun k ↦ (le_max_right _ _).trans (hη k)) hη0 ζ)

/-- For a time resolution the represented averages converge strongly to the projection as well.
`module: scaling-limit-products.represented` -/
theorem IsVacuumScalingLimit.tendsto_represented_average {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ)
    (hh : ∀ k, IsSelfAdjoint (h k)) {f : ℝ → ℂ} (hf : Integrable f) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hres : IsTimeResolution (fun k ↦ O.π k (h k)) j J f η) :
    ∀ g ∈ ({f, fun t ↦ starRingEnd ℂ (f t)} : Set (ℝ → ℂ)), ∀ ζ : G,
      Tendsto (fun k ↦ σ k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
          exp (((t : ℂ) * Complex.I) • h k)) ζ) atTop
        (𝓝 (J (adjoint J.toContinuousLinearMap ζ))) := by
  intro g hg ζ
  have hgi : Integrable g := by
    rcases hg with rfl | rfl
    · exact hf
    · exact integrable_conj hf
  have hle (k) (t : ℝ) := NormedSpace.norm_exp_I_smul_le_one (hh k) t
  have hint (k) := hgi.dilation_smul (η k) (NormedSpace.continuous_exp_I_smul (h k))
    (hle k)
  set a : ∀ k, O.𝔄 k := fun k ↦
    ∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • exp (((t : ℂ) * Complex.I) • h k)
  have hna (k) : ‖a k‖ ≤ (∫ t, ‖g t‖) * 1 := norm_integral_dilation_smul_le hgi (hη k) (hle k)
  have h2 : Tendsto (fun k ↦ σ k (a k) ζ -
      j k (O.π k (a k) (adjoint (j k).toContinuousLinearMap ζ))) atTop (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε ↦
      (Q.eventually_norm_represented_sub_lt _ ζ hε).mono fun k hk ↦ by
        rw [dist_zero_right]; exact hk _ (hna k)
  have h4 := h2.add (hres g hg ζ)
  rw [zero_add] at h4
  refine h4.congr fun k ↦ ?_
  rw [map_integral_apply (O.π k) (hint k)]
  simp only [StarAlgHom.map_exp_smul]
  exact sub_add_cancel _ _

/-- With one time resolution for all observables, products of time averages of bounded stage
observables converge on the physical space, with their adjoints, to the products of the time
translates of the compressions, uniformly for bounded times. Every insertion has its own average.
This is for the represented dynamics `σ k (exp (i t (h k)))`;
`IsVacuumScalingLimit.eventually_norm_represented_sub_lt` gives the same limits for the dynamics
`exp (i t π(h k))` of the stages.
`module: scaling-limit-products.averaged` -/
theorem IsVacuumScalingLimit.tendsto_averaged_words {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) {f : ℝ → ℂ} (hf : Integrable f)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0))
    (hres : IsTimeResolution (fun k ↦ O.π k (h k)) j J f η)
    {m : ℕ} (x : Fin m → ∀ k, O.𝔄 k) (M : ℝ) (hM : ∀ i k, ‖x i k‖ ≤ M) (a : Fin m → G →L[ℂ] G)
    (ha : ∀ i ξ, Tendsto (fun k ↦ σ k (x i k) (J ξ)) atTop (𝓝 (a i (J ξ))))
    (ha' : ∀ i ξ, Tendsto (fun k ↦ σ k (star (x i k)) (J ξ)) atTop (𝓝 (adjoint (a i) (J ξ))))
    (T : ℝ) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ T) →
      let y : O.𝔄 k := (List.ofFn fun i ↦ ∫ s : ℝ, ((η k : ℂ)⁻¹ * f (s / η k)) •
        (exp ((((t i + s : ℝ) : ℂ) * Complex.I) • h k) * x i k *
          exp ((((-(t i + s) : ℝ) : ℂ) * Complex.I) • h k))).prod
      let b' : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i)
        (adjoint J.toContinuousLinearMap ∘L a i ∘L J.toContinuousLinearMap)).prod
      ‖σ k y (J ξ) - J (b' ξ)‖ < ε ∧ ‖σ k (star y) (J ξ) - J (adjoint b' ξ)‖ < ε := by
  obtain ⟨δ, P, hδ0, hδ, rfl, rfl, rfl, hP⟩ := Q.exists_heatLimit hh hdyn
  have h0 (k) := hP k ▸ P.heat_nonneg k
  let c (i) (k) (t : ℝ) : O.𝔄 k := exp (((t : ℂ) * Complex.I) • h k) * x i k *
    exp ((((-t : ℝ) : ℂ) * Complex.I) • h k)
  have hcc (i k) : Continuous (c i k) :=
    ((NormedSpace.continuous_exp_I_smul (h k)).mul continuous_const).mul
      ((NormedSpace.continuous_exp_I_smul (h k)).comp continuous_neg)
  have hcn (i k t) : ‖c i k t‖ ≤ M := NormedSpace.norm_conj_exp_le (hh k) (hM i k) t
  let z (i) (t : ℝ) (k) : O.𝔄 k := ∫ s : ℝ, ((η k : ℂ)⁻¹ * f (s / η k)) • c i k (t + s)
  have hci (i k) (t : ℝ) : Integrable fun s : ℝ ↦ ((η k : ℂ)⁻¹ * f (s / η k)) • c i k (t + s) :=
    hf.dilation_smul (η k) ((hcc i k).comp (continuous_const.add continuous_id))
      fun s ↦ hcn i k _
  have hz (i) (t : ℝ) (k) : timeTranslate (P.heat k) t (smearedProbe (P.heat k) (O.π k (x i k))
      (fun s ↦ (η k : ℂ)⁻¹ * f (s / η k))) = O.π k (z i t k) := by
    rw [smearedProbe_eq (W := O.π k (z i 0 k)) fun v ↦ ?_, hP k, timeTranslate_exp_map _ (hh k) _
      (h0 k), ← integral_const_mul_of_integrable (hci i k 0),
      ← integral_mul_const_of_integrable ((hci i k 0).const_mul _)]
    · congr 1
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      simp only [mul_smul_comm, smul_mul_assoc, zero_add, c, exp_I_smul_add_mul (h k) t s]
    · rw [map_integral_apply (O.π k) (hci i k 0)]
      simp only [zero_add, c, Complex.ofReal_neg, hP k, timeTranslate_exp_map _ (hh k) _ (h0 k)]
  refine eventually_words P Q T z (fun i t ↦ timeTranslate P.limitHeat t
    (adjoint P.limitEmb.toContinuousLinearMap ∘L a i ∘L P.limitEmb.toContinuousLinearMap))
    ((∫ t, ‖f t‖) * M)
    (fun i t k ↦ norm_integral_dilation_smul_le hf (hη k) fun s ↦ hcn i k _) (fun i ↦ ?_) ξ hε
  simp only [← hz]
  refine P.fullOutput_averaged f hf η hη hη0
    (fun ζ ↦ (tendsto_average_iff P hh hδ hP hf hη hη0 ζ _).2 (hres _ (.inl rfl) ζ))
    (fun ζ ↦ (tendsto_average_iff P hh hδ hP (integrable_conj hf) hη hη0 ζ _).2
      (hres _ (.inr rfl) ζ)) (fun k ↦ O.π k (x i k)) M
    (fun k ↦ (NonUnitalStarAlgHom.norm_apply_le (O.π k) _).trans (hM i k)) (a i)
    (fun ξ ↦ tendsto_stage Q _ M (hM i) _ (ha i ξ)) (fun ξ ↦ ?_) T
  simpa only [map_star, star_eq_adjoint] using
    tendsto_stage Q _ M (fun k ↦ (norm_star _).trans_le (hM i k)) _ (ha' i ξ)

/-- Limits of represented stage elements with one norm bound, uniform in a parameter `t` with `p t`,
are also limits for the actual operators of the stages, and the same for the adjoints. So the
statements of this file on `σ k` hold for `π k` as well. -/
theorem IsVacuumScalingLimit.eventually_stage_of_represented {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {X : H →L[ℂ] H} {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)} (Q : IsVacuumScalingLimit L h A X j J σ)
    {Θ : Type*} {p : Θ → Prop} (y : ∀ k, Θ → O.𝔄 k) (b : Θ → H →L[ℂ] H) (M : ℝ)
    (hy : ∀ k t, ‖y k t‖ ≤ M) (ξ : H)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t, p t →
      ‖σ k (y k t) (J ξ) - J (b t ξ)‖ < ε ∧ ‖σ k (star (y k t)) (J ξ) - J (adjoint (b t) ξ)‖ < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t, p t →
      (‖σ k (y k t) (J ξ) - J (b t ξ)‖ < ε ∧
        ‖σ k (star (y k t)) (J ξ) - J (adjoint (b t) ξ)‖ < ε) ∧
      ‖j k (O.π k (y k t) (adjoint (j k).toContinuousLinearMap (J ξ))) - J (b t ξ)‖ < ε ∧
      ‖j k (O.π k (star (y k t)) (adjoint (j k).toContinuousLinearMap (J ξ))) -
        J (adjoint (b t) ξ)‖ < ε := by
  have key {u v w : G} (h1 : ‖u - v‖ < ε / 2) (h2 : ‖u - w‖ < ε / 2) : ‖w - v‖ < ε := by
    rw [← sub_sub_sub_cancel_left _ _ u]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  filter_upwards [hr ε hε, hr (ε / 2) (half_pos hε),
    Q.eventually_norm_represented_sub_lt M (J ξ) (half_pos hε)] with k h1 h2 h3 t ht
  exact ⟨h1 t ht, key (h2 t ht).1 (h3 _ (hy k t)),
    key (h2 t ht).2 (h3 _ ((norm_star _).trans_le (hy k t)))⟩

end CftAnyons
