/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.TimeResolutionFamily
public import CftAnyons.Defs.TimeTranslate
import CftAnyons.ForMathlib.FourierDilation
import CftAnyons.ForMathlib.UnitaryExponential
import CftAnyons.Results.Fusion.LatticeVacuumLimit
import CftAnyons.Results.Limits.ReducingProducts
import CftAnyons.Results.Limits.ScalingLimitProducts
import CftAnyons.Results.Limits.ScalingLimitVacuum
import CftAnyons.Results.Limits.VacuumScalingLimit

/-!
# The clauses of the common vacuum theorem for a lattice realised net

For one lattice realisation of a net this lists the clauses of L94 §1: the growth of the rings, both
heats and the interval algebras, both real-time evolutions, products of reducing representatives, of
lattice representatives and of time averages, the vacuum as limit of the ground states, and the
rotations. It says nothing about the existence of a realisation.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter MeasureTheory Topology
open NormedSpace (exp)
open scoped InnerProductSpace

namespace CategoryTheory.Center

/- UNFINISHED. This is a private copy of the output `lattice-time-width.inverse_cells`, which is not
in Lean yet. Once `CftAnyons.Results.Fusion.LatticeTimeWidth` exists, import it and delete this
copy. -/
private theorem LatticeVacuumModel.isTimeResolution_inv
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
    {W : LatticeSchedule Y T.n T.d T.c}
    (𝓛 : LatticeVacuumModel Y Y' T W) (hn : 2 ≤ T.n 0)
    (hc : ∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k)
    (hdyn : NetDynamics A.vacuum Rot X)
    {j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ) {f : ℝ → ℂ} (hf : Integrable f)
    (hf1 : ∫ u, f u = 1) :
    IsTimeResolution (fun k ↦ stageProjection Y _ (𝓛.h k)) j J f fun k ↦ (T.n k : ℝ)⁻¹ := by
  sorry

section Stages

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [∀ k, FiniteDimensional ℂ (K k)]
  {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
  {X : H →L[ℂ] H} {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
  {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}

/-- Step <1>4: limits of represented stage elements with one norm bound, uniform in a parameter `t`
with `p t`, are limits on the stages, and the same for the adjoints. -/
private theorem eventually_stage_of_represented (Q : IsVacuumScalingLimit L h A X j J σ)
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

end Stages

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The clauses of L94 §1, one by one, for one lattice realisation of a net. The lattice models are
those of the realisation: local self-adjoint terms, the coarse-cell period and unital local
embeddings are fields of `LatticeVacuumModel`. Every element of the norm closure of the observables
is covered by (6), as a norm limit of a bounded sequence `x k`. On the trivial site `1 ⊕ 1` the
rings do not see the category, and the only net that Lean knows to be lattice realised is the
trivial one. `module: lattice-realisation-clauses.clauses` -/
theorem IsLatticeRealised.clauses
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y']
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (hdyn : NetDynamics A.vacuum Rot X) (hA : IsLatticeRealised Y Y' A Rot X) :
    ∃ (T : FiniteSpinTower A Rot X) (W : LatticeSchedule Y T.n T.d T.c)
      (𝓛 : LatticeVacuumModel Y Y' T W)
      (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
      (σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
      -- (1) the rings grow and the range of the terms is logarithmic
      (StrictMono W.size ∧
        (∀ k, ((2 * W.m k : ℕ) : ℝ) ≤ 2 * W.logBound * (1 + Real.log (W.size k))) ∧
        Tendsto (fun k ↦ ((2 * W.m k : ℕ) : ℝ) / W.size k) atTop (𝓝 0)) ∧
      -- (2) both heats and the interval algebras
      IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ ∧
      -- (3) both real-time evolutions, locally uniformly in time
      (∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ S →
        ‖j k (exp (((t : ℂ) * Complex.I) • stageProjection Y _ (𝓛.h k))
          (adjoint (j k).toContinuousLinearMap (J ξ))) - J (stripUnitary X t ξ)‖ < ε ∧
        ‖σ k (exp (((t : ℂ) * Complex.I) • 𝓛.h k)) (J ξ) - J (stripUnitary X t ξ)‖ < ε) ∧
      -- (4) products of the reducing representatives, with adjoints: every net operator has one in
      -- `M(I)`
      (∀ (I : ProperArc), ∀ a ∈ A.algebras I, ∃ Z ∈ 𝓛.loc.eventualSupport σ I,
        Commute Z (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap) ∧
          adjoint J.toContinuousLinearMap ∘L Z ∘L J.toContinuousLinearMap = a) ∧
      (∀ (m : ℕ) (Z : Fin m → G →L[ℂ] G),
        (∀ i, Commute (Z i) (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap)) →
          ∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ S) →
            let R : ℝ → G →L[ℂ] G := fun s ↦ (j k).toContinuousLinearMap ∘L
              exp (((s : ℂ) * Complex.I) • stageProjection Y _ (𝓛.h k)) ∘L
                adjoint (j k).toContinuousLinearMap
            let y : G →L[ℂ] G := (List.ofFn fun i ↦
              σ k (exp (((t i : ℂ) * Complex.I) • 𝓛.h k)) * Z i *
              σ k (exp (((-t i : ℂ) * Complex.I) • 𝓛.h k))).prod
            let z : G →L[ℂ] G := (List.ofFn fun i ↦ R (t i) * Z i * R (-t i)).prod
            let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i)
              (adjoint J.toContinuousLinearMap ∘L Z i ∘L J.toContinuousLinearMap)).prod
            (‖y (J ξ) - J (b ξ)‖ < ε ∧ ‖adjoint y (J ξ) - J (adjoint b ξ)‖ < ε) ∧
              ‖z (J ξ) - J (b ξ)‖ < ε ∧ ‖adjoint z (J ξ) - J (adjoint b ξ)‖ < ε) ∧
      -- (5) every net operator has lattice representatives in each slightly larger arc, with the
      -- same products
      (∀ I I' : ProperArc, I.CompactlyInside I' → ∀ a ∈ A.algebras I,
        ∃ (x : ∀ k, StageAlgebra C Y (W.size k)) (M : ℝ), (∀ᶠ k in atTop, x k ∈ 𝓛.loc.arc k I') ∧
          (∀ k, ‖x k‖ ≤ M) ∧
          (∀ ξ, Tendsto (fun k ↦ σ k (x k) (J ξ)) atTop (𝓝 (J (a ξ)))) ∧
          ∀ ξ, Tendsto (fun k ↦ σ k (star (x k)) (J ξ)) atTop (𝓝 (J (adjoint a ξ)))) ∧
      (∀ (m : ℕ) (x : Fin m → ∀ k, StageAlgebra C Y (W.size k)) (M : ℝ) (a : Fin m → H →L[ℂ] H),
        (∀ i k, ‖x i k‖ ≤ M) →
        (∀ i ξ, Tendsto (fun k ↦ σ k (x i k) (J ξ)) atTop (𝓝 (J (a i ξ)))) →
        (∀ i ξ, Tendsto (fun k ↦ σ k (star (x i k)) (J ξ)) atTop (𝓝 (J (adjoint (a i) ξ)))) →
          ∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ S) →
            let y : StageAlgebra C Y (W.size k) := (List.ofFn fun i ↦
              exp (((t i : ℂ) * Complex.I) • 𝓛.h k) * x i k *
                exp (((-t i : ℂ) * Complex.I) • 𝓛.h k)).prod
            let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i) (a i)).prod
            (‖σ k y (J ξ) - J (b ξ)‖ < ε ∧ ‖σ k (star y) (J ξ) - J (adjoint b ξ)‖ < ε) ∧
              ‖j k (stageProjection Y _ y (adjoint (j k).toContinuousLinearMap (J ξ))) -
                J (b ξ)‖ < ε ∧
              ‖j k (stageProjection Y _ (star y) (adjoint (j k).toContinuousLinearMap (J ξ))) -
                J (adjoint b ξ)‖ < ε) ∧
      -- (6) one width `1/n` for all observables: the averaged evolutions converge to the physical
      -- projection, and products of averages of arbitrary bounded observables converge, with
      -- adjoints
      (∀ f : ℝ → ℂ, Integrable f → ∫ s, f s = 1 →
        IsTimeResolution (fun k ↦ stageProjection Y _ (𝓛.h k)) j J f (fun k ↦ (T.n k : ℝ)⁻¹) ∧
        (∀ g ∈ ({f, fun t ↦ starRingEnd ℂ (f t)} : Set (ℝ → ℂ)), ∀ ζ : G,
          Tendsto (fun k ↦ σ k (∫ t : ℝ, ((((T.n k : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * g (t / (T.n k : ℝ)⁻¹)) •
            exp (((t : ℂ) * Complex.I) • 𝓛.h k)) ζ) atTop
              (𝓝 (J (adjoint J.toContinuousLinearMap ζ)))) ∧
        ∀ (m : ℕ) (x : Fin m → ∀ k, StageAlgebra C Y (W.size k)) (M : ℝ) (a : Fin m → G →L[ℂ] G),
          (∀ i k, ‖x i k‖ ≤ M) →
          (∀ i ξ, Tendsto (fun k ↦ σ k (x i k) (J ξ)) atTop (𝓝 (a i (J ξ)))) →
          (∀ i ξ, Tendsto (fun k ↦ σ k (star (x i k)) (J ξ)) atTop (𝓝 (adjoint (a i) (J ξ)))) →
          ∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ S) →
            let y : StageAlgebra C Y (W.size k) := (List.ofFn fun i ↦ ∫ s : ℝ,
              ((((T.n k : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * f (s / (T.n k : ℝ)⁻¹)) •
                (exp ((((t i + s : ℝ) : ℂ) * Complex.I) • 𝓛.h k) * x i k *
                  exp ((((-(t i + s) : ℝ) : ℂ) * Complex.I) • 𝓛.h k))).prod
            let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i)
              (adjoint J.toContinuousLinearMap ∘L a i ∘L J.toContinuousLinearMap)).prod
            (‖σ k y (J ξ) - J (b ξ)‖ < ε ∧ ‖σ k (star y) (J ξ) - J (adjoint b ξ)‖ < ε) ∧
              ‖j k (stageProjection Y _ y (adjoint (j k).toContinuousLinearMap (J ξ))) -
                J (b ξ)‖ < ε ∧
              ‖j k (stageProjection Y _ (star y) (adjoint (j k).toContinuousLinearMap (J ξ))) -
                J (adjoint b ξ)‖ < ε) ∧
      -- (7) the vacuum: `J Ω` is cyclic with a pure state, and it is the limit of the ground
      -- states of the rings
      (Set.centralizer (⋃ k, Set.range (σ k)) ⊆ Set.range (fun z : ℂ ↦ z • (1 : G →L[ℂ] G)) ∧
        Dense (⋃ k, Set.range fun a : StageAlgebra C Y (W.size k) ↦ σ k a (J A.vacuum)) ∧
        ∀ (ω : ∀ k, NeutralRing C Y (W.size k)) (E : ℕ → ℝ), (∀ k, ‖ω k‖ = 1) →
          (∀ k, stageProjection Y _ (𝓛.h k) (ω k) = (E k : ℂ) • ω k) →
          (∀ k, (E k : ℂ) • 1 ≤ stageProjection Y _ (𝓛.h k)) →
          Tendsto E atTop (𝓝 0) ∧
          (∃ θ : ℕ → ℂ, (∀ k, ‖θ k‖ = 1) ∧ Tendsto (fun k ↦ θ k • j k (ω k)) atTop
            (𝓝 (J A.vacuum))) ∧
          (∃ s : ℝ, 0 < s ∧ ∀ᶠ k in atTop, ∀ ψ : NeutralRing C Y (W.size k), ⟪ω k, ψ⟫_ℂ = 0 →
            (E k + s) * ‖ψ‖ ^ 2 ≤ (⟪ψ, stageProjection Y _ (𝓛.h k) ψ⟫_ℂ).re) ∧
          ∀ m (x : ∀ k, StageAlgebra C Y (W.size k)), (∀ k, m ≤ k → x (k + 1) = 𝓛.α k (x k)) →
            Tendsto (fun k ↦ ⟪ω k, stageProjection Y _ (x k) (ω k)⟫_ℂ) atTop
              (𝓝 ⟪J A.vacuum, σ m (x m) (J A.vacuum)⟫_ℂ)) ∧
      -- (8) rotations by whole groups, on the rings and represented
      ∃ ρ : ∀ k, unitary (StageAlgebra C Y (W.size k)),
        (∀ k, IsStageRotation Y Y' (W.size k) (ρ k)) ∧
        ∀ (q : ℕ → ℤ) (r : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / T.n k)) atTop (𝓝 r) → ∀ ξ,
          let r' := fun k ↦
            (((ρ k ^ (W.R k * W.m k)) ^ q k : unitary (StageAlgebra C Y (W.size k))) :
              StageAlgebra C Y (W.size k))
          Tendsto (fun k ↦ j k (stageProjection Y _ (r' k)
            (adjoint (j k).toContinuousLinearMap (J ξ)))) atTop (𝓝 (J ((Rot r : H →L[ℂ] H) ξ))) ∧
          Tendsto (fun k ↦ σ k (r' k) (J ξ)) atTop (𝓝 (J ((Rot r : H →L[ℂ] H) ξ))) := by
  obtain ⟨T, W, 𝓛, G, _, _, _, j, J, σ, hn, hc, hrep, hsurj, Q, hrot⟩ := hA
  have hh := 𝓛.isSelfAdjoint
  have hn0 (k) : k + 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  have hpos (k) : 0 < (T.n k : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 ((Nat.succ_pos _).trans_le (hn0 k)))
  have hlim : Tendsto (fun k ↦ (T.n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun k ↦ (Nat.le_add_right k 2).trans (hn0 k)) tendsto_id))
  refine ⟨T, W, 𝓛, G, _, _, _, j, J, σ, W.sizes hn T.n_succ, Q,
    fun S ξ ε hε ↦ Q.tendsto_evolution hh hdyn S ξ hε, fun I a ha ↦ ?_,
    fun m Z hZ S ξ ε hε ↦ Q.tendsto_reducing_words hh hdyn Z hZ S ξ hε,
    fun I I' hI a ha ↦ Q.representatives hrep hI a ha,
    fun m x M a hM ha ha' S ξ ε hε ↦ ?_, fun f hf hf1 ↦ ?_, Q.vacuum hh hdyn hsurj, hrot⟩
  · rw [← SetLike.mem_coe, ← Q.compress_reducing I] at ha
    obtain ⟨Z, ⟨hZ, hZ'⟩, rfl⟩ := ha
    exact ⟨Z, hZ, (hZ' _ rfl).symm, rfl⟩
  · exact eventually_stage_of_represented Q _ _ (max 1 M ^ m)
      (fun k t ↦ CStarRing.norm_prod_ofFn_le _ fun i ↦ by
        simpa only [Complex.ofReal_neg] using NormedSpace.norm_conj_exp_le (hh k) (hM i k) (t i)) ξ
      (fun ε hε ↦ Q.tendsto_words hh hdyn x M hM a ha ha' S ξ hε) hε
  · have hres := 𝓛.isTimeResolution_inv hn hc hdyn Q hf hf1
    refine ⟨hres, Q.tendsto_represented_average hh hf hpos hres,
      fun m x M a hM ha ha' S ξ ε hε ↦ ?_⟩
    have hle (i k) (r : ℝ) := norm_integral_dilation_smul_le hf (hpos k)
      (c := fun s ↦ exp ((((r + s : ℝ) : ℂ) * Complex.I) • 𝓛.h k) * x i k *
        exp ((((-(r + s) : ℝ) : ℂ) * Complex.I) • 𝓛.h k))
      fun s ↦ NormedSpace.norm_conj_exp_le (hh k) (hM i k) (r + s)
    exact eventually_stage_of_represented Q _ _ (max 1 ((∫ t, ‖f t‖) * M) ^ m)
      (fun k (t : Fin m → ℝ) ↦ CStarRing.norm_prod_ofFn_le _ fun i ↦ hle i k (t i)) ξ
      (fun ε hε ↦ Q.tendsto_averaged_words hh hdyn hf hpos hlim hres x M hM a ha ha' S ξ hε) hε

end CategoryTheory.Center
