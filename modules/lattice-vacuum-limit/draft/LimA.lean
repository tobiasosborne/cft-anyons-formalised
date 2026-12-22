import CftAnyons.Results.Limits.VectorHeatLimit
import CftAnyons.Results.Limits.VectorLimit
import CftAnyons.Results.Limits.ObservableLimit
import CftAnyons.Results.Limits.HilbertDirectLimit
import CftAnyons.Results.Limits.EventualSupportAlgebra
import CftAnyons.Results.Limits.BareRotationLimit
import CftAnyons.Results.Limits.TowerHeatLimit
import CftAnyons.Results.Limits.VacuumGns
import CftAnyons.Results.Limits.GroundVectorLimit
import CftAnyons.Results.Limits.RepresentedAgreement
import CftAnyons.Results.Limits.AveragedProbes
import CftAnyons.Results.Limits.OutputWords
import CftAnyons.Defs.NetDynamics
import CftAnyons.Defs.LocalTower
import CftAnyons.Defs.CircleNet
import Mathlib.Analysis.CStarAlgebra.Hom

/-! Draft of `vacuum-scaling-limit`: L42 and L57 for any local observable tower with stage Hamiltonians. -/

open ContinuousLinearMap Filter Topology CftAnyons MeasureTheory
open scoped InnerProductSpace
open NormedSpace (exp)

noncomputable section
namespace CftAnyons
variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Def
variable [∀ k, CompleteSpace (K k)]

/-- The vacuum scaling limit of L94 §1: `G` with `j k` is the Hilbert direct limit of the stage spaces, `σ` the
representation of the observable limit, `J` the limit of the comparisons, and with `h k` the Hamiltonian of
stage `k` and `X` the heat of the net `A` at time one, both heats converge at every positive time and the
algebras of the eventual inner supports compress to the net.
`db: vacuum-scaling-limit` (proposed) -/
structure IsVacuumScalingLimit {S : StageTower K H} {O : S.Observables} (L : O.Local) (h : ∀ k, O.𝔄 k)
    (A : CircleNet H) (X : H →L[ℂ] H) (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)) : Prop where
  /-- The inclusions are compatible with the stage isometries. -/
  emb_step : ∀ k ψ, j (k + 1) (S.V k ψ) = j k ψ
  /-- Their ranges have dense union. -/
  dense_emb : Dense (⋃ k, Set.range (j k))
  /-- `J` is the strong limit of the comparisons. -/
  tendsto_emb : ∀ ξ, Tendsto (fun k ↦ j k (S.Λ k ξ)) atTop (𝓝 (J ξ))
  /-- The representation acts at every stage as the stage representation. -/
  rep_emb : ∀ k a ψ, σ k a (j k ψ) = j k (O.π k a ψ)
  /-- It is a representation of the observable limit. -/
  rep_step : ∀ k a, σ (k + 1) (O.α k a) = σ k a
  /-- The heats of the rings converge in trace norm. -/
  tendsto_heat : ∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm
    ((j k).toContinuousLinearMap ∘L exp ((-t : ℂ) • O.π k (h k)) ∘L adjoint (j k).toContinuousLinearMap -
      J.toContinuousLinearMap ∘L (X ^ t) ∘L adjoint J.toContinuousLinearMap)) atTop (𝓝 0)
  /-- The represented heats of the full stage families converge strongly. -/
  tendsto_rep_heat : ∀ t : ℝ, 0 < t → ∀ ζ, Tendsto (fun k ↦ σ k (exp ((-t : ℂ) • h k)) ζ) atTop
    (𝓝 (J ((X ^ t) (adjoint J.toContinuousLinearMap ζ))))
  /-- The algebras of the eventual inner supports compress to the net. -/
  compress : ∀ I, (fun Z ↦ adjoint J.toContinuousLinearMap ∘L Z ∘L J.toContinuousLinearMap) ''
    (L.eventualSupport σ I : Set (G →L[ℂ] G)) = A.algebras I
  /-- So do their elements that commute with the projection to the physical space. -/
  compress_reducing : ∀ I, (fun Z ↦ adjoint J.toContinuousLinearMap ∘L Z ∘L J.toContinuousLinearMap) ''
    ((L.eventualSupport σ I : Set (G →L[ℂ] G)) ∩
      Set.centralizer {J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap}) = A.algebras I

/-- The widths `η k` resolve the physical space `J H`: the averages of the time evolutions with the weight `f`
squeezed to width `η k`, and those with the conjugate weight, converge strongly to its projection.
`db: time-resolution-family` (proposed) -/
def IsTimeResolution (B : ∀ k, K k →L[ℂ] K k) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (J : H →ₗᵢ[ℂ] G) (f : ℝ → ℂ) (η : ℕ → ℝ) : Prop :=
  ∀ g ∈ ({f, fun t ↦ starRingEnd ℂ (f t)} : Set (ℝ → ℂ)), ∀ ζ : G,
    Tendsto (fun k ↦ j k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
      exp (((t : ℂ) * Complex.I) • B k) (adjoint (j k).toContinuousLinearMap ζ))) atTop
      (𝓝 (J (adjoint J.toContinuousLinearMap ζ)))
end Def

variable [∀ k, FiniteDimensional ℂ (K k)]
  {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
  {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
  {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}

private theorem adjoint_emb {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (j : E →ₗᵢ[ℂ] F) (φ : E) :
    adjoint j.toContinuousLinearMap (j φ) = φ :=
  ext_inner_left ℂ fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right]; exact j.inner_map_map _ _

private theorem map_exp_smul {𝔄 E : Type*} [CStarAlgebra 𝔄] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) (a : 𝔄) (z : ℂ) : φ (exp (z • a)) = exp (z • φ a) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x ↦
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm
  rw [NormedSpace.map_exp φ hc, map_smul]

omit [∀ k, FiniteDimensional ℂ (K k)] in
private theorem norm_carry_step [∀ k, CompleteSpace (K k)] {S : StageTower K H} (O : S.Observables) (k : ℕ)
    (x : O.𝔄 k) : ‖O.α k x‖ = ‖x‖ := by
  exact NonUnitalStarAlgHom.norm_map (O.α k) (O.injective_α k) x

private theorem norm_unitary_le {𝔄 : Type*} [CStarAlgebra 𝔄] (u : unitary 𝔄) : ‖(u : 𝔄)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial 𝔄 with h | h
  · rw [Subsingleton.elim (u : 𝔄) 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_coe_unitary u).le

omit [CompleteSpace G] in
private theorem emb_eq_stageIsometry (S : StageTower K H) (hj : ∀ k ψ, j (k + 1) (S.V k ψ) = j k ψ)
    {m k : ℕ} (hmk : m ≤ k) (ψ : K m) : j m ψ = j k (S.stageIsometry hmk ψ) := by
  induction k, hmk using Nat.le_induction with
  | base => rw [S.stageIsometry_refl]; rfl
  | succ k hmk ih => rw [S.stageIsometry_succ hmk, ih]; exact (hj k _).symm

/-- `exists`. The limit exists. -/
theorem exists_isVacuumScalingLimit.{w} {K : ℕ → Type w} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} (L : O.Local) (h : ∀ k, O.𝔄 k) (A : CircleNet H)
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (hdyn : NetDynamics A.vacuum Rot X)
    (hHaag : A.IsHaagDual) (hinner : A.IsInnerContinuous) (hrep : L.Represents A)
    (hheat : ∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm
      (exp ((-t : ℂ) • O.π k (h k)) - S.Λ k ∘L (X ^ t) ∘L adjoint (S.Λ k))) atTop (𝓝 0))
    (hbound : ∀ t : ℝ, 0 < t → ∃ c : ℝ, ∀ k, ‖exp ((-t : ℂ) • h k)‖ ≤ c) :
    ∃ (G : Type w) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G) (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)),
      IsVacuumScalingLimit L h A X j J σ := by
  obtain ⟨G, _, _, _, j, hj, hdense⟩ := exists_hilbertDirectLimit S.V
  obtain ⟨J, hJ, -⟩ := S.exists_isometry_tendsto j hj
  obtain ⟨σ, hσ, hσα⟩ := O.exists_limitRep j hj hdense
  have hX := hdyn.extendedTraceNorm_rpow_ne_top
  have h3 (t : ℝ) (ht : 0 < t) := tendsto_extendedTraceNorm_heat_of_comparison j J S.Λ S.norm_le_one hJ
    (fun k ↦ exp ((-t : ℂ) • O.π k (h k))) (X ^ t) CFC.rpow_nonneg
    (by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ CFC.rpow_nonneg).1 ?_
      rw [CFC.norm_rpow X ht hdyn.nonneg]
      exact Real.rpow_le_one (norm_nonneg _)
        ((CStarAlgebra.norm_le_one_iff_of_nonneg X hdyn.nonneg).2 hdyn.le_one) ht.le) (hX t ht) (hheat t ht)
  have hc := fun k l hkl x ↦ O.apply_carry σ hσα (k := k) (l := l) hkl x
  refine ⟨G, _, _, _, j, J, σ, hj, hdense, hJ, hσ, hσα, h3, fun t ht ↦ ?_,
    L.compress_eventualSupport A hHaag hinner hrep j J hJ σ hσ hc,
    L.compress_eventualSupport_inter_centralizer A hHaag hinner hrep j J hJ σ hσ hc⟩
  obtain ⟨c, hc⟩ := hbound t ht
  refine tendsto_represented_heat j J _ (X ^ t) (h3 t ht) hdense (fun k ↦ σ k (exp ((-t : ℂ) • h k))) c
    (fun k ↦ (NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans (hc k)) fun m k hmk ψ ↦ ?_
  rw [emb_eq_stageIsometry S hj hmk ψ, hσ, adjoint_emb, map_exp_smul]

namespace IsVacuumScalingLimit

/-- `heat_limit`. With energy shifts that tend to zero the limit is a heat limit in the sense of L60, so all
verified theorems on heat limits apply. -/
theorem exists_heatLimit (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) :
    ∃ (δ : ℕ → ℝ) (P : HeatLimit atTop K G H), (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      P.emb = j ∧ P.limitEmb = J ∧ P.limitHeat = X ∧
      ∀ k, P.heat k = exp (-(O.π k (h k) + (δ k : ℂ) • 1)) := by
  sorry

/-- `evolution`. Both real time evolutions converge strongly on the physical space, uniformly on bounded times. -/
theorem tendsto_evolution (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) (T : ℝ) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖j k (exp (((t : ℂ) * Complex.I) • O.π k (h k)) (adjoint (j k).toContinuousLinearMap (J ξ))) -
        J (stripUnitary X t ξ)‖ < ε ∧
      ‖σ k (exp (((t : ℂ) * Complex.I) • h k)) (J ξ) - J (stripUnitary X t ξ)‖ < ε := by
  sorry

/-- `words`. Fixed ordered products of time translates of stage observables that act on the physical space like
operators `b i` of the net converge there, with adjoints, uniformly for independent times in a bounded set. -/
theorem tendsto_words (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) {m : ℕ} (x : Fin m → ∀ k, O.𝔄 k) (M : ℝ) (hM : ∀ i k, ‖x i k‖ ≤ M)
    (b : Fin m → H →L[ℂ] H) (hb : ∀ i ξ, Tendsto (fun k ↦ σ k (x i k) (J ξ)) atTop (𝓝 (J (b i ξ))))
    (hb' : ∀ i ξ, Tendsto (fun k ↦ σ k (star (x i k)) (J ξ)) atTop (𝓝 (J (adjoint (b i) ξ))))
    (T : ℝ) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ T) →
      let y : O.𝔄 k := (List.ofFn fun i ↦ exp (((t i : ℂ) * Complex.I) • h k) * x i k *
        exp (((-t i : ℂ) * Complex.I) • h k)).prod
      let b' : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i) (b i)).prod
      ‖σ k y (J ξ) - J (b' ξ)‖ < ε ∧ ‖σ k (star y) (J ξ) - J (adjoint b' ξ)‖ < ε := by
  sorry

/-- `reducing`. A fixed observable whose representative commutes with the projection to the physical space
satisfies the hypotheses of `words` with its compression. -/
theorem reducing (Q : IsVacuumScalingLimit L h A X j J σ) {m : ℕ} (x : ∀ k, O.𝔄 k)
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
  have hJJ (ξ) : adjoint J.toContinuousLinearMap (J ξ) = ξ := adjoint_emb J ξ
  have hred' : Commute (σ m (star (x m))) (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap) := by
    have h1 := hred.star_star
    rw [← map_star] at h1
    have h2 : star (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap) =
        J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rwa [h2] at h1
  have key (y : G →L[ℂ] G) (hy : Commute y (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap)) (ξ) :
      J (adjoint J.toContinuousLinearMap (y (J ξ))) = y (J ξ) := by
    have := (DFunLike.congr_fun hy.eq (J ξ)).symm
    change J (adjoint J.toContinuousLinearMap (y (J ξ))) = y (J (adjoint J.toContinuousLinearMap (J ξ))) at this
    rwa [hJJ] at this
  refine ⟨?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · have hn (k) (hk : m ≤ k) : ‖x k‖ = ‖x m‖ := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih => rw [hx k hk, ← ih]; exact norm_carry_step O k _
    refine ⟨∑ i ∈ Finset.range (m + 1), ‖x i‖, fun k ↦ ?_⟩
    rcases le_total m k with hk | hk
    · rw [hn k hk]
      exact Finset.single_le_sum (f := fun i ↦ ‖x i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self m))
    · exact Finset.single_le_sum (f := fun i ↦ ‖x i‖) (fun i _ ↦ norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    rw [hs k hk]
    exact key _ hred ξ
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    have hb : adjoint b = adjoint J.toContinuousLinearMap ∘L σ m (star (x m)) ∘L J.toContinuousLinearMap := by
      simp only [b, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, map_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.comp_assoc]
    rw [map_star, hs k hk, ← map_star, hb]
    exact key _ hred' ξ

/-- `representatives`. The local representatives of L42 (2) satisfy the hypotheses of `words`: every operator of
the net in `I₀` has bounded stage representatives, eventually supported in any larger arc. -/
theorem representatives (Q : IsVacuumScalingLimit L h A X j J σ) (hrep : L.Represents A) ⦃I₀ I : ProperArc⦄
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

/-- `resolution`. There is one sequence of widths tending to zero, and with it every slower one, that resolves the
physical space. -/
theorem exists_timeResolution (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) (f : ℝ → ℂ) (hf : Integrable f) (hf1 : ∫ u, f u = 1) :
    ∃ ε₀ : ℕ → ℝ, (∀ k, 0 < ε₀ k) ∧ Tendsto ε₀ atTop (𝓝 0) ∧
      ∀ η : ℕ → ℝ, (∀ k, ε₀ k ≤ η k) → Tendsto η atTop (𝓝 0) → IsTimeResolution (fun k ↦ O.π k (h k)) j J f η := by
  sorry

/-- `averaged`. With one time resolution for all observables, products of time averages of arbitrary bounded stage
observables converge on the physical space, with adjoints, to the products of the time translates of their
compressions. Every insertion has its own average. -/
theorem tendsto_averaged_words (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) {f : ℝ → ℂ} (hf : Integrable f) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hη0 : Tendsto η atTop (𝓝 0)) (hres : IsTimeResolution (fun k ↦ O.π k (h k)) j J f η)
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
  sorry

/-- `vacuum`. For surjective stage representations the limit representation is irreducible and `G` with `J Ω` is
the GNS space of the limit of the ground states of the Hamiltonians. -/
theorem vacuum (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) (hsurj : ∀ k, Function.Surjective (O.π k)) :
    Set.centralizer (⋃ k, Set.range (σ k)) ⊆ Set.range (fun z : ℂ ↦ z • (1 : G →L[ℂ] G)) ∧
    Dense (⋃ k, Set.range fun a : O.𝔄 k ↦ σ k a (J A.vacuum)) ∧
    ∀ (ω : ∀ k, K k) (E : ℕ → ℝ), (∀ k, ‖ω k‖ = 1) → (∀ k, O.π k (h k) (ω k) = (E k : ℂ) • ω k) →
      (∀ k, (E k : ℂ) • 1 ≤ O.π k (h k)) →
      Tendsto E atTop (𝓝 0) ∧
      (∃ θ : ℕ → ℂ, (∀ k, ‖θ k‖ = 1) ∧ Tendsto (fun k ↦ θ k • j k (ω k)) atTop (𝓝 (J A.vacuum))) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ᶠ k in atTop, ∀ ψ : K k, ⟪ω k, ψ⟫_ℂ = 0 →
        (E k + s) * ‖ψ‖ ^ 2 ≤ (⟪ψ, O.π k (h k) ψ⟫_ℂ).re) ∧
      ∀ m (x : ∀ k, O.𝔄 k), (∀ k, m ≤ k → x (k + 1) = O.α k (x k)) →
        Tendsto (fun k ↦ ⟪ω k, O.π k (x k) (ω k)⟫_ℂ) atTop
          (𝓝 ⟪J A.vacuum, σ m (x m) (J A.vacuum)⟫_ℂ) := by
  sorry

/-- `rotation`. Unitaries of the stages that act on the comparisons as rotations by `s k` converge, on the ring and
in the representation. -/
theorem tendsto_rotation (Q : IsVacuumScalingLimit L h A X j J σ) (hRot : A.IsRotationCovariant Rot)
    (ρ : ∀ k, unitary (O.𝔄 k)) (s : ℕ → ℝ)
    (hρ : ∀ k, O.π k (ρ k) ∘L S.Λ k = S.Λ k ∘L (Rot (s k) : H →L[ℂ] H)) (q : ℕ → ℤ) (u : ℝ)
    (hq : Tendsto (fun k ↦ (q k : ℝ) * s k) atTop (𝓝 u)) (ξ : H) :
    Tendsto (fun k ↦ j k (O.π k ((ρ k ^ q k : unitary (O.𝔄 k)) : O.𝔄 k)
      (adjoint (j k).toContinuousLinearMap (J ξ)))) atTop (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) ∧
    Tendsto (fun k ↦ σ k ((ρ k ^ q k : unitary (O.𝔄 k)) : O.𝔄 k) (J ξ)) atTop
      (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) := by
  have hπ (k) : ((O.π k ((ρ k ^ q k : unitary (O.𝔄 k)) : O.𝔄 k)) : K k →L[ℂ] K k) =
      ((Unitary.map (StarMonoidHom.ofClass (O.π k)) (ρ k) ^ q k : unitary (K k →L[ℂ] K k)) :
        K k →L[ℂ] K k) := by
    rw [← map_zpow]; rfl
  have hR0 : (Rot 0 : H →L[ℂ] H) = 1 := by rw [hRot.map_zero]; rfl
  have hRa (s t) : (Rot (s + t) : H →L[ℂ] H) = (Rot s : H →L[ℂ] H) ∘L (Rot t : H →L[ℂ] H) := by
    rw [hRot.map_add]; rfl
  constructor
  · simp only [hπ]
    exact tendsto_emb_zpow_comp_adjoint j J S.Λ S.norm_le_one Q.tendsto_emb (fun t ↦ (Rot t : H →L[ℂ] H))
      hR0 hRa hRot.continuous _ s hρ q u hq ξ
  · exact tendsto_represented_zpow j J S.Λ S.norm_le_one Q.tendsto_emb (fun t ↦ (Rot t : H →L[ℂ] H))
      hR0 hRa hRot.continuous _ s hρ q u hq _ 1
      (fun k ↦ (NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans (norm_unitary_le _))
      (fun k ψ ↦ by rw [Q.rep_emb, hπ]) ξ

/-- `unique`. The limit is unique up to a unique unitary. -/
theorem unique (Q : IsVacuumScalingLimit L h A X j J σ) {G' : Type*} [NormedAddCommGroup G']
    [InnerProductSpace ℂ G'] [CompleteSpace G'] {j' : ∀ k, K k →ₗᵢ[ℂ] G'} {J' : H →ₗᵢ[ℂ] G'}
    {σ' : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G' →L[ℂ] G')} (Q' : IsVacuumScalingLimit L h A X j' J' σ') :
    ∃! U : G ≃ₗᵢ[ℂ] G', (∀ k ψ, U (j k ψ) = j' k ψ) ∧ (∀ ξ, U (J ξ) = J' ξ) ∧
      ∀ k a ζ, U (σ k a ζ) = σ' k a (U ζ) := by
  sorry

end IsVacuumScalingLimit
end CftAnyons
