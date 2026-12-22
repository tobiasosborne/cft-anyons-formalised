/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.SectorScalingLimit
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.VacuumScalingLimit
import CftAnyons.Defs.StripUnitaryExponential
import CftAnyons.ForMathlib.IsometricTowerRep
import CftAnyons.ForMathlib.RpowLeOne
import CftAnyons.ForMathlib.ShiftedHeatConvergence
import CftAnyons.Results.Limits.BareRotationLimit
import CftAnyons.Results.Limits.ExtendedTraceNorm
import CftAnyons.Results.Limits.HeatFunctions
import CftAnyons.Results.Limits.HilbertDirectLimit
import CftAnyons.Results.Limits.ObservableLimit
import CftAnyons.Results.Limits.VectorHeatLimit
import CftAnyons.Results.Limits.VectorLimit
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The scaling limit of one sector

This is L42 and L57 §1 for the tower of one sector, as in the last paragraph of L68 §2. If the stage
heats approach `X ^ t` with `0 ≤ X ≤ 1` and finite trace norms, the heats of the observables stay
bounded and the stage representations are onto, the tower has an irreducible scaling limit, unique
up to one unitary. In every such limit the represented and the actual operators agree on fixed
vectors, both real time evolutions converge to that of `X`, and so do rotations that act on the
comparisons. No vector fixed by `X` is assumed.
-/

@[expose] public section

noncomputable section

universe w

open ContinuousLinearMap Filter Topology
open NormedSpace (exp)

namespace CftAnyons

local instance instCompleteSpaceSectorScalingLimit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

private theorem exists_eq_smul_one_of_commute {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] [∀ k, CompleteSpace (K k)] {G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : StageTower K H} (O : S.Observables)
    (hπ : ∀ k, Function.Surjective (O.π k)) {j : ∀ k, K k →ₗᵢ[ℂ] G}
    (hj : ∀ k ψ, j (k + 1) (S.V k ψ) = j k ψ) (hdense : Dense (⋃ k, Set.range (j k)))
    {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)} (hσ : ∀ k a ψ, σ k a (j k ψ) = j k (O.π k a ψ))
    (hσα : ∀ k a, σ (k + 1) (O.α k a) = σ k a) (T : G →L[ℂ] G)
    (hT : ∀ k a, Commute T (σ k a)) : ∃ c : ℂ, T = c • 1 := by
  obtain ⟨c, hc⟩ := O.limitRep_centralizer j hj hdense hπ σ hσ hσα (a := T) <| by
    rintro _ ⟨_, ⟨k, rfl⟩, a, rfl⟩
    exact (hT k a).symm.eq
  exact ⟨c, hc.symm⟩

/-- The scaling limit of one sector exists if the stage heats approach the powers of `X`, the heats
of the observables are bounded in `k` at every positive time and the stage representations are onto.
`module: sector-scaling-limit.exists` -/
theorem exists_isSectorScalingLimit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K : ℕ → Type w} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} (hπ : ∀ k, Function.Surjective (O.π k))
    (h : ∀ k, O.𝔄 k) {X : H →L[ℂ] H} (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hX : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤)
    (hheat : ∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm
      (exp ((-t : ℂ) • O.π k (h k)) - S.Λ k ∘L (X ^ t) ∘L adjoint (S.Λ k))) atTop (𝓝 0))
    (hbound : ∀ t : ℝ, 0 < t → ∃ c : ℝ, ∀ k, ‖exp ((-t : ℂ) • h k)‖ ≤ c) :
    ∃ (G : Type w) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G) (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)),
      IsSectorScalingLimit h X j J σ := by
  obtain ⟨G, _, _, _, j, hj, hdense⟩ := exists_hilbertDirectLimit S.V
  obtain ⟨J, hJ, -⟩ := S.exists_isometry_tendsto j hj
  obtain ⟨σ, hσ, hσα⟩ := O.exists_limitRep j hj hdense
  have h3 (t : ℝ) (ht : 0 < t) :=
    tendsto_extendedTraceNorm_heat_of_comparison j J S.Λ S.norm_le_one hJ
    (fun k ↦ exp ((-t : ℂ) • O.π k (h k))) (X ^ t) CFC.rpow_nonneg
    (CFC.rpow_le_one_of_nonneg_of_le_one hX0 hX1 ht) (hX t ht) (hheat t ht)
  refine ⟨G, _, _, _, j, J, σ, hj, hdense, hJ, hσ, hσα,
    exists_eq_smul_one_of_commute O hπ hj hdense hσ hσα, h3, fun t ht ↦ ?_⟩
  obtain ⟨c, hc⟩ := hbound t ht
  refine tendsto_represented_heat j J _ (X ^ t)
    (h3 t ht) hdense (fun k ↦ σ k (exp ((-t : ℂ) • h k))) c
    (fun k ↦ (NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans (hc k)) fun m k hmk ψ ↦ ?_
  rw [← StarAlgHom.map_exp_smul]
  exact LinearIsometry.apply_eq_apply_adjoint_of_le hj hmk (hσ k _) ψ

/-- A vacuum scaling limit whose stage representations are onto is an irreducible scaling limit.
`module: sector-scaling-limit.of_vacuum` -/
theorem IsVacuumScalingLimit.isSectorScalingLimit {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)] {S : StageTower K H} {O : S.Observables} {L : O.Local}
    {h : ∀ k, O.𝔄 k} {A : CircleNet H} {X : H →L[ℂ] H} {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)} (Q : IsVacuumScalingLimit L h A X j J σ)
    (hπ : ∀ k, Function.Surjective (O.π k)) : IsSectorScalingLimit h X j J σ where
  emb_step := Q.emb_step
  dense_emb := Q.dense_emb
  tendsto_emb := Q.tendsto_emb
  rep_emb := Q.rep_emb
  rep_step := Q.rep_step
  irreducible :=
    exists_eq_smul_one_of_commute O hπ Q.emb_step Q.dense_emb Q.rep_emb Q.rep_step
  tendsto_heat := Q.tendsto_heat
  tendsto_rep_heat := Q.tendsto_rep_heat

/-- The scaling limit of one sector is unique up to one unitary.
`module: sector-scaling-limit.unique` -/
theorem IsSectorScalingLimit.unique {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)] {S : StageTower K H} {O : S.Observables} {h : ∀ k, O.𝔄 k}
    {X : H →L[ℂ] H} {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)} (Q : IsSectorScalingLimit h X j J σ)
    {G' : Type*} [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
    {j' : ∀ k, K k →ₗᵢ[ℂ] G'} {J' : H →ₗᵢ[ℂ] G'} {σ' : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G' →L[ℂ] G')}
    (Q' : IsSectorScalingLimit h X j' J' σ') :
    ∃! U : G ≃ₗᵢ[ℂ] G', (∀ k ψ, U (j k ψ) = j' k ψ) ∧ (∀ ξ, U (J ξ) = J' ξ) ∧
      ∀ k a ζ, U (σ k a ζ) = σ' k a (U ζ) := by
  obtain ⟨U, hU, huniq⟩ :=
    existsUnique_hilbertDirectLimit_equiv S.V j Q.emb_step Q.dense_emb j' Q'.emb_step Q'.dense_emb
  refine ⟨U, ⟨hU, fun ξ ↦ ?_, LinearIsometry.map_rep_apply Q.emb_step Q.dense_emb Q.rep_emb
    Q.rep_step Q'.rep_emb Q'.rep_step U hU⟩, fun U' h ↦ huniq U' h.1⟩
  refine tendsto_nhds_unique ((U.continuous.tendsto _).comp (Q.tendsto_emb ξ)) ?_
  simpa only [Function.comp_def, hU] using Q'.tendsto_emb ξ

/-- On every vector of the limit space the represented and the actual operators of stage `k` agree
up to an error that tends to zero, uniformly on bounded sets of the stage algebra.
`module: sector-scaling-limit.agreement` -/
theorem IsSectorScalingLimit.eventually_norm_represented_sub_lt {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)] {S : StageTower K H} {O : S.Observables} {h : ∀ k, O.𝔄 k}
    {X : H →L[ℂ] H} {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)} (Q : IsSectorScalingLimit h X j J σ)
    (M : ℝ) (ζ : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y : O.𝔄 k, ‖y‖ ≤ M →
      ‖σ k y ζ - j k (O.π k y (adjoint (j k).toContinuousLinearMap ζ))‖ < ε :=
  LinearIsometry.eventually_norm_rep_sub_lt Q.emb_step Q.dense_emb Q.rep_emb M ζ hε

/-- With energy shifts that tend to zero the stage heats and `X` form a heat limit. The shifts are
`log (max 1 ‖exp (-π (h k))‖)`. `module: sector-scaling-limit.heat_limit` -/
theorem IsSectorScalingLimit.exists_heatLimit {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)] {S : StageTower K H} {O : S.Observables} {h : ∀ k, O.𝔄 k}
    {X : H →L[ℂ] H} {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)} (Q : IsSectorScalingLimit h X j J σ)
    (hh : ∀ k, IsSelfAdjoint (h k)) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hXi : Function.Injective X)
    (hX : extendedTraceNorm X ≠ ⊤) :
    ∃ (δ : ℕ → ℝ) (P : HeatLimit atTop K G H), (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      P.emb = j ∧ P.limitEmb = J ∧ P.limitHeat = X ∧
      ∀ k, P.heat k = exp (-(O.π k (h k) + (δ k : ℂ) • 1)) := by
  have hpow : X ^ (1 : ℝ) = X := CFC.rpow_one X hX0
  obtain ⟨δ, hδ0, hδ, hf, hlim⟩ := exists_shift_tendsto_heat extendedTraceNorm
    (fun T ↦ (extendedTraceNorm_isNorm T T 0).1) (fun S T ↦ (extendedTraceNorm_isNorm S T 0).2.1)
    (fun c T ↦ (extendedTraceNorm_isNorm T T c).2.2.1) j J (fun k ↦ (hh k).map (O.π k))
    ((CStarAlgebra.norm_le_one_iff_of_nonneg X hX0).2 hX1)
    (by rw [extendedTraceNorm_isometry_comp X J J]; exact hX)
    (by simpa only [hpow, Complex.ofReal_one, neg_smul, one_smul] using Q.tendsto_heat 1 one_pos)
  exact ⟨δ, ⟨fun k ↦ exp (-(O.π k (h k) + (δ k : ℂ) • 1)), fun k ↦ (hf k).1, fun k ↦ (hf k).2.1,
    fun k ↦ (hf k).2.2, X, hX0, hX1, hXi, j, J, hX, hlim⟩,
    hδ0, hδ, rfl, rfl, rfl, fun _ ↦ rfl⟩

/-- Both real time evolutions, of the stages and of the representation, converge strongly
on the physical space, uniformly on bounded times. `module: sector-scaling-limit.evolution` -/
theorem IsSectorScalingLimit.tendsto_evolution {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)] {S : StageTower K H} {O : S.Observables} {h : ∀ k, O.𝔄 k}
    {X : H →L[ℂ] H} {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)} (Q : IsSectorScalingLimit h X j J σ)
    (hh : ∀ k, IsSelfAdjoint (h k)) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hXi : Function.Injective X)
    (hX : extendedTraceNorm X ≠ ⊤)
    (T : ℝ) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖j k (exp (((t : ℂ) * Complex.I) • O.π k (h k)) (adjoint (j k).toContinuousLinearMap (J ξ))) -
        J (stripUnitary X t ξ)‖ < ε ∧
      ‖σ k (exp (((t : ℂ) * Complex.I) • h k)) (J ξ) - J (stripUnitary X t ξ)‖ < ε := by
  obtain ⟨δ, P, hδ0, hδ, rfl, rfl, rfl, hP⟩ := Q.exists_heatLimit hh hX0 hX1 hXi hX
  refine LinearIsometry.eventually_norm_evolution_sub_lt Q.emb_step Q.dense_emb Q.rep_emb hh hδ
    (fun ε hε ↦ ?_) hε
  filter_upwards [P.tendsto_stripUnitary T ξ ε hε] with k hk t ht
  rw [← stripUnitary_exp_neg_add _ ((hh k).map _) _ (hP k ▸ P.heat_nonneg k), ← hP k]
  exact hk t ht

/-- Unitaries of the stages that act on the comparisons as `U (s k)`, for a strongly continuous
one-parameter group `U`, converge in the stages and in the representation.
`module: sector-scaling-limit.rotation` -/
theorem IsSectorScalingLimit.tendsto_rotation {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)] {S : StageTower K H} {O : S.Observables} {h : ∀ k, O.𝔄 k}
    {X : H →L[ℂ] H} {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)} (Q : IsSectorScalingLimit h X j J σ)
    {U : ℝ → unitary (H →L[ℂ] H)} (hU : ∀ x y, U (x + y) = U x * U y)
    (hUc : ∀ ξ : H, Continuous fun x ↦ (U x : H →L[ℂ] H) ξ)
    (ρ : ∀ k, unitary (O.𝔄 k)) (s : ℕ → ℝ)
    (hρ : ∀ k, O.π k (ρ k) ∘L S.Λ k = S.Λ k ∘L (U (s k) : H →L[ℂ] H)) (q : ℕ → ℤ) (u : ℝ)
    (hq : Tendsto (fun k ↦ (q k : ℝ) * s k) atTop (𝓝 u)) (ξ : H) :
    Tendsto (fun k ↦ j k (O.π k ((ρ k ^ q k : unitary (O.𝔄 k)) : O.𝔄 k)
      (adjoint (j k).toContinuousLinearMap (J ξ)))) atTop (𝓝 (J ((U u : H →L[ℂ] H) ξ))) ∧
    Tendsto (fun k ↦ σ k ((ρ k ^ q k : unitary (O.𝔄 k)) : O.𝔄 k) (J ξ)) atTop
      (𝓝 (J ((U u : H →L[ℂ] H) ξ))) := by
  have hU0 : (U 0 : H →L[ℂ] H) = 1 := by
    rw [show U 0 = 1 by simpa using hU 0 0]; rfl
  have hUa (s t) : (U (s + t) : H →L[ℂ] H) = (U s : H →L[ℂ] H) ∘L (U t : H →L[ℂ] H) := by
    rw [hU]; rfl
  constructor
  · simp only [StarAlgHom.map_coe_unitary_zpow]
    exact tendsto_emb_zpow_comp_adjoint j J S.Λ S.norm_le_one Q.tendsto_emb
      (fun t ↦ (U t : H →L[ℂ] H)) hU0 hUa hUc _ s hρ q u hq ξ
  · exact tendsto_represented_zpow j J S.Λ S.norm_le_one Q.tendsto_emb
      (fun t ↦ (U t : H →L[ℂ] H)) hU0 hUa hUc _ s hρ q u hq _ 1
      (fun k ↦ (σ k).norm_map_coe_unitary_le_one _)
      (fun k ψ ↦ by rw [Q.rep_emb, StarAlgHom.map_coe_unitary_zpow]) ξ

end CftAnyons
