/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.VacuumScalingLimit
import CftAnyons.Defs.StripUnitaryExponential
import CftAnyons.ForMathlib.IsometricTowerRep
import CftAnyons.ForMathlib.RpowLeOne
import CftAnyons.ForMathlib.ShiftedHeatConvergence
import CftAnyons.Results.Limits.BareRotationLimit
import CftAnyons.Results.Limits.EventualSupportAlgebra
import CftAnyons.Results.Limits.ExtendedTraceNorm
import CftAnyons.Results.Limits.HeatFunctions
import CftAnyons.Results.Limits.HilbertDirectLimit
import CftAnyons.Results.Limits.ObservableLimit
import CftAnyons.Results.Limits.VectorHeatLimit
import CftAnyons.Results.Limits.VectorLimit
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The vacuum scaling limit of a local observable tower

This is L42 and L57 §1 for any local observable tower with a Hamiltonian at every stage. If the
stage heats approach the heat of a net and the heats of the observables stay bounded, the tower has
a vacuum scaling limit, unique up to one unitary. In every such limit the represented and the actual
operators agree on fixed vectors, both real time evolutions converge to that of the net, and so do
rotations that act on the comparisons. The energy shifts of L42 are derived from the convergence.
-/

@[expose] public section

noncomputable section

universe w

open ContinuousLinearMap Filter Topology
open NormedSpace (exp)

namespace CftAnyons

local instance instCompleteSpaceVacuumScalingLimit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

/-- The vacuum scaling limit exists if the stage heats approach the heat of the net and
the heats of the observables are bounded in `k` at every positive time.
`module: vacuum-scaling-limit.exists` -/
theorem exists_isVacuumScalingLimit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    {K : ℕ → Type w} [∀ k, NormedAddCommGroup (K k)]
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
  have h3 (t : ℝ) (ht : 0 < t) :=
    tendsto_extendedTraceNorm_heat_of_comparison j J S.Λ S.norm_le_one hJ
    (fun k ↦ exp ((-t : ℂ) • O.π k (h k))) (X ^ t) CFC.rpow_nonneg
    (CFC.rpow_le_one_of_nonneg_of_le_one hdyn.nonneg hdyn.le_one ht) (hX t ht) (hheat t ht)
  have hc := fun k l hkl x ↦ O.apply_carry σ hσα (k := k) (l := l) hkl x
  refine ⟨G, _, _, _, j, J, σ, hj, hdense, hJ, hσ, hσα, h3, fun t ht ↦ ?_,
    L.compress_eventualSupport A hHaag hinner hrep j J hJ σ hσ hc,
    L.compress_eventualSupport_inter_centralizer A hHaag hinner hrep j J hJ σ hσ hc⟩
  obtain ⟨c, hc⟩ := hbound t ht
  refine tendsto_represented_heat j J _ (X ^ t)
    (h3 t ht) hdense (fun k ↦ σ k (exp ((-t : ℂ) • h k))) c
    (fun k ↦ (NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans (hc k)) fun m k hmk ψ ↦ ?_
  rw [← StarAlgHom.map_exp_smul]
  exact LinearIsometry.apply_eq_apply_adjoint_of_le hj hmk (hσ k _) ψ

/-- The vacuum scaling limit is unique up to one unitary. `module: vacuum-scaling-limit.unique` -/
theorem IsVacuumScalingLimit.unique {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) {G' : Type*} [NormedAddCommGroup G']
    [InnerProductSpace ℂ G'] [CompleteSpace G'] {j' : ∀ k, K k →ₗᵢ[ℂ] G'} {J' : H →ₗᵢ[ℂ] G'}
    {σ' : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G' →L[ℂ] G')} (Q' : IsVacuumScalingLimit L h A X j' J' σ') :
    ∃! U : G ≃ₗᵢ[ℂ] G', (∀ k ψ, U (j k ψ) = j' k ψ) ∧ (∀ ξ, U (J ξ) = J' ξ) ∧
      ∀ k a ζ, U (σ k a ζ) = σ' k a (U ζ) := by
  obtain ⟨U, hU, huniq⟩ :=
    existsUnique_hilbertDirectLimit_equiv S.V j Q.emb_step Q.dense_emb j' Q'.emb_step Q'.dense_emb
  refine ⟨U, ⟨hU, fun ξ ↦ ?_, LinearIsometry.map_rep_apply Q.emb_step Q.dense_emb Q.rep_emb
    Q.rep_step Q'.rep_emb Q'.rep_step U hU⟩, fun U' h ↦ huniq U' h.1⟩
  refine tendsto_nhds_unique ((U.continuous.tendsto _).comp (Q.tendsto_emb ξ)) ?_
  simpa only [Function.comp_def, hU] using Q'.tendsto_emb ξ

/-- On every vector of the limit space the represented and the actual operators of stage
`k` agree up to an error that tends to zero,
    uniformly on bounded sets of the stage algebra. So every
limit theorem for one version of the dynamics gives the other.
`module: vacuum-scaling-limit.agreement` -/
theorem IsVacuumScalingLimit.eventually_norm_represented_sub_lt {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (M : ℝ) (ζ : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y : O.𝔄 k, ‖y‖ ≤ M →
      ‖σ k y ζ - j k (O.π k y (adjoint (j k).toContinuousLinearMap ζ))‖ < ε :=
  LinearIsometry.eventually_norm_rep_sub_lt Q.emb_step Q.dense_emb Q.rep_emb M ζ hε

/-- With energy shifts that tend to zero the stage heats and the heat of the net form a
heat limit. The shifts are `log (max 1 ‖exp (-π (h k))‖)`.
`module: vacuum-scaling-limit.heat_limit` -/
theorem IsVacuumScalingLimit.exists_heatLimit {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) :
    ∃ (δ : ℕ → ℝ) (P : HeatLimit atTop K G H), (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      P.emb = j ∧ P.limitEmb = J ∧ P.limitHeat = X ∧
      ∀ k, P.heat k = exp (-(O.π k (h k) + (δ k : ℂ) • 1)) := by
  have hX1 : X ^ (1 : ℝ) = X := CFC.rpow_one X hdyn.nonneg
  have hT : extendedTraceNorm X ≠ ⊤ := by
    simpa only [hX1] using hdyn.extendedTraceNorm_rpow_ne_top 1 one_pos
  obtain ⟨δ, hδ0, hδ, hf, hlim⟩ := exists_shift_tendsto_heat extendedTraceNorm
    (fun T ↦ (extendedTraceNorm_isNorm T T 0).1) (fun S T ↦ (extendedTraceNorm_isNorm S T 0).2.1)
    (fun c T ↦ (extendedTraceNorm_isNorm T T c).2.2.1) j J (fun k ↦ (hh k).map (O.π k))
    ((CStarAlgebra.norm_le_one_iff_of_nonneg X hdyn.nonneg).2 hdyn.le_one)
    (by rw [extendedTraceNorm_isometry_comp X J J]; exact hT)
    (by simpa only [hX1, Complex.ofReal_one, neg_smul, one_smul] using Q.tendsto_heat 1 one_pos)
  exact ⟨δ, ⟨fun k ↦ exp (-(O.π k (h k) + (δ k : ℂ) • 1)), fun k ↦ (hf k).1, fun k ↦ (hf k).2.1,
    fun k ↦ (hf k).2.2, X, hdyn.nonneg, hdyn.le_one, hdyn.injective, j, J, hT, hlim⟩,
    hδ0, hδ, rfl, rfl, rfl, fun _ ↦ rfl⟩

/-- Both real time evolutions, of the stages and of the representation, converge strongly
on the physical space, uniformly on bounded times. `module: vacuum-scaling-limit.evolution` -/
theorem IsVacuumScalingLimit.tendsto_evolution {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) (T : ℝ) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖j k (exp (((t : ℂ) * Complex.I) • O.π k (h k)) (adjoint (j k).toContinuousLinearMap (J ξ))) -
        J (stripUnitary X t ξ)‖ < ε ∧
      ‖σ k (exp (((t : ℂ) * Complex.I) • h k)) (J ξ) - J (stripUnitary X t ξ)‖ < ε := by
  obtain ⟨δ, P, hδ0, hδ, rfl, rfl, rfl, hP⟩ := Q.exists_heatLimit hh hdyn
  refine LinearIsometry.eventually_norm_evolution_sub_lt Q.emb_step Q.dense_emb Q.rep_emb hh hδ
    (fun ε hε ↦ ?_) hε
  filter_upwards [P.tendsto_stripUnitary T ξ ε hε] with k hk t ht
  rw [← stripUnitary_exp_neg_add _ ((hh k).map _) _ (hP k ▸ P.heat_nonneg k), ← hP k]
  exact hk t ht

/-- Unitaries of the stages that act on the comparisons as rotations by `s k` converge,
in the stages and in the representation. `module: vacuum-scaling-limit.rotation` -/
theorem IsVacuumScalingLimit.tendsto_rotation {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hRot : A.IsRotationCovariant Rot)
    (ρ : ∀ k, unitary (O.𝔄 k)) (s : ℕ → ℝ)
    (hρ : ∀ k, O.π k (ρ k) ∘L S.Λ k = S.Λ k ∘L (Rot (s k) : H →L[ℂ] H)) (q : ℕ → ℤ) (u : ℝ)
    (hq : Tendsto (fun k ↦ (q k : ℝ) * s k) atTop (𝓝 u)) (ξ : H) :
    Tendsto (fun k ↦ j k (O.π k ((ρ k ^ q k : unitary (O.𝔄 k)) : O.𝔄 k)
      (adjoint (j k).toContinuousLinearMap (J ξ)))) atTop (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) ∧
    Tendsto (fun k ↦ σ k ((ρ k ^ q k : unitary (O.𝔄 k)) : O.𝔄 k) (J ξ)) atTop
      (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) := by
  have hR0 : (Rot 0 : H →L[ℂ] H) = 1 := by rw [hRot.map_zero]; rfl
  have hRa (s t) : (Rot (s + t) : H →L[ℂ] H) = (Rot s : H →L[ℂ] H) ∘L (Rot t : H →L[ℂ] H) := by
    rw [hRot.map_add]; rfl
  constructor
  · simp only [StarAlgHom.map_coe_unitary_zpow]
    exact tendsto_emb_zpow_comp_adjoint j J S.Λ S.norm_le_one Q.tendsto_emb
      (fun t ↦ (Rot t : H →L[ℂ] H)) hR0 hRa hRot.continuous _ s hρ q u hq ξ
  · exact tendsto_represented_zpow j J S.Λ S.norm_le_one Q.tendsto_emb
      (fun t ↦ (Rot t : H →L[ℂ] H)) hR0 hRa hRot.continuous _ s hρ q u hq _ 1
      (fun k ↦ (σ k).norm_map_coe_unitary_le_one _)
      (fun k ψ ↦ by rw [Q.rep_emb, StarAlgHom.map_coe_unitary_zpow]) ξ

end CftAnyons
