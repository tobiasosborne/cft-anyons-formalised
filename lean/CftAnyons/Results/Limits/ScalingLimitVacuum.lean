/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.VacuumScalingLimit
import CftAnyons.ForMathlib.HeatTrace
import CftAnyons.ForMathlib.JensenExp
import CftAnyons.Results.Limits.GroundVectorLimit
import CftAnyons.Results.Limits.ObservableLimit
import CftAnyons.Results.Limits.VacuumGns
import CftAnyons.Results.Limits.VacuumScalingLimit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# The vacuum in a vacuum scaling limit

This is L42 §§1 and 2 for any vacuum scaling limit whose stage representations are onto. The limit
representation is irreducible and the vacuum is cyclic. Ground vectors of the stage Hamiltonians
converge to the vacuum after a choice of phases, their energies tend to zero, their states converge
to the vacuum state, and the Hamiltonians have a uniform gap above them. The gap passes from the
heats to the Hamiltonians by Jensen's inequality.
-/

@[expose] public section

open ContinuousLinearMap Filter Topology
open NormedSpace (exp)
open scoped InnerProductSpace

namespace CftAnyons

local instance instCompleteSpaceScalingLimitVacuum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

/-- Step <1>1: a lower bound for `B` is an upper bound for its heat. -/
private theorem exp_neg_le_smul_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) {e : ℝ}
    (he : e • (1 : E →L[ℂ] E) ≤ B) : exp (-B) ≤ Real.exp (-e) • (1 : E →L[ℂ] E) := by
  rw [← Algebra.algebraMap_eq_smul_one] at he ⊢
  have h1 := (algebraMap_le_iff_le_spectrum (ha := hB)).1 he
  rw [← CFC.real_exp_eq_normedSpace_exp hB.neg]
  refine cfc_le_algebraMap _ _ _ (fun x hx ↦ Real.exp_le_exp.2 ?_)
  rw [← spectrum.neg_eq, Set.mem_neg] at hx
  linarith [h1 _ hx]

/-- For surjective stage representations the limit representation is irreducible and `G` with `J Ω`
is the GNS space of the limit of the ground states of the Hamiltonians. The ground vectors converge
to `J Ω` up to phases, their energies tend to zero and the Hamiltonians have a uniform gap.
`module: scaling-limit-vacuum.vacuum` -/
theorem IsVacuumScalingLimit.vacuum {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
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
  obtain ⟨δ, P, hδ0, hδ, rfl, rfl, rfl, hP⟩ := Q.exists_heatLimit hh hdyn
  refine ⟨O.limitRep_centralizer P.emb Q.emb_step Q.dense_emb hsurj σ Q.rep_emb Q.rep_step,
    HeatLimit.dense_vacuum_orbit O P Q.emb_step Q.dense_emb hsurj σ Q.rep_emb Q.rep_step _
      hdyn.norm_vacuum,
    fun ω E hω hev hE ↦ ?_⟩
  have hsa (k) : IsSelfAdjoint (O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k)) :=
    ((hh k).map _).add (IsSelfAdjoint.smul (R := ℂ) (Complex.conj_ofReal (δ k))
      (IsSelfAdjoint.one _))
  have hν : P.limitHeat ≤ (1 : ℝ) • (1 : H →L[ℂ] H) := by rw [one_smul]; exact hdyn.le_one
  have hX : P.limitHeat A.vacuum = ((1 : ℝ) : ℂ) • A.vacuum := by
    rw [Complex.ofReal_one, one_smul]; exact hdyn.apply_vacuum
  have hsimple (ξ) (hξ : P.limitHeat ξ = ((1 : ℝ) : ℂ) • ξ) : ∃ c : ℂ, ξ = c • A.vacuum :=
    hdyn.eq_smul_vacuum_of_apply_eq ξ (by rwa [Complex.ofReal_one, one_smul] at hξ)
  let μ (k) : ℝ := Real.exp (-(E k + δ k))
  have hμ (k) : P.heat k ≤ μ k • (1 : K k →L[ℂ] K k) := by
    rw [hP k]
    refine exp_neg_le_smul_one (hsa k) ?_
    rw [add_smul]
    exact add_le_add (hE k) le_rfl
  have hμe (k) : P.heat k (ω k) = (μ k : ℂ) • ω k := by
    have h1 := exp_neg_smul_apply_of_apply_eq_smul (O.π k (h k) + (δ k : ℂ) • 1) 1 (ω k) (E k + δ k)
      (by rw [add_apply, hev k, smul_apply, one_apply_eq_self, ← add_smul, Complex.ofReal_add])
    rw [hP k]
    simpa only [neg_smul, one_smul, neg_mul, one_mul] using h1
  obtain ⟨h1, -, h2⟩ := P.tendsto_ground 1 hν _ hdyn.norm_vacuum hX hsimple ω hω μ hμ hμe
  obtain ⟨s, hs0, hs1, h3⟩ :=
    P.eventually_ground_unique 1 hν _ hdyn.norm_vacuum hX hsimple ω hω μ hμ hμe
  have h4 : Tendsto (fun k ↦ E k + δ k) atTop (𝓝 0) := by
    simpa [μ, Function.comp_def] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg
  have hs : 0 < -Real.log s / 2 := by linarith [Real.log_neg hs0 hs1]
  refine ⟨by simpa using h4.sub hδ, h2, ⟨-Real.log s / 2, hs, ?_⟩, fun m x hx ↦
    HeatLimit.tendsto_vacuum_state O P σ Q.rep_emb Q.rep_step 1 hν _ hdyn.norm_vacuum hX hsimple ω
      hω μ hμ hμe m x hx⟩
  filter_upwards [h3, h4.eventually_lt_const hs] with k h5 h6 ψ hψ
  rcases eq_or_ne ψ 0 with rfl | h0
  · simp
  have hn : (‖ψ‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 h0
  let v : K k := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hψv : ψ = (‖ψ‖ : ℂ) • v := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul]
  have h7 := (re_inner_exp_ge _ (hsa k).neg hv).trans
    ((congrArg (fun Y ↦ (⟪v, Y v⟫_ℂ).re) (hP k)).symm.trans_le
      (h5.1 v (by rw [inner_smul_right, hψ, mul_zero])))
  rw [hv, one_pow, mul_one, ← Real.le_log_iff_exp_le hs0] at h7
  have h8 : (⟪v, (-(O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k))) v⟫_ℂ).re =
      -((⟪v, O.π k (h k) v⟫_ℂ).re + δ k) := by
    rw [neg_apply, inner_neg_right, add_apply, inner_add_right, smul_apply, inner_smul_right,
      one_apply_eq_self, inner_self_eq_norm_sq_to_K, hv]
    simp
  rw [h8] at h7
  have h9 : (⟪ψ, O.π k (h k) ψ⟫_ℂ).re = ‖ψ‖ ^ 2 * (⟪v, O.π k (h k) v⟫_ℂ).re := by
    conv_lhs => rw [hψv]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
  rw [h9, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end CftAnyons
