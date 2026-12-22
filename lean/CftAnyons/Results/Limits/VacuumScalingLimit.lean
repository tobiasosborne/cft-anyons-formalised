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
import CftAnyons.ForMathlib.ExponentialShift
import CftAnyons.Results.Limits.BareRotationLimit
import CftAnyons.Results.Limits.EventualSupportAlgebra
import CftAnyons.Results.Limits.HeatFunctions
import CftAnyons.Results.Limits.HilbertDirectLimit
import CftAnyons.Results.Limits.ObservableLimit
import CftAnyons.Results.Limits.VectorHeatLimit
import CftAnyons.Results.Limits.VectorLimit
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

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

private theorem adjoint_emb {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (j : E →ₗᵢ[ℂ] F) (φ : E) :
    adjoint j.toContinuousLinearMap (j φ) = φ :=
  ext_inner_left ℂ fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]; exact j.inner_map_map _ _

private theorem map_exp_smul {𝔄 E : Type*} [CStarAlgebra 𝔄] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E]
    [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) (a : 𝔄) (z : ℂ) : φ (exp (z • a)) =
      exp (z • φ a) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x ↦
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm
  rw [NormedSpace.map_exp φ hc, map_smul]

private theorem norm_unitary_le {𝔄 : Type*} [CStarAlgebra 𝔄] (u : unitary 𝔄) : ‖(u : 𝔄)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial 𝔄 with h | h
  · rw [Subsingleton.elim (u : 𝔄) 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_coe_unitary u).le

private theorem emb_eq_stageIsometry {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] [∀ k, CompleteSpace (K k)] {G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {j : ∀ k, K k →ₗᵢ[ℂ] G} (S : StageTower K H)
    (hj : ∀ k ψ, j (k + 1) (S.V k ψ) = j k ψ) {m k : ℕ} (hmk : m ≤ k) (ψ : K m) :
    j m ψ = j k (S.stageIsometry hmk ψ) := by
  induction k, hmk using Nat.le_induction with
  | base => rw [S.stageIsometry_refl]; rfl
  | succ k hmk ih => rw [S.stageIsometry_succ hmk, ih]; exact (hj k _).symm

private theorem norm_conj_iso {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (V : E →ₗᵢ[ℂ] F)
      (T : E →L[ℂ] E) :
    ‖V.toContinuousLinearMap ∘L T ∘L adjoint V.toContinuousLinearMap‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    calc ‖V (T (adjoint V.toContinuousLinearMap x))‖ = ‖T (adjoint V.toContinuousLinearMap x)‖ :=
      V.norm_map _
      _ ≤ ‖T‖ * (1 * ‖x‖) := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_of_opNorm_le _
            ((adjoint.norm_map _).trans_le V.norm_toContinuousLinearMap_le) x) (norm_nonneg _))
      _ = _ := by rw [one_mul]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have := (V.toContinuousLinearMap ∘L T ∘L adjoint V.toContinuousLinearMap).le_opNorm (V x)
    simpa [adjoint_emb] using this

private theorem norm_exp_I_smul_le {𝔄 : Type*} [CStarAlgebra 𝔄] {a : 𝔄} (ha : IsSelfAdjoint a)
    (t : ℝ) :
    ‖exp (((t : ℂ) * Complex.I) • a)‖ ≤ 1 := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  have h1 : star (((t : ℂ) * Complex.I) • a) = -(((t : ℂ) * Complex.I) • a) := by
    rw [star_smul, ha.star_eq, ← neg_smul]; congr 1; simp
  have h2 : star (exp (((t : ℂ) * Complex.I) • a)) * exp (((t : ℂ) * Complex.I) • a) = 1 := by
    rw [NormedSpace.star_exp, h1,
      ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, NormedSpace.exp_zero]
  have h3 : ‖exp (((t : ℂ) * Complex.I) • a)‖ * ‖exp (((t : ℂ) * Complex.I) • a)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h2]
    rcases subsingleton_or_nontrivial 𝔄 with h | h
    · rw [Subsingleton.elim (1 : 𝔄) 0, norm_zero]; exact zero_le_one
    · exact CStarRing.norm_one.le
  nlinarith [norm_nonneg (exp (((t : ℂ) * Complex.I) • a))]

private theorem exp_I_smul_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (B : E →L[ℂ] E) (t δ : ℝ) :
    exp (((t : ℂ) * Complex.I) • (B + (δ : ℂ) • (1 : E →L[ℂ] E))) =
      Complex.exp (Complex.I * (t * δ : ℝ)) • exp (((t : ℂ) * Complex.I) • B) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have e : ((t : ℂ) * Complex.I) • (B + (δ : ℂ) • (1 : E →L[ℂ] E)) =
      ((t : ℂ) * Complex.I) • B + (Complex.I * (t * δ : ℝ)) • (1 : E →L[ℂ] E) := by
    rw [smul_add, smul_smul]
    congr 2
    push_cast
    ring
  rw [e, NormedSpace.exp_add_of_commute ((Commute.one_right _).smul_right _),
    ← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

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
    (by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ CFC.rpow_nonneg).1 ?_
      rw [CFC.norm_rpow X ht hdyn.nonneg]
      exact Real.rpow_le_one (norm_nonneg _)
        ((CStarAlgebra.norm_le_one_iff_of_nonneg X hdyn.nonneg).2 hdyn.le_one) ht.le) (hX t ht)
          (hheat t ht)
  have hc := fun k l hkl x ↦ O.apply_carry σ hσα (k := k) (l := l) hkl x
  refine ⟨G, _, _, _, j, J, σ, hj, hdense, hJ, hσ, hσα, h3, fun t ht ↦ ?_,
    L.compress_eventualSupport A hHaag hinner hrep j J hJ σ hσ hc,
    L.compress_eventualSupport_inter_centralizer A hHaag hinner hrep j J hJ σ hσ hc⟩
  obtain ⟨c, hc⟩ := hbound t ht
  refine tendsto_represented_heat j J _ (X ^ t)
    (h3 t ht) hdense (fun k ↦ σ k (exp ((-t : ℂ) • h k))) c
    (fun k ↦ (NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans (hc k)) fun m k hmk ψ ↦ ?_
  rw [emb_eq_stageIsometry S hj hmk ψ, hσ, adjoint_emb, map_exp_smul]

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
  refine ⟨U, ⟨hU, fun ξ ↦ ?_, fun k a ζ ↦ ?_⟩, fun U' h ↦ huniq U' h.1⟩
  · refine tendsto_nhds_unique ((U.continuous.tendsto _).comp (Q.tendsto_emb ξ)) ?_
    simpa only [Function.comp_def, hU] using Q'.tendsto_emb ξ
  · have hst (l) (hl : k ≤ l) (ψ : K k) : ∃ φ : K l, j k ψ = j l φ := by
      induction l, hl using Nat.le_induction with
      | base => exact ⟨ψ, rfl⟩
      | succ l _ ih => obtain ⟨φ, hφ⟩ := ih; exact ⟨S.V l φ, hφ.trans (Q.emb_step l φ).symm⟩
    have hst' (m l) (hl : m ≤ l) (ψ : K m) : ∃ φ : K l, j m ψ = j l φ := by
      induction l, hl using Nat.le_induction with
      | base => exact ⟨ψ, rfl⟩
      | succ l _ ih => obtain ⟨φ, hφ⟩ := ih; exact ⟨S.V l φ, hφ.trans (Q.emb_step l φ).symm⟩
    have hcl : IsClosed {ζ | U (σ k a ζ) = σ' k a (U ζ)} := isClosed_eq (by fun_prop) (by fun_prop)
    refine (hcl.closure_subset_iff.2 ?_) (Q.dense_emb ζ)
    rintro _ ⟨_, ⟨m, rfl⟩, ψ, rfl⟩
    obtain ⟨φ, hφ⟩ := hst' m (max m k) (le_max_left _ _) ψ
    have hk : k ≤ max m k := le_max_right _ _
    change U (σ k a (j m ψ)) = σ' k a (U (j m ψ))
    rw [hφ, ← O.apply_carry σ Q.rep_step hk, ← O.apply_carry σ' Q'.rep_step hk, Q.rep_emb, hU, hU,
      Q'.rep_emb]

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
      ‖σ k y ζ - j k (O.π k y (adjoint (j k).toContinuousLinearMap ζ))‖ < ε := by
  have hpos : 0 < 2 * |M| + 1 := by positivity
  obtain ⟨_, ⟨_, ⟨m, rfl⟩, ψ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (Q.dense_emb ζ)
    (ε / (2 * |M| + 1)) (div_pos hε hpos)
  have hst (l) (hl : m ≤ l) : ∃ φ : K l, j m ψ = j l φ := by
    induction l, hl using Nat.le_induction with
    | base => exact ⟨ψ, rfl⟩
    | succ l _ ih => obtain ⟨φ, hφ⟩ := ih; exact ⟨S.V l φ, hφ.trans (Q.emb_step l φ).symm⟩
  filter_upwards [eventually_ge_atTop m] with k hk y hy
  obtain ⟨φ, hφ⟩ := hst k hk
  change dist ζ (j m ψ) < _ at hd
  rw [hφ, dist_eq_norm] at hd
  have hM : ‖y‖ ≤ |M| := hy.trans (le_abs_self M)
  have ha : adjoint (j k).toContinuousLinearMap (j k φ) = φ :=
    ext_inner_left ℂ fun x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]; exact (j k).inner_map_map _ _
  have hj : ‖adjoint (j k).toContinuousLinearMap‖ ≤ 1 := (adjoint.norm_map _).trans_le
    ((j k).toContinuousLinearMap.opNorm_le_bound zero_le_one fun x ↦ by simp)
  have e : σ k y ζ - j k (O.π k y (adjoint (j k).toContinuousLinearMap ζ)) =
      σ k y (ζ - j k φ) - j k (O.π k y (adjoint (j k).toContinuousLinearMap (ζ - j k φ))) := by
    rw [map_sub, map_sub, map_sub, map_sub, Q.rep_emb, ha]; abel
  rw [e]
  have b1 : ‖σ k y (ζ - j k φ)‖ ≤ |M| * ‖ζ - j k φ‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((NonUnitalStarAlgHom.norm_apply_le (σ k) y).trans hM) _
  have b2 : ‖j k (O.π k y (adjoint (j k).toContinuousLinearMap (ζ - j k φ)))‖ ≤ |M| * ‖ζ - j k φ‖ :=
    by
    rw [(j k).norm_map]
    refine
      (ContinuousLinearMap.le_of_opNorm_le _
        ((NonUnitalStarAlgHom.norm_apply_le (O.π k) y).trans hM) _).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_of_opNorm_le _ hj _).trans_eq (one_mul _)) (abs_nonneg _)
  have h3 : ‖ζ - j k φ‖ * (2 * |M| + 1) < ε := (lt_div_iff₀ hpos).1 hd
  refine (norm_sub_le _ _).trans_lt ?_
  nlinarith [norm_nonneg (ζ - j k φ)]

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
  let E (k) : K k →L[ℂ] K k := exp (-(O.π k (h k)))
  have hX1 : X ^ (1 : ℝ) = X := CFC.rpow_one X hdyn.nonneg
  let D (k) : G →L[ℂ] G := (j k).toContinuousLinearMap ∘L E k ∘L adjoint (j k).toContinuousLinearMap
  let D₀ : G →L[ℂ] G := J.toContinuousLinearMap ∘L X ∘L adjoint J.toContinuousLinearMap
  have h1 : Tendsto (fun k ↦ extendedTraceNorm (D k - D₀)) atTop (𝓝 0) := by
    have := Q.tendsto_heat 1 one_pos
    simpa only [hX1, Complex.ofReal_one, neg_smul, one_smul] using this
  have h2 : Tendsto D atTop (𝓝 D₀) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun k ↦
      ?_
    simpa only [eDist_eq_eNorm_sub] using (extendedTraceNorm_isNorm (D k - D₀) (D k - D₀) 0).1
  have h3 : Tendsto (fun k ↦ ‖E k‖) atTop (𝓝 ‖X‖) := by
    simpa only [D, D₀, norm_conj_iso] using h2.norm
  have hXle : ‖X‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg X hdyn.nonneg).2 hdyn.le_one
  let δ (k) : ℝ := Real.log (max 1 ‖E k‖)
  have hm (k) : 0 < max 1 ‖E k‖ := zero_lt_one.trans_le (le_max_left _ _)
  have hδ0 (k) : 0 ≤ δ k := Real.log_nonneg (le_max_left _ _)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).max h3
    rw [max_eq_left hXle] at this
    have h5 := (Real.continuousAt_log one_ne_zero).tendsto.comp this
    rw [Real.log_one] at h5
    exact h5
  have hsa (k) : IsSelfAdjoint (O.π k (h k)) := (hh k).map _
  have hsa' (k) : IsSelfAdjoint (-(O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k))) :=
    ((hsa k).add (IsSelfAdjoint.smul (R := ℂ) (Complex.conj_ofReal (δ k))
      (IsSelfAdjoint.one _))).neg
  have he (k) : exp (-(O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k))) =
    ((Real.exp (-δ k) : ℝ) : ℂ) • E k := by
    have h5 := exp_shift (O.π k (h k)) 1 (δ k)
    simpa only [Complex.ofReal_one, neg_smul, one_smul, one_mul, neg_mul] using h5
  have hn (k) : ‖exp (-(O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k)))‖ ≤ 1 := by
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
      Real.exp_log (hm k)]
    exact (inv_mul_le_iff₀ (hm k)).2 (by rw [mul_one]; exact le_max_right _ _)
  have hf (k) := exp_heat_facts (hsa' k) (hn k)
  have hT : extendedTraceNorm X ≠ ⊤ := by
    simpa only [hX1] using hdyn.extendedTraceNorm_rpow_ne_top 1 one_pos
  refine ⟨δ, ⟨fun k ↦ exp (-(O.π k (h k) + (δ k : ℂ) • 1)), fun k ↦ (hf k).1, fun k ↦ (hf k).2.1,
    fun k ↦ (hf k).2.2,
    X, hdyn.nonneg, hdyn.le_one, hdyn.injective, j, J, hT, ?_⟩, hδ0, hδ, rfl, rfl, rfl, fun _ ↦ rfl⟩
  have hD0 : extendedTraceNorm D₀ ≠ ⊤ := by
    rw [extendedTraceNorm_isometry_comp X J J]; exact hT
  have hc : Tendsto (fun k ↦ Real.exp (-δ k)) atTop (𝓝 1) := by
    have h5 := (Real.continuous_exp.tendsto _).comp hδ.neg
    rw [neg_zero, Real.exp_zero] at h5
    exact h5
  have hc1 (k) : ‖((Real.exp (-δ k) : ℝ) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hδ0 k)))
  have hc0 :
    Tendsto (fun k ↦ ‖((Real.exp (-δ k) - 1 : ℝ) : ℂ)‖ₑ * extendedTraceNorm D₀) atTop (𝓝 0) := by
    have : Tendsto (fun k ↦ ‖((Real.exp (-δ k) - 1 : ℝ) : ℂ)‖ₑ) atTop (𝓝 0) := by
      have := ((Complex.continuous_ofReal.tendsto _).comp (hc.sub_const 1)).eNorm
      simpa using this
    simpa using ENNReal.Tendsto.mul_const this (.inr hD0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by have h5 := h1.add hc0; rw [add_zero] at h5; exact h5)
    (fun _ ↦ zero_le) fun k ↦ ?_
  have hdec :
    (j k).toContinuousLinearMap ∘L exp (-(O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k))) ∘L
      adjoint (j k).toContinuousLinearMap - D₀ =
      ((Real.exp (-δ k) : ℝ) : ℂ) • (D k - D₀) + ((Real.exp (-δ k) - 1 : ℝ) : ℂ) • D₀ := by
    rw [he, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    push_cast
    rw [smul_sub, sub_smul, one_smul]
    abel
  change extendedTraceNorm ((j k).toContinuousLinearMap ∘L exp (-(O.π k (h k) + (δ k : ℂ) • (1 :
    K k →L[ℂ] K k))) ∘L
      adjoint (j k).toContinuousLinearMap - D₀) ≤ _
  rw [hdec]
  refine (extendedTraceNorm_isNorm _ _ 0).2.1.trans (add_le_add ?_ ?_)
  · rw [(extendedTraceNorm_isNorm (D k - D₀) (D k - D₀) _).2.2.1]
    exact (mul_le_mul_left (hc1 k) _).trans_eq (one_mul _)
  · rw [(extendedTraceNorm_isNorm D₀ D₀ _).2.2.1]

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
  have hsa (k) : IsSelfAdjoint (O.π k (h k)) := (hh k).map _
  have hsm : Tendsto (fun k ↦ |T| * δ k * ‖ξ‖) atTop (𝓝 0) := by
    simpa using (hδ.const_mul |T|).mul_const ‖ξ‖
  filter_upwards [P.tendsto_stripUnitary T ξ (ε / 4) (by linarith),
    hsm.eventually_lt_const (show 0 < ε / 4 by linarith),
    Q.eventually_norm_represented_sub_lt 1 (P.limitEmb ξ) (half_pos hε)] with k h1 h2 h3 t ht
  set v := adjoint (P.emb k).toContinuousLinearMap (P.limitEmb ξ) with hv
  set U := exp (((t : ℂ) * Complex.I) • O.π k (h k)) with hU
  have hUv : ‖U v‖ ≤ ‖ξ‖ := by
    refine (U.le_of_opNorm_le (norm_exp_I_smul_le (hsa k) t) v).trans ?_
    rw [one_mul]
    refine (ContinuousLinearMap.le_of_opNorm_le _ ((adjoint.norm_map _).trans_le
      (P.emb k).norm_toContinuousLinearMap_le) _).trans ?_
    rw [one_mul, P.limitEmb.norm_map]
  have hs : stripUnitary (P.heat k) t = Complex.exp (Complex.I * (t * δ k : ℝ)) • U := by
    have hs' : IsSelfAdjoint (O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k)) :=
      (hsa k).add (IsSelfAdjoint.smul (R := ℂ) (Complex.conj_ofReal (δ k)) (IsSelfAdjoint.one _))
    rw [hP k, stripUnitary_exp_neg _ hs' (hP k ▸ P.heat_nonneg k), exp_I_smul_add]
  have hA : ‖P.emb k (U v) - P.limitEmb (stripUnitary P.limitHeat t ξ)‖ < ε / 2 := by
    have e : P.emb k (U v) - P.limitEmb (stripUnitary P.limitHeat t ξ) =
        (P.emb k (stripUnitary (P.heat k) t v) - P.limitEmb (stripUnitary P.limitHeat t ξ)) -
          (Complex.exp (Complex.I * (t * δ k : ℝ)) - 1) • P.emb k (U v) := by
      rw [hs, smul_apply, map_smul, sub_smul, one_smul]
      abel
    have h4 : ‖(Complex.exp (Complex.I * (t * δ k : ℝ)) - 1) • P.emb k (U v)‖ ≤
        |T| * δ k * ‖ξ‖ := by
      rw [norm_smul, (P.emb k).norm_map]
      refine mul_le_mul ((Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * δ k)).trans ?_) hUv
        (norm_nonneg _) (mul_nonneg (abs_nonneg _) (hδ0 k))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hδ0 k)]
      exact mul_le_mul_of_nonneg_right (ht.trans (le_abs_self T)) (hδ0 k)
    rw [e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h1 t (abs_le.1 ht)])
  refine ⟨hA.trans (half_lt_self hε), ?_⟩
  have h5 := h3 (exp (((t : ℂ) * Complex.I) • h k)) (norm_exp_I_smul_le (hh k) t)
  rw [map_exp_smul (O.π k), ← hU] at h5
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.emb k (U v)) _).trans_lt (by linarith)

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
  have hπ (k) : ((O.π k ((ρ k ^ q k : unitary (O.𝔄 k)) : O.𝔄 k)) : K k →L[ℂ] K k) =
      ((Unitary.map (StarMonoidHom.ofClass (O.π k)) (ρ k) ^ q k : unitary (K k →L[ℂ] K k)) :
        K k →L[ℂ] K k) := by
    rw [← map_zpow]; rfl
  have hR0 : (Rot 0 : H →L[ℂ] H) = 1 := by rw [hRot.map_zero]; rfl
  have hRa (s t) : (Rot (s + t) : H →L[ℂ] H) = (Rot s : H →L[ℂ] H) ∘L (Rot t : H →L[ℂ] H) := by
    rw [hRot.map_add]; rfl
  constructor
  · simp only [hπ]
    exact tendsto_emb_zpow_comp_adjoint j J S.Λ S.norm_le_one Q.tendsto_emb (fun t ↦
      (Rot t : H →L[ℂ] H))
      hR0 hRa hRot.continuous _ s hρ q u hq ξ
  · exact tendsto_represented_zpow j J S.Λ S.norm_le_one Q.tendsto_emb (fun t ↦ (Rot t : H →L[ℂ] H))
      hR0 hRa hRot.continuous _ s hρ q u hq _ 1
      (fun k ↦ (NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans (norm_unitary_le _))
      (fun k ψ ↦ by rw [Q.rep_emb, hπ]) ξ

end CftAnyons
