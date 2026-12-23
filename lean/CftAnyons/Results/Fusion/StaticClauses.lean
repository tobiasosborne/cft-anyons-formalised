/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingTowerClauses
import CftAnyons.Defs.TimeResolutionCriterion
import CftAnyons.ForMathlib.FourierDilation
import CftAnyons.ForMathlib.UnitaryExponential
import CftAnyons.Results.Fusion.SpinTowerRepad
import CftAnyons.Results.Limits.OutputWords
import CftAnyons.Results.Limits.ReducingProducts
import CftAnyons.Results.Limits.ScalingLimitProducts
import CftAnyons.Results.Limits.ScalingLimitVacuum
import CftAnyons.Results.Limits.ShortTimeBand
import CftAnyons.Results.Limits.VacuumScalingLimit
import CftAnyons.Results.Limits.VectorLimit

/-!
# The clauses of the common vacuum theorem for a statically realised net

The counterpart of `IsLatticeRealised.clauses` without a clock. The general limit theorems give all
clauses but two. The growth of the rings follows from the size bound of the static schedule. That
times of order `1 / n k` resolve the physical space follows from the short-time band estimate for
the low bands of the static Hamiltonians, with the spin energy as cutoff Hamiltonian. Nothing is
said about the existence of a static realisation.
-/

public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter MeasureTheory Topology
open NormedSpace (exp)
open scoped InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The number of groups grows. -/
private theorem add_two_le {n : ℕ → ℕ} (hn : 2 ≤ n 0) (hn2 : ∀ k, n (k + 1) = 2 * n k) (k : ℕ) :
    k + 2 ≤ n k := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [hn2]; omega

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- Clause (1): the rings grow, and a term of the Hamiltonian covers `2 m = O(log M)` sites and a
vanishing part of the circle. -/
private theorem StaticSchedule.sizes {Y : C} {n d : ℕ → ℕ} [∀ k, NeZero (n k)]
    (W : StaticSchedule Y n d) (hn : 2 ≤ n 0) (hn2 : ∀ k, n (k + 1) = 2 * n k) :
    StrictMono W.size ∧ (∀ k, ((2 * W.m k : ℕ) : ℝ) ≤ 2 * W.logBound * (1 + Real.log (W.size k))) ∧
      Tendsto (fun k ↦ ((2 * W.m k : ℕ) : ℝ) / W.size k) atTop (𝓝 0) := by
  refine ⟨strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · calc W.size k = n k * (W.m k * W.R k) := by rw [StaticSchedule.size, Nat.mul_comm (W.R k)]
      _ < n k * (2 * W.m (k + 1) * W.R (k + 1)) :=
        Nat.mul_lt_mul_of_pos_left (W.size_lt k) (NeZero.pos (n k))
      _ = W.size (k + 1) := by rw [StaticSchedule.size, hn2]; ring
  · have h1 : ((n k * W.R k : ℕ) : ℝ) ≤ W.size k := by
      rw [StaticSchedule.size, ← Nat.mul_assoc]
      exact_mod_cast Nat.le_mul_of_pos_right _ (W.m_pos k)
    have h2 : (0 : ℝ) < (n k * W.R k : ℕ) := by exact_mod_cast two_pos.trans_le (W.two_le k)
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log h2 h1) W.logBound_pos.le
    have h4 := W.m_le k
    rw [Nat.cast_mul, Nat.cast_two]
    linarith
  · refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [div_le_div_iff₀ (by exact_mod_cast W.size_pos k) (by positivity)]
    have : 2 * W.m k * (k + 1) ≤ 1 * W.size k :=
      calc 2 * W.m k * (k + 1) ≤ (W.R k * W.m k) * n k :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (W.two_le_R k))
              (by linarith [add_two_le hn hn2 k])
        _ = 1 * W.size k := by rw [StaticSchedule.size]; ring
    exact_mod_cast this

section Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
  {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
  {W : StaticSchedule Y T.n T.d}

/-- The Hamiltonians are sums of self-adjoint terms. -/
private theorem StaticVacuumModel.isSelfAdjoint (𝓛 : StaticVacuumModel Y Y' T W) (k : ℕ) :
    IsSelfAdjoint (𝓛.h k) := by
  obtain ⟨_, x, hx, hterm⟩ := 𝓛.terms k
  rw [hx]
  exact isSelfAdjoint_sum _ fun i _ ↦ (hterm i).1

/-- Off the code the spin energy is the complementary energy. -/
private theorem le_re_inner_K (T : FiniteSpinTower A Rot X) (k : ℕ)
    {x : SpinWords (T.n k) (T.d k)} (hx : adjoint (T.T k) x = 0) :
    T.c k * ‖x‖ ^ 2 ≤ (⟪x, T.K k x⟫_ℂ).re := by
  have h := DFunLike.congr_fun (T.energy_facts k).2.2.2.1 x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self, hx, map_zero,
    sub_zero] at h
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  exact le_of_eq (by norm_cast)

/-- Every vanishing width `η k` with `η k * c k → ∞` is a time resolution of the static models with
low bands: the short-time band estimate for the spin energy and the encoding of the spin tower. -/
private theorem StaticVacuumModel.HasBands.isTimeResolution {𝓛 : StaticVacuumModel Y Y' T W}
    (hb : 𝓛.HasBands) (hdyn : NetDynamics A.vacuum Rot X)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ) {f : ℝ → ℂ} (hf : Integrable f)
    (hf1 : ∫ u, f u = 1) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0))
    (hηc : Tendsto (fun k ↦ η k * T.c k) atTop atTop) :
    IsTimeResolution (fun k ↦ stageProjection Y _ (𝓛.h k)) j J f η := by
  obtain ⟨J', hJ', hrate⟩ := 𝓛.tower.exists_isometry_tendsto j Q.emb_step
  obtain rfl : J' = J := LinearIsometry.ext fun ξ ↦ tendsto_nhds_unique (hJ' ξ) (Q.tendsto_emb ξ)
  refine IsTimeResolution.of_late 𝓛.tower hJ' (fun k ↦ hrate k k le_rfl) hdyn.nonneg hdyn.injective
    (continuous_stripUnitary_apply X hdyn.nonneg hdyn.le_one hdyn.injective)
    (norm_stripUnitary_apply X hdyn.nonneg hdyn.le_one hdyn.injective) hf hf1 hη hη0 _
    fun g hg ρ hρ ↦ ?_
  obtain ⟨ε, S, hε, -, hband⟩ := exists_norm_average_sub_le hg hρ
  obtain ⟨δ, hδ, hδb⟩ := hb
  filter_upwards [hδ.eventually_le_const hε, hη0.eventually_le_const one_pos,
    hηc.eventually_ge_atTop S] with k hk hk1 hkS φ
  obtain ⟨B, hB, hBC, hBK, hBc⟩ := hδb k
  have hP : IsStarProjection (adjoint (T.T k) ∘L T.T k) :=
    T.adjoint_comp_T k ▸ T.isStarProjection k
  have hT : ‖T.T k‖ ≤ 1 := by
    have h := norm_adjoint_comp_self (T.T k)
    nlinarith [hP.norm_le, norm_nonneg (T.T k)]
  refine hband (stageProjection Y _ (𝓛.h k)) ((𝓛.isSelfAdjoint k).map _) (T.K k)
    (.of_nonneg (T.K_nonneg k)) B hB (fun x y ↦ ?_) X hdyn.nonneg hdyn.le_one hdyn.injective (T.T k)
    hP (T.exp_K_comp_T k) (𝓛.tower.Λ k) (𝓛.tower.norm_le_one k) ?_ (T.c k)
    (fun x hx ↦ le_re_inner_K T k hx) hBc (η k) (hη k) hk1 hkS φ
  · have h : ⟪B x, stageProjection Y _ (𝓛.h k) (B y)⟫_ℂ - ⟪x, T.K k y⟫_ℂ =
        ⟪x, (adjoint B.toContinuousLinearMap ∘L stageProjection Y _ (𝓛.h k) ∘L
          B.toContinuousLinearMap - T.K k) y⟫_ℂ := by
      rw [sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply, adjoint_inner_right]
      rfl
    rw [h]
    calc _ ≤ ‖x‖ * (ε * ‖y‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (le_of_opNorm_le _ (hBK.trans hk) y) (norm_nonneg x))
      _ = ε * ‖x‖ * ‖y‖ := by ring
  · rw [𝓛.Λ_eq, ← ContinuousLinearMap.sub_comp]
    calc _ ≤ ‖B.toContinuousLinearMap - staticCode (W.copies k)‖ * ‖T.T k‖ := opNorm_comp_le _ _
      _ ≤ ε * 1 := mul_le_mul (hBC.trans hk) hT (norm_nonneg _) hε.le
      _ = ε := mul_one ε

end Model

/-- A statically realised net has the static clauses: the clauses (1) to (8) of the common vacuum
theorem hold for static local Hamiltonians without a clock. The low bands and the vacuum scaling
limit are part of the hypothesis `IsStaticallyRealised`; this theorem does not construct them.
`module: static-clauses.main` -/
theorem IsStaticallyRealised.clauses {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y']
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (hdyn : NetDynamics A.vacuum Rot X)
    (hA : IsStaticallyRealised Y Y' A Rot X) : HasStaticClauses Y Y' A Rot X := by
  obtain ⟨T, W, 𝓛, G, _, _, _, j, J, σ, hn, hc, hbands, hrep, hsurj, Q, hrot⟩ := hA
  have hh := 𝓛.isSelfAdjoint
  have h0 (k) : (0 : ℝ) < T.n k := Nat.cast_pos.2 (NeZero.pos (T.n k))
  have hpos (k) : 0 < (T.n k : ℝ)⁻¹ := inv_pos.2 (h0 k)
  have htop : Tendsto (fun k ↦ (T.n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp <|
    tendsto_atTop_mono (fun k ↦ (Nat.le_add_right k 2).trans (add_two_le hn T.n_succ k)) tendsto_id
  have hlim := tendsto_inv_atTop_zero.comp htop
  refine ⟨T, W, 𝓛, G, _, _, _, j, J, σ, hn, hc, hbands, W.sizes hn T.n_succ, Q,
    fun S ξ ε hε ↦ Q.tendsto_evolution hh hdyn S ξ hε, fun I a ha ↦ ?_,
    fun m Z hZ S ξ ε hε ↦ Q.tendsto_reducing_words hh hdyn Z hZ S ξ hε,
    fun I I' hI a ha ↦ Q.representatives hrep hI a ha,
    fun m x M a hM ha ha' S ξ ε hε ↦ ?_, fun f hf hf1 ↦ ?_, Q.vacuum hh hdyn hsurj, hrot⟩
  · rw [← SetLike.mem_coe, ← Q.compress_reducing I] at ha
    obtain ⟨Z, ⟨hZ, hZ'⟩, rfl⟩ := ha
    exact ⟨Z, hZ, (hZ' _ rfl).symm, rfl⟩
  · exact Q.eventually_stage_of_represented _ _ (max 1 M ^ m)
      (fun k t ↦ CStarRing.norm_prod_ofFn_le _ fun i ↦ by
        simpa only [Complex.ofReal_neg] using NormedSpace.norm_conj_exp_le (hh k) (hM i k) (t i)) ξ
      (fun ε hε ↦ Q.tendsto_words hh hdyn x M hM a ha ha' S ξ hε) hε
  · have hres := hbands.isTimeResolution hdyn Q hf hf1 hpos hlim <|
      tendsto_atTop_mono (fun k ↦ calc
        (T.n k : ℝ) = (T.n k : ℝ)⁻¹ * (T.n k : ℝ) ^ 2 := by have := (h0 k).ne'; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hc k) (hpos k).le) htop
    refine ⟨hres, Q.tendsto_represented_average hh hf hpos hres,
      fun m x M a hM ha ha' S ξ ε hε ↦ ?_⟩
    have hle (i k) (r : ℝ) := norm_integral_dilation_smul_le hf (hpos k)
      (c := fun s ↦ exp ((((r + s : ℝ) : ℂ) * Complex.I) • 𝓛.h k) * x i k *
        exp ((((-(r + s) : ℝ) : ℂ) * Complex.I) • 𝓛.h k))
      fun s ↦ NormedSpace.norm_conj_exp_le (hh k) (hM i k) (r + s)
    exact Q.eventually_stage_of_represented _ _ (max 1 ((∫ t, ‖f t‖) * M) ^ m)
      (fun k (t : Fin m → ℝ) ↦ CStarRing.norm_prod_ofFn_le _ fun i ↦ hle i k (t i)) ξ
      (fun ε hε ↦ Q.tendsto_averaged_words hh hdyn hf hpos hlim hres x M hM a ha ha' S ξ hε) hε

end CategoryTheory.Center
