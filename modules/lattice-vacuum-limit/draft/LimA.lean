import VTF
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
squeezed to width `η k`, and those with the conjugate weight, converge strongly to its projection. The conjugate
weight serves the adjoints of averaged observables.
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

private theorem norm_le_one_of_iso {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (V : E →ₗᵢ[ℂ] F) : ‖V.toContinuousLinearMap‖ ≤ 1 :=
  V.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x ↦ by simp

private theorem adjoint_emb' {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (j : E →ₗᵢ[ℂ] F) (φ : E) :
    adjoint j.toContinuousLinearMap (j φ) = φ :=
  ext_inner_left ℂ fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right]; exact j.inner_map_map _ _

private theorem norm_conj_iso {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (V : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    ‖V.toContinuousLinearMap ∘L T ∘L adjoint V.toContinuousLinearMap‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    calc ‖V (T (adjoint V.toContinuousLinearMap x))‖ = ‖T (adjoint V.toContinuousLinearMap x)‖ := V.norm_map _
      _ ≤ ‖T‖ * (1 * ‖x‖) := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_of_opNorm_le _ ((adjoint.norm_map _).trans_le (norm_le_one_of_iso V)) x) (norm_nonneg _))
      _ = _ := by rw [one_mul]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have := (V.toContinuousLinearMap ∘L T ∘L adjoint V.toContinuousLinearMap).le_opNorm (V x)
    simpa [adjoint_emb'] using this

private theorem continuous_starAlgHom {𝔄 E : Type*} [CStarAlgebra 𝔄] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun x ↦
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm

private theorem norm_exp_I_le {𝔄 : Type*} [CStarAlgebra 𝔄] {a : 𝔄} (ha : IsSelfAdjoint a) (t : ℝ) :
    ‖exp (((t : ℂ) * Complex.I) • a)‖ ≤ 1 := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  have h1 : star (((t : ℂ) * Complex.I) • a) = -(((t : ℂ) * Complex.I) • a) := by
    rw [star_smul, ha.star_eq, ← neg_smul]; congr 1; simp
  have h2 : star (exp (((t : ℂ) * Complex.I) • a)) * exp (((t : ℂ) * Complex.I) • a) = 1 := by
    rw [NormedSpace.star_exp, h1, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, NormedSpace.exp_zero]
  have h3 : ‖exp (((t : ℂ) * Complex.I) • a)‖ * ‖exp (((t : ℂ) * Complex.I) • a)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h2]
    rcases subsingleton_or_nontrivial 𝔄 with h | h
    · rw [Subsingleton.elim (1 : 𝔄) 0, norm_zero]; exact zero_le_one
    · exact CStarRing.norm_one.le
  nlinarith [norm_nonneg (exp (((t : ℂ) * Complex.I) • a))]

private theorem continuous_exp_I {𝔄 : Type*} [CStarAlgebra 𝔄] (a : 𝔄) :
    Continuous fun t : ℝ ↦ exp (((t : ℂ) * Complex.I) • a) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (by fun_prop)

/-- The weights `g` squeezed to width `η` keep their norm. -/
private theorem weight {g : ℝ → ℂ} (hg : Integrable g) {η : ℝ} (hη : 0 < η) :
    Integrable (fun t ↦ (η : ℂ)⁻¹ * g (t / η)) ∧ ∫ t, ‖(η : ℂ)⁻¹ * g (t / η)‖ = ∫ t, ‖g t‖ := by
  refine ⟨(hg.comp_div hη.ne').const_mul _, ?_⟩
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη.le]
  rw [integral_const_mul, Measure.integral_comp_div (fun t ↦ ‖g t‖) η, abs_of_pos hη, smul_eq_mul,
    inv_mul_cancel_left₀ hη.ne']


namespace IsVacuumScalingLimit

/-- `agreement`. On every vector of the limit space the represented and the actual operators of stage `k` agree up
to an error that tends to zero, uniformly on bounded sets of the stage algebra. So every limit theorem for one
version of the dynamics gives the other. -/
theorem eventually_norm_represented_sub_lt (Q : IsVacuumScalingLimit L h A X j J σ) (M : ℝ) (ζ : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y : O.𝔄 k, ‖y‖ ≤ M →
      ‖σ k y ζ - j k (O.π k y (adjoint (j k).toContinuousLinearMap ζ))‖ < ε := by
  have hpos : 0 < 2 * |M| + 1 := by positivity
  obtain ⟨_, ⟨_, ⟨m, rfl⟩, ψ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (Q.dense_emb ζ) (ε / (2 * |M| + 1)) (div_pos hε hpos)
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
    ext_inner_left ℂ fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right]; exact (j k).inner_map_map _ _
  have hj : ‖adjoint (j k).toContinuousLinearMap‖ ≤ 1 := (adjoint.norm_map _).trans_le
    ((j k).toContinuousLinearMap.opNorm_le_bound zero_le_one fun x ↦ by simp)
  have e : σ k y ζ - j k (O.π k y (adjoint (j k).toContinuousLinearMap ζ)) =
      σ k y (ζ - j k φ) - j k (O.π k y (adjoint (j k).toContinuousLinearMap (ζ - j k φ))) := by
    rw [map_sub, map_sub, map_sub, map_sub, Q.rep_emb, ha]; abel
  rw [e]
  have b1 : ‖σ k y (ζ - j k φ)‖ ≤ |M| * ‖ζ - j k φ‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((NonUnitalStarAlgHom.norm_apply_le (σ k) y).trans hM) _
  have b2 : ‖j k (O.π k y (adjoint (j k).toContinuousLinearMap (ζ - j k φ)))‖ ≤ |M| * ‖ζ - j k φ‖ := by
    rw [(j k).norm_map]
    refine (ContinuousLinearMap.le_of_opNorm_le _ ((NonUnitalStarAlgHom.norm_apply_le (O.π k) y).trans hM) _).trans ?_
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_of_opNorm_le _ hj _).trans_eq (one_mul _)) (abs_nonneg _)
  have h3 : ‖ζ - j k φ‖ * (2 * |M| + 1) < ε := (lt_div_iff₀ hpos).1 hd
  refine (norm_sub_le _ _).trans_lt ?_
  nlinarith [norm_nonneg (ζ - j k φ)]

/-- `heat_limit`. With energy shifts that tend to zero the limit is a heat limit in the sense of L60, so all
verified theorems on heat limits apply. -/
theorem exists_heatLimit (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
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
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun k ↦ ?_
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
    ((hsa k).add (IsSelfAdjoint.smul (R := ℂ) (Complex.conj_ofReal (δ k)) (IsSelfAdjoint.one _))).neg
  have he (k) : exp (-(O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k))) = ((Real.exp (-δ k) : ℝ) : ℂ) • E k := by
    have h5 := exp_shift (O.π k (h k)) 1 (δ k)
    simpa only [Complex.ofReal_one, neg_smul, one_smul, one_mul, neg_mul] using h5
  have hn (k) : ‖exp (-(O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k)))‖ ≤ 1 := by
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, Real.exp_log (hm k)]
    exact (inv_mul_le_iff₀ (hm k)).2 (by rw [mul_one]; exact le_max_right _ _)
  have hf (k) := exp_heat_facts (hsa' k) (hn k)
  have hT : extendedTraceNorm X ≠ ⊤ := by simpa only [hX1] using hdyn.extendedTraceNorm_rpow_ne_top 1 one_pos
  refine ⟨δ, ⟨fun k ↦ exp (-(O.π k (h k) + (δ k : ℂ) • 1)), fun k ↦ (hf k).1, fun k ↦ (hf k).2.1, fun k ↦ (hf k).2.2,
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
  have hc0 : Tendsto (fun k ↦ ‖((Real.exp (-δ k) - 1 : ℝ) : ℂ)‖ₑ * extendedTraceNorm D₀) atTop (𝓝 0) := by
    have : Tendsto (fun k ↦ ‖((Real.exp (-δ k) - 1 : ℝ) : ℂ)‖ₑ) atTop (𝓝 0) := by
      have := ((Complex.continuous_ofReal.tendsto _).comp (hc.sub_const 1)).eNorm
      simpa using this
    simpa using ENNReal.Tendsto.mul_const this (.inr hD0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by have h5 := h1.add hc0; rw [add_zero] at h5; exact h5)
    (fun _ ↦ zero_le) fun k ↦ ?_
  have hdec : (j k).toContinuousLinearMap ∘L exp (-(O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k))) ∘L
      adjoint (j k).toContinuousLinearMap - D₀ =
      ((Real.exp (-δ k) : ℝ) : ℂ) • (D k - D₀) + ((Real.exp (-δ k) - 1 : ℝ) : ℂ) • D₀ := by
    rw [he, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    push_cast
    rw [smul_sub, sub_smul, one_smul]
    abel
  change extendedTraceNorm ((j k).toContinuousLinearMap ∘L exp (-(O.π k (h k) + (δ k : ℂ) • (1 : K k →L[ℂ] K k))) ∘L
      adjoint (j k).toContinuousLinearMap - D₀) ≤ _
  rw [hdec]
  refine (extendedTraceNorm_isNorm _ _ 0).2.1.trans (add_le_add ?_ ?_)
  · rw [(extendedTraceNorm_isNorm (D k - D₀) (D k - D₀) _).2.2.1]
    exact (mul_le_mul_left (hc1 k) _).trans_eq (one_mul _)
  · rw [(extendedTraceNorm_isNorm D₀ D₀ _).2.2.1]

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

/-- `represented`. For a time resolution the represented averages converge strongly to the projection as well. -/
theorem tendsto_represented_average (Q : IsVacuumScalingLimit L h A X j J σ)
    (hh : ∀ k, IsSelfAdjoint (h k)) {f : ℝ → ℂ} (hf : Integrable f) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hres : IsTimeResolution (fun k ↦ O.π k (h k)) j J f η) :
    ∀ g ∈ ({f, fun t ↦ starRingEnd ℂ (f t)} : Set (ℝ → ℂ)), ∀ ζ : G,
      Tendsto (fun k ↦ σ k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • exp (((t : ℂ) * Complex.I) • h k)) ζ) atTop
        (𝓝 (J (adjoint J.toContinuousLinearMap ζ))) := by
  intro g hg ζ
  have hgi : Integrable g := by
    rcases hg with rfl | rfl
    · exact hf
    · exact (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hf
  set a : ∀ k, O.𝔄 k := fun k ↦ ∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • exp (((t : ℂ) * Complex.I) • h k)
  have hw (k) := weight hgi (hη k)
  have hint (k) : Integrable (fun t : ℝ ↦ ((η k : ℂ)⁻¹ * g (t / η k)) • exp (((t : ℂ) * Complex.I) • h k)) :=
    (hw k).1.smul_bdd 1 (continuous_exp_I (h k)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ norm_exp_I_le (hh k) t)
  have hna (k) : ‖a k‖ ≤ ∫ t, ‖g t‖ := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (hw k).1.norm (.of_forall fun t ↦ ?_)).trans_eq (hw k).2)
    exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_exp_I_le (hh k) t))
  have h2 : Tendsto (fun k ↦ σ k (a k) ζ - j k (O.π k (a k) (adjoint (j k).toContinuousLinearMap ζ))) atTop (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε ↦ (Q.eventually_norm_represented_sub_lt (∫ t, ‖g t‖) ζ hε).mono fun k hk ↦ by rw [dist_zero_right]; exact hk _ (hna k)
  have h4 := h2.add (hres g hg ζ)
  rw [zero_add] at h4
  refine h4.congr fun k ↦ ?_
  have h3 (φ : K k) : j k (O.π k (a k) φ) = j k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
      exp (((t : ℂ) * Complex.I) • O.π k (h k)) φ) := by
    congr 1
    let e : O.𝔄 k →L[ℂ] K k := (ContinuousLinearMap.apply ℂ (K k) φ).comp
      ⟨(O.π k).toAlgHom.toLinearMap, continuous_starAlgHom (O.π k)⟩
    change e (a k) = _
    rw [← e.integral_comp_comm (hint k)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change (O.π k (_ • _)) φ = _
    rw [map_smul, map_exp_smul]
    rfl
  rw [h3]
  exact sub_add_cancel _ _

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
  obtain ⟨U, hU, huniq⟩ := existsUnique_hilbertDirectLimit_equiv S.V j Q.emb_step Q.dense_emb j' Q'.emb_step Q'.dense_emb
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
    rw [hφ, ← O.apply_carry σ Q.rep_step hk, ← O.apply_carry σ' Q'.rep_step hk, Q.rep_emb, hU, hU, Q'.rep_emb]

end IsVacuumScalingLimit
end CftAnyons
