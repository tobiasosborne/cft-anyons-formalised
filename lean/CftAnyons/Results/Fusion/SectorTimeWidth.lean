/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorModel
public import CftAnyons.Defs.SectorScalingLimit
public import CftAnyons.Defs.TimeResolutionFamily
public import CftAnyons.Defs.TwistMatching
import CftAnyons.Defs.TimeResolutionCriterion
import CftAnyons.ForMathlib.CompressedProgram
import CftAnyons.Results.Carrier.ProbeTrials
import CftAnyons.Results.Carrier.SectorSpinHeat
import CftAnyons.Results.Carrier.SectorWordLimit
import CftAnyons.Results.Carrier.SparseProgram
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.RingOfBlocks
import CftAnyons.Results.Fusion.SectorSiteCode
import CftAnyons.Results.Limits.OutputWords
import CftAnyons.Results.Limits.ShortTimeBand
import CftAnyons.Results.Limits.VectorLimit

/-!
# The time resolution of the lattice models at the punctures

Module `sector-time-width`. The version of `lattice-time-width` at a listed puncture. For every
sector separately, the averages of the ring evolutions at its puncture over times of order `η k`
converge strongly to the projection onto the space of the sector, as soon as `η k → 0` and
`η k * c k → ∞` for the padding `c k` of the spin tower. The inverse number of cells is such a width
if `n k ^ 2 ≤ c k`. The heat of the sector is a positive injective contraction by
`sector-spin-heat.contraction`, so nothing is assumed of it.
-/

public section

universe w v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

section Band

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

private theorem norm_markPhase (spin : ℝ) (N : ℕ) : ‖markPhase spin N‖ = 1 := by
  rw [markPhase, ← Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * (spin / N)))]
  push_cast
  rfl

/-- The regrouping of blocks to sites is a linear isometric equivalence. -/
private theorem exists_siteRegroup_eq (p : Puncture C) (Y : C) (m N : ℕ) {M : ℕ} (h : N * m = M) :
    ∃ Ω : RingSpace p.obj.obj p.dual (tensorPow Y m) N ≃ₗᵢ[ℂ] RingSpace p.obj.obj p.dual Y M,
      ∀ x, siteRegroup p.obj.obj p.dual Y m N h x = Ω x := by
  subst h
  obtain ⟨W, hW⟩ := exists_blockPower_linearIsometryEquiv p.obj.obj p.dual Y m N
  refine ⟨W, fun f ↦ Eq.trans ?_ (hW f).symm⟩
  change f ≫ (blockPowerIso Y m N).hom ≫ eqToHom rfl = _
  rw [eqToHom_refl, Category.comp_id]

/-- The band of `sector-word-limit.band` for the trials of the probe, carried from blocks to sites.
One `N₀` serves all lists of punctures, sites, blocks, copies and energies. -/
private theorem exists_site_band {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ {ι : Type*} [Fintype ι]
    {ζ : ι → Puncture C} (P : SectorProbe ζ) {spin : ι → ℝ} (_ : IsTwistMatching ζ spin) (s : ι)
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d : ℕ} [NeZero n] [NeZero d]
    (_ : 2 ≤ n) (hR0 : 0 < R) (_ : 2 ≤ R) (hN : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
    (v : ∀ a : SectorLetter ι n R (Fin d), P.trials.obj a.1 ⟶ tensorPow Y m) (_ : IsObjectCopies v)
    (E : ι → SpinWords n d →L[ℂ] SpinWords n d) (_ : ∀ r, IsSelfAdjoint (E r))
    (_ : ∀ r, ‖E r‖ < (n * R : ℕ)) (S : StageAlgebra C Y (n * (R * m)))
    (_ : IsSectorSiteHamiltonian Y Y' hR0 hN (Nat.mul_assoc _ _ _) v
      (fun r ↦ markPhase (spin r) (n * R)) E S),
    let X := sparsePrefixSpace n R (Fin d) (n * R)
    haveI : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
    let B := stagePunctureProjection (ζ s) Y _ S
    ∃ W : X →ₗᵢ[ℂ] RingSpace (ζ s).obj.obj (ζ s).dual Y (n * (R * m)),
      (∀ x, B (W x) ∈ LinearMap.range W.toLinearMap) ∧
      ‖W.toContinuousLinearMap ∘L X.orthogonalProjectionOnto ∘L sparseInsert n R d ⟨0, hR0⟩ -
        chargedSiteCode ζ spin (R := R) (idleLetters P v) s‖ ≤ ε ∧
      (∀ x y : X, ‖⟪W x, B (W y)⟫_ℂ -
        ⟪(x : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))), programOnData hR0 (E s) y⟫_ℂ‖ ≤
          ε * ‖x‖ * ‖y‖) ∧
      ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ,
        ((n * R : ℕ) : ℝ) ^ 36 / 4 * ‖x‖ ^ 2 ≤ (⟪x, B x⟫_ℂ).re := by
  obtain ⟨N₀, h⟩ := exists_sectorHamiltonian_band (C := C) one_pos hε
  refine ⟨N₀, ?_⟩
  intro ι _ ζ P spin hζ s Y Y' _ _ n R m d _ _ hn hR0 hR hN hN₀ hd v hv E hE hEN S hS X B
  let _ := P.pairing
  have := P.standard
  let _ := tensorPowExactPairing Y Y' m
  have : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  obtain ⟨L, h1, h2, h3, h4⟩ := @h ι _ P.trials (fun _ ↦ P.c') (fun _ ↦ P.pairing)
    (fun _ ↦ P.standard) (tensorPow Y m) (dualPow Y' m) _ _ n R d _ _ hn hR hN hN₀ hd v hv
    (fun r ↦ markPhase (spin r) (n * R)) (fun r ↦ norm_markPhase _ _) E hE hEN
    (ζ s).obj.obj (ζ s).obj.property (ζ s).dual _ _
    (probeTrials_hasGap P.c P.c' P.isWeighted P.isometry _ (ζ s).obj.property _) s
    (ζ s).unitVector (probeTrials_selects P.c P.c' P.isWeighted P.isometry hζ s)
    (markPhase_pow_smul_id hζ s (by omega))
  obtain ⟨Ω, hΩ⟩ := exists_siteRegroup_eq (ζ s) Y m (n * R) (Nat.mul_assoc n R m)
  set A := sectorHamiltonian (ζ s).obj.obj (ζ s).dual (tensorPow Y m) (dualPow Y' m) v hN
    (fun r ↦ markPhase (spin r) (n * R)) (fun r ↦ programOnData hR0 (E r))
  have hB (x) : B (Ω x) = Ω (A x) := by
    rw [← hΩ, ← hΩ]
    exact DFunLike.congr_fun (hS (ζ s)) x
  let W := Ω.toLinearIsometry.comp L
  have hW (x) : W x = Ω (L x) := rfl
  refine ⟨W, fun x ↦ ?_, ?_, fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h1 x
    exact ⟨z, by rw [hW, hB]; exact congrArg Ω hz⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x ↦ ?_
    refine le_of_eq_of_le ?_ (ContinuousLinearMap.le_of_opNorm_le _ h2 x)
    rw [chargedSiteCode_idleLetters P spin hR0 v s, ← Ω.norm_map]
    refine congrArg norm ((congrArg₂ (· - ·) rfl (hΩ _)).trans (map_sub Ω _ _).symm)
  · rw [hW, hW, hB, Ω.inner_map_map]
    exact h3 x y
  · obtain ⟨y, rfl⟩ := Ω.surjective x
    rw [hB, Ω.inner_map_map, Ω.norm_map]
    refine h4 y ((Submodule.mem_orthogonal _ _).2 ?_)
    rintro _ ⟨z, rfl⟩
    exact (Ω.inner_map_map _ _).symm.trans ((Submodule.mem_orthogonal _ _).1 hx _ ⟨z, rfl⟩)

end Band

/-- A nonnegative operator below a multiple of the identity is bounded by the factor. -/
private theorem norm_le_of_le_smul_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] {A : E →L[ℂ] E} {c : ℝ} (h0 : 0 ≤ A) (h : A ≤ (c : ℂ) • 1) :
    ‖A‖ ≤ c := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.1 (h0.trans h)).re_inner_nonneg_right x
  have hc : 0 ≤ c := by
    rw [smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, hx] at h1
    simpa using h1
  refine (CStarAlgebra.norm_le_iff_le_algebraMap A hc h0).2 (h.trans_eq ?_)
  ext1 x
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) c x).symm

/-- The bins double, so their number tends to infinity. -/
private theorem add_two_le_n {n : ℕ → ℕ} (hn : 2 ≤ n 0) (h : ∀ k, n (k + 1) = 2 * n k) (k : ℕ) :
    k + 2 ≤ n k := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [h]; omega

/-- Every vanishing width `η k` with `η k * c k → ∞`, for the padding `c k` of the spin tower, is a
time resolution of the lattice models at the puncture of each sector, for every integrable weight of
integral one. The statement is about each sector separately, on the rings. The heat facts are
`sector-spin-heat.contraction` and not hypotheses. `module: sector-time-width.width` -/
theorem SectorModel.isTimeResolution
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {ζ : ι → Puncture C} {P : SectorProbe ζ}
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    {F : FiniteSpinTower A Rot X₀}
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)}
    {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    {T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s)}
    {W : SectorSchedule Y P F.n F.d F.c} (𝓛 : SectorModel Y Y' P F T W) (hn : 2 ≤ F.n 0)
    (hζ : IsTwistMatching ζ spin) (s : ι)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {j : ∀ k, RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k) →ₗᵢ[ℂ] G} {J : K s →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsSectorScalingLimit (O := 𝓛.obs s) 𝓛.h (X s) j J σ)
    {f : ℝ → ℂ} (hf : Integrable f) (hf1 : ∫ u, f u = 1)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0))
    (hηc : Tendsto (fun k ↦ η k * F.c k) atTop atTop) :
    IsTimeResolution (fun k ↦ stagePunctureProjection (ζ s) Y _ (𝓛.h k)) j J f η := by
  obtain ⟨hX0, hX1, hXi⟩ := (T s).heat_facts
  obtain ⟨J', hJ', hb⟩ := (𝓛.tower s).exists_isometry_tendsto j Q.emb_step
  obtain rfl : J' = J := LinearIsometry.ext fun ξ ↦ tendsto_nhds_unique (hJ' ξ) (Q.tendsto_emb ξ)
  refine IsTimeResolution.of_late (𝓛.tower s) hJ' (fun k ↦ hb k k le_rfl) hX0 hXi
    (continuous_stripUnitary_apply (X s) hX0 hX1 hXi) (norm_stripUnitary_apply (X s) hX0 hX1 hXi)
    hf hf1 hη hη0 _ fun g hg ρ hρ ↦ ?_
  obtain ⟨ε, S, hε, hS, hband⟩ := exists_norm_average_sub_le hg hρ
  obtain ⟨N₀, hN₀⟩ := exists_site_band (C := C) hε
  filter_upwards [eventually_ge_atTop N₀, hη0.eventually (eventually_le_nhds one_pos),
    hηc.eventually_ge_atTop S] with k hk hk1 hkS φ
  have : NeZero (F.d k) := ⟨(F.d_pos k).ne'⟩
  have hR0 : 0 < W.R k := two_pos.trans_le (W.two_le_R k)
  have hnk := add_two_le_n hn F.n_succ k
  have h1 : F.n k ≤ F.n k * W.R k := Nat.le_mul_of_pos_right _ hR0
  have hE (r) : IsSelfAdjoint ((T r).E k) := IsSelfAdjoint.of_nonneg ((T r).E_nonneg k)
  have hP := (T s).adjoint_comp_T k ▸ (T s).isStarProjection k
  have hTn : ‖(T s).T k‖ ≤ 1 := by
    have h := norm_adjoint_comp_self ((T s).T k)
    have h2 := hP.norm_le
    nlinarith [norm_nonneg ((T s).T k)]
  obtain ⟨V, hV1, hV2, hV3, hV4⟩ := hN₀ P hζ s Y Y' (by omega) hR0 (W.two_le_R k) (W.two_le k)
    (by omega) (W.card_le k) (W.letters k) (W.isObjectCopies k) (fun r ↦ (T r).E k) hE
    (fun r ↦
      (norm_le_of_le_smul_one ((T r).E_nonneg k) ((T r).E_le k)).trans_lt (W.energy_lt k))
    (𝓛.h k) (𝓛.isSiteHamiltonian k)
  let Z := sparsePrefixSpace (F.n k) (W.R k) (Fin (F.d k)) (F.n k * W.R k)
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ _
  let κ : Z →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (F.n k * W.R k) → Option (Fin (F.d k))) := Z.subtypeₗᵢ
  have h5 (y : EuclideanSpace ℂ (Fin (F.n k * W.R k) → Option (Fin (F.d k)))) :
      (adjoint (𝕜 := ℂ) (E := Z) κ.toContinuousLinearMap) y = Z.orthogonalProjectionOnto y := by
    refine ext_inner_right ℂ fun z ↦ (adjoint_inner_left _ _ _).trans ?_
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z y).symm
  have hκ : κ.toContinuousLinearMap ∘L adjoint (𝕜 := ℂ) (E := Z) κ.toContinuousLinearMap =
      Z.subtypeL ∘L Z.orthogonalProjectionOnto :=
    ContinuousLinearMap.ext fun y ↦ congrArg Subtype.val (h5 y)
  obtain ⟨hI, hIm⟩ := sparseInsert_isometry (d := F.d k) (n := F.n k) (⟨0, hR0⟩ : Fin (W.R k))
  obtain ⟨hE', hQ, hQc, hQE, hQg⟩ := compressed_code (𝒳 := Z) κ hI (fun s ↦ ⟨⟨_, hIm s⟩, rfl⟩)
    (hE s) (W.energy_lt k).le (K' := programOnData hR0 ((T s).E k)) (by rw [hκ]; rfl) hP
    (A := fun t ↦ X s ^ t) ((T s).exp_neg_E k) ((T s).exp_E_comp_T k)
  refine hband (stagePunctureProjection (ζ s) Y _ (𝓛.h k)) ((𝓛.isSelfAdjoint k).map _) _ hQ V hV1
    (fun x y ↦ ?_) (X s) hX0 hX1 hXi _ hE' hQE ((𝓛.tower s).Λ k) ((𝓛.tower s).norm_le_one k) ?_
    (F.c k) hQg (fun x hx ↦ ?_) (η k) (hη k) hk1 hkS φ
  · refine (congrArg (fun z ↦ ‖_ - z‖) ?_).trans_le (hV3 x y)
    exact congrArg (fun z ↦ ⟪(x : EuclideanSpace ℂ _), z⟫_ℂ) (hQc y)
  · rw [𝓛.Λ_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun ξ ↦ ?_
    change ‖V (adjoint (𝕜 := ℂ) (E := Z) κ.toContinuousLinearMap
      (sparseInsert (F.n k) (W.R k) (F.d k) ⟨0, hR0⟩ ((T s).T k ξ))) -
      W.code spin k s ((T s).T k ξ)‖ ≤ ε * ‖ξ‖
    rw [h5]
    refine (le_of_opNorm_le _ hV2 ((T s).T k ξ)).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    simpa using le_of_opNorm_le _ hTn ξ
  · refine le_trans (mul_le_mul_of_nonneg_right ((W.energy_lt k).le.trans ?_) (by positivity))
      (hV4 x hx)
    have h2 : (2 : ℝ) ≤ (F.n k * W.R k : ℕ) := by exact_mod_cast W.two_le k
    have h3 : (2 : ℝ) ^ 35 ≤ ((F.n k * W.R k : ℕ) : ℝ) ^ 35 := pow_le_pow_left₀ (by norm_num) h2 _
    nlinarith

/-- The inverse number of cells is a time resolution of the lattice models at the puncture of each
sector if `n k ^ 2 ≤ c k`. `module: sector-time-width.inverse_cells` -/
theorem SectorModel.isTimeResolution_inv
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {ζ : ι → Puncture C} {P : SectorProbe ζ}
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    {F : FiniteSpinTower A Rot X₀}
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)}
    {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    {T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s)}
    {W : SectorSchedule Y P F.n F.d F.c} (𝓛 : SectorModel Y Y' P F T W) (hn : 2 ≤ F.n 0)
    (hc : ∀ k, (F.n k : ℝ) ^ 2 ≤ F.c k)
    (hζ : IsTwistMatching ζ spin) (s : ι)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {j : ∀ k, RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k) →ₗᵢ[ℂ] G} {J : K s →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsSectorScalingLimit (O := 𝓛.obs s) 𝓛.h (X s) j J σ)
    {f : ℝ → ℂ} (hf : Integrable f) (hf1 : ∫ u, f u = 1) :
    IsTimeResolution (fun k ↦ stagePunctureProjection (ζ s) Y _ (𝓛.h k)) j J f
      fun k ↦ (F.n k : ℝ)⁻¹ := by
  have hn0 := add_two_le_n hn F.n_succ
  have h0 (k) : (0 : ℝ) < F.n k := by exact_mod_cast (show 0 < F.n k by linarith [hn0 k])
  have h1 : Tendsto (fun k ↦ (F.n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k ↦ (Nat.le_add_right k 2).trans (hn0 k)) tendsto_id)
  refine 𝓛.isTimeResolution hn hζ s Q hf hf1 (fun k ↦ inv_pos.2 (h0 k))
    (tendsto_inv_atTop_zero.comp h1) (tendsto_atTop_mono (fun k ↦ ?_) h1)
  calc (F.n k : ℝ) = (F.n k : ℝ)⁻¹ * (F.n k : ℝ) ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc k) (inv_pos.2 (h0 k)).le

end CategoryTheory.Center
