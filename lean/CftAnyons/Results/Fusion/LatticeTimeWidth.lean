/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.TimeResolutionFamily
public import CftAnyons.Defs.VacuumScalingLimit
import CftAnyons.Results.Carrier.NeutralRingHeat
import CftAnyons.Results.Fusion.ClockGroupCode
import CftAnyons.Results.Fusion.LatticeTimeWidth.Code
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.SpinTowerRepad
import CftAnyons.Results.Fusion.StageAlgebra
import CftAnyons.Results.Limits.ShortTimeBand

/-!
# The time resolution of the lattice models

One vanishing width resolves the physical space for every observable: the averages of the ring
evolutions over times of order `η k` converge strongly to the projection onto it, as soon as
`η k → 0` and `η k * c k → ∞` for the padding `c k` of the spin tower. The inverse number of cells
is such a width. This is L57 §4 by a different argument: the short-time band estimate is applied to
the whole band of the ring heat, so the last polar step of the source is not needed.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open CftAnyons.UnitChart

section Band

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The site Hamiltonian on the neutral ring is the clock Hamiltonian of the ring of blocks, carried
over by the regrouping. -/
private theorem IsSiteHamiltonian.neutral {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y']
    {n R m d M : ℕ} [NeZero n] {hR : 0 < R} {h : 2 ≤ n * R} {e : n * R * m = M}
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)} {K : SpinWords n d →L[ℂ] SpinWords n d}
    {S : StageAlgebra C Y M} (hS : IsSiteHamiltonian Y Y' hR h e b K S) :
    letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    letI := tensorPowExactPairing Y Y' m
    (stageProjection Y M S :
        RingSpace (𝟙_ (Center C)) (𝟙_ C) Y M →L[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) Y M) ∘L
        siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) e =
      siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) e ∘L
        clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) (tensorPow Y m) (dualPow Y' m) b h
          (programOnData hR K) := by
  rw [stageProjection_apply]
  exact hS Puncture.unit

/-- The pairings of the unit and of a block are standard. -/
private theorem isStandard_unit_and_block (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (m : ℕ) :
    letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    letI := tensorPowExactPairing Y Y' m
    IsStandard (𝟙_ (Center C)).1 (𝟙_ C) ∧ IsStandard (tensorPow Y m) (dualPow Y' m) :=
  ⟨isStandard_tensorUnit, isStandard_tensorPowExactPairing Y Y' m⟩

/-- The band of `neutral-ring-heat.band` carried from blocks to sites. One `N₀` serves all sites,
blocks, copies and energies. -/
private theorem exists_site_band {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ (Y Y' : C) [ExactPairing Y Y']
    [IsStandard Y Y']
    {n R m d : ℕ} [NeZero n] [NeZero d] (_ : 2 ≤ n) (hR0 : 0 < R) (_ : 2 ≤ R) (hN : 2 ≤ n * R)
      (_ : N₀ ≤ n * R)
    (_ : d ^ n ≤ n * R) (b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)) (_ : IsUnitCopies b)
    (K : SpinWords n d →L[ℂ] SpinWords n d) (_ : IsSelfAdjoint K) (_ : ‖K‖ < (n * R : ℕ))
    (S : StageAlgebra C Y (n * (R * m)))
    (_ : IsSiteHamiltonian Y Y' hR0 hN (Nat.mul_assoc _ _ _) b K S),
    let X := sparsePrefixSpace n R (Fin d) (n * R)
    haveI : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
    let B := stageProjection Y _ S
    ∃ W : X →ₗᵢ[ℂ] NeutralRing C Y (n * (R * m)),
      (∀ x, B (W x) ∈ LinearMap.range W.toLinearMap) ∧
      ‖W.toContinuousLinearMap ∘L X.orthogonalProjectionOnto ∘L sparseInsert n R d ⟨0, hR0⟩ -
        siteCode b‖ ≤ ε ∧
      (∀ x y : X, ‖⟪W x, B (W y)⟫_ℂ -
        ⟪(x : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))), programOnData hR0 K y⟫_ℂ‖ ≤ ε * ‖x‖
          * ‖y‖) ∧
      ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ, ((n * R : ℕ) : ℝ) ^ 36 / 4 * ‖x‖ ^ 2 ≤
        (⟪x, B x⟫_ℂ).re := by
  obtain ⟨N₀, h⟩ := exists_clockHamiltonian_band (C := C) hε
  refine ⟨N₀, ?_⟩
  intro Y Y' _ _ n R m d _ _ hn hR0 hR hN hN₀ hd b hb K hK hKN S hS X B
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  let _ := tensorPowExactPairing Y Y' m
  have : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  obtain ⟨L, h1, h2, h3, h4⟩ := h (tensorPow Y m) (dualPow Y' m) hn hR hN hN₀ hd b hb K hK hKN
  obtain ⟨hU1, hU2⟩ := siteRegroup_unitary (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) (Nat.mul_assoc n R m)
  have hC := siteRegroup_comp_idleComparison Y (m := m) hR0 hb
  have hB := IsSiteHamiltonian.neutral hS
  set Ω := siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) (Nat.mul_assoc n R m)
  set A := clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) (tensorPow Y m) (dualPow Y' m) b hN
      (programOnData hR0 K)
  have hB' (x) : B (Ω x) = Ω (A x) := DFunLike.congr_fun hB x
  have hΩi (x y) : ⟪Ω x, Ω y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun z ↦ ⟪x, z⟫_ℂ) (DFunLike.congr_fun hU1 y)
  have hΩn (x) : ‖Ω x‖ = ‖x‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hΩi]
  let W : X →ₗᵢ[ℂ] NeutralRing C Y (n * (R * m)) :=
    { toLinearMap := Ω.toLinearMap ∘ₗ L.toLinearMap
      norm_map' := fun x ↦ (hΩn _).trans (L.norm_map x) }
  have hW (x) : W x = Ω (L x) := rfl
  refine ⟨W, fun x ↦ ?_, ?_, fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h1 x
    exact ⟨z, by rw [hW, hB']; exact congrArg Ω hz⟩
  · have e : W.toContinuousLinearMap ∘L X.orthogonalProjectionOnto ∘L sparseInsert n R d ⟨0, hR0⟩ -
        siteCode b =
        Ω ∘L (L.toContinuousLinearMap ∘L X.orthogonalProjectionOnto ∘L sparseInsert n R d ⟨0, hR0⟩ -
          idleComparison (tensorPow Y m) hR0 b) := by
      rw [ContinuousLinearMap.comp_sub]
      exact congrArg₂ (· - ·) rfl hC.symm
    rw [e]
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hΩn]
    exact ContinuousLinearMap.le_of_opNorm_le _ h2 x
  · have := h3 x y
    rw [← hΩi, ← hB'] at this
    exact this
  · have e : Ω (adjoint Ω x) = x := DFunLike.congr_fun hU2 x
    have hp : adjoint Ω x ∈ (LinearMap.range L.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨z, rfl⟩
      exact (ContinuousLinearMap.adjoint_inner_right Ω (L z) x).trans
        ((Submodule.mem_orthogonal _ _).1 hx _ ⟨z, rfl⟩)
    have := h4 _ hp
    rw [← hΩn, ← hΩi, ← hB', e] at this
    exact this

end Band

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
  {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
  {W : LatticeSchedule Y T.n T.d T.c}

/-- Every vanishing width `η k` with `η k * c k → ∞`, for the padding `c k` of the spin tower, is a
time resolution of the lattice models on the rings, for every integrable weight of integral one.
`scaling-limit-products.represented` gives the represented version. In the library the trivial net
and the ultralocal net (module ultralocal-lattice-realised) satisfy the hypotheses. The second is
not a conformal field theory.
`module: lattice-time-width.width` -/
theorem LatticeVacuumModel.isTimeResolution (𝓛 : LatticeVacuumModel Y Y' T W) (hn : 2 ≤ T.n 0)
    (hdyn : NetDynamics A.vacuum Rot X) {j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G}
      {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ) {f : ℝ → ℂ} (hf : Integrable f)
    (hf1 : ∫ u, f u = 1)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0))
    (hηc : Tendsto (fun k ↦ η k * T.c k) atTop atTop) :
    IsTimeResolution (fun k ↦ stageProjection Y _ (𝓛.h k)) j J f η := by
  have hn0 (k) : k + 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  suffices main : ∀ g : ℝ → ℂ, Integrable g → ∫ u, g u = 1 → ∀ ζ : G,
      Tendsto (fun k ↦ j k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
        NormedSpace.exp (((t : ℂ) * Complex.I) • stageProjection Y _ (𝓛.h k))
          (adjoint (j k).toContinuousLinearMap ζ))) atTop
            (𝓝 (J (adjoint J.toContinuousLinearMap ζ))) by
    have h1 : Integrable fun t ↦ starRingEnd ℂ (f t) :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
    have h2 : ∫ t, starRingEnd ℂ (f t) = 1 := by rw [integral_conj, hf1, map_one]
    have m1 := main f hf hf1
    have m2 := main (fun t ↦ starRingEnd ℂ (f t)) h1 h2
    intro g hg ζ
    rcases hg with hg | hg
    · subst hg; exact m1 ζ
    · rw [Set.mem_singleton_iff] at hg; subst hg; exact m2 ζ
  intro g hg hg1 ζ
  refine tendsto_average_of_late 𝓛.tower Q.emb_step Q.tendsto_emb hdyn.nonneg hdyn.le_one
      hdyn.injective hg hg1 hη hη0
    (fun k ↦ stageProjection Y _ (𝓛.h k)) (fun ρ hρ ↦ ?_) ζ
  obtain ⟨ε, S, hε, hS, hband⟩ := exists_norm_average_sub_le hg hρ
  obtain ⟨N₀, hN₀⟩ := exists_site_band (C := C) hε
  filter_upwards [eventually_ge_atTop N₀, hη0.eventually (eventually_le_nhds one_pos),
    hηc.eventually_ge_atTop S]
    with k hk hk1 hkS φ
  have : NeZero (T.d k) := ⟨(T.d_pos k).ne'⟩
  have hR0 : 0 < W.R k := two_pos.trans_le (W.two_le_R k)
  have hnk := hn0 k
  have h1 : T.n k ≤ T.n k * W.R k := Nat.le_mul_of_pos_right _ hR0
  have hK : IsSelfAdjoint (T.K k) := IsSelfAdjoint.of_nonneg (T.K_nonneg k)
  have hTn : ‖T.T k‖ ≤ 1 := by
    have h := norm_adjoint_comp_self (T.T k)
    have h2 : ‖adjoint (T.T k) ∘L T.T k‖ ≤ 1 := by rw [T.adjoint_comp_T]; exact
        (T.isStarProjection k).norm_le
    nlinarith [norm_nonneg (T.T k)]
  obtain ⟨V, hV1, hV2, hV3, hV4⟩ := hN₀ Y Y' (by omega) hR0 (W.two_le_R k) (W.two_le k) (by omega)
      (W.card_le k)
    (W.copies k) (W.isUnitCopies k) (T.K k) hK ((T.norm_K_le k).trans_lt (W.energy_lt k)) (𝓛.h k)
    (𝓛.isSiteHamiltonian k)
  let Z := sparsePrefixSpace (T.n k) (W.R k) (Fin (T.d k)) (T.n k * W.R k)
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ _
  let ι : Z →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (T.n k * W.R k) → Option (Fin (T.d k))) := Z.subtypeₗᵢ
  have hι (y) : y ∈ sparsePrefixSpace (T.n k) (W.R k) (Fin (T.d k)) (T.n k * W.R k) ↔ ∃ x : Z, ι x =
      y :=
    ⟨fun h ↦ ⟨⟨y, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
  obtain ⟨hE, hQ, hQc, hQE, hQg⟩ := FiniteSpinTower.sparse_code (𝒳 := Z) T k hR0 (W.energy_lt k)
    ι hι
  have h5 (y : EuclideanSpace ℂ (Fin (T.n k * W.R k) → Option (Fin (T.d k)))) :
      (adjoint (𝕜 := ℂ) (E := Z) ι.toContinuousLinearMap) y = Z.orthogonalProjectionOnto y := by
    refine ext_inner_right ℂ fun z ↦ (adjoint_inner_left _ _ _).trans ?_
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z y).symm
  refine hband (stageProjection Y _ (𝓛.h k)) ((𝓛.isSelfAdjoint k).map _) _ hQ V hV1 (fun x y ↦ ?_)
    X hdyn.nonneg
    hdyn.le_one hdyn.injective _ hE hQE (𝓛.tower.Λ k) (𝓛.tower.norm_le_one k) ?_ (T.c k) hQg
      (fun x hx ↦ ?_)
    (η k) (hη k) hk1 hkS φ
  · refine (congrArg (fun z ↦ ‖_ - z‖) ?_).trans_le (hV3 x y)
    exact congrArg (fun z ↦ ⟪(x : EuclideanSpace ℂ _), z⟫_ℂ) (hQc y)
  · rw [𝓛.Λ_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun ξ ↦ ?_
    change ‖V (adjoint (𝕜 := ℂ) (E := Z) ι.toContinuousLinearMap
      (sparseInsert (T.n k) (W.R k) (T.d k) ⟨0, hR0⟩ (T.T k ξ))) -
      siteCode (W.copies k) (T.T k ξ)‖ ≤ ε * ‖ξ‖
    rw [h5]
    refine (le_of_opNorm_le _ hV2 (T.T k ξ)).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    simpa using le_of_opNorm_le _ hTn ξ
  · refine le_trans (mul_le_mul_of_nonneg_right ((W.energy_lt k).le.trans ?_) (by positivity))
        (hV4 x hx)
    have h2 : (2 : ℝ) ≤ (T.n k * W.R k : ℕ) := by exact_mod_cast W.two_le k
    have h3 : (2 : ℝ) ^ 35 ≤ ((T.n k * W.R k : ℕ) : ℝ) ^ 35 := pow_le_pow_left₀ (by norm_num) h2 _
    nlinarith

/-- The inverse number of cells is a time resolution of the lattice models if `n k ^ 2 ≤ c k`, as in
L57 §4. `module: lattice-time-width.inverse_cells` -/
theorem LatticeVacuumModel.isTimeResolution_inv (𝓛 : LatticeVacuumModel Y Y' T W) (hn : 2 ≤ T.n 0)
    (hc : ∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k)
    (hdyn : NetDynamics A.vacuum Rot X) {j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G}
      {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ) {f : ℝ → ℂ} (hf : Integrable f)
    (hf1 : ∫ u, f u = 1) :
    IsTimeResolution (fun k ↦ stageProjection Y _ (𝓛.h k)) j J f fun k ↦ (T.n k : ℝ)⁻¹ := by
  have hn0 (k) : k + 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  have h0 (k) : (0 : ℝ) < T.n k := by exact_mod_cast (show 0 < T.n k by linarith [hn0 k])
  have h1 : Tendsto (fun k ↦ (T.n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k ↦ (Nat.le_add_right k 2).trans (hn0 k)) tendsto_id)
  refine LatticeVacuumModel.isTimeResolution 𝓛 hn hdyn Q hf hf1 (fun k ↦ inv_pos.2 (h0 k))
      (tendsto_inv_atTop_zero.comp h1)
    (tendsto_atTop_mono (fun k ↦ ?_) h1)
  calc (T.n k : ℝ) = (T.n k : ℝ)⁻¹ * (T.n k : ℝ) ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc k) (inv_pos.2 (h0 k)).le

end CategoryTheory.Center
