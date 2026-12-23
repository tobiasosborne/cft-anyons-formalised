/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.StaticVacuumModel
public import CftAnyons.Defs.UnitSite
import CftAnyons.ForMathlib.ExponentialShift
import CftAnyons.ForMathlib.HeatContraction
import CftAnyons.ForMathlib.HilbertBasisDiagonal
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.Results.Carrier.TraceNorm
import CftAnyons.Results.Fusion.LatticeRepresentatives
import CftAnyons.Results.Fusion.SpinTowerRepad
import CftAnyons.Results.Fusion.StageAlgebra
import CftAnyons.Results.Fusion.StageRotation
import CftAnyons.Results.Fusion.StaticSchedule
import CftAnyons.Results.Fusion.StaticStageTower
import CftAnyons.Results.Fusion.StaticVacuumLimit.ProductCode
import CftAnyons.Results.Limits.ExtendedTraceNorm
import CftAnyons.Results.Limits.VacuumScalingLimit
import CftAnyons.StaticSiteHamiltonianDraft
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Every net with a finite spin tower is statically realised on every unit site

Module `static-vacuum-limit`. The choices are made in this order: the constant of the logarithmic
bound on the sites of a block, which depends on the unit site only; the finite spin tower; at every
stage the tolerance `2⁻ᵏ`, the gap `c k` and the times up to `k + 1`, which give the parameter of
the links and a threshold for the number of blocks; the static schedule above these thresholds.

## Main result

* `CategoryTheory.Center.UnitSite.isStaticallyRealised`
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Topology
open NormedSpace (exp)

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}

/-- Two intertwining relations compose. -/
private theorem comp_intertwine {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : F →L[ℂ] F} {c : E →L[ℂ] F} {S : E →L[ℂ] E} {V : H →L[ℂ] E} {R : H →L[ℂ] H}
    (h : P ∘L c = c ∘L S) (h' : S ∘L V = V ∘L R) : P ∘L (c ∘L V) = (c ∘L V) ∘L R := by
  rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc, h',
    ContinuousLinearMap.comp_assoc]

/-- The encoded vacuum has energy zero. -/
private theorem FiniteSpinTower.K_apply_vacuum (hdyn : NetDynamics A.vacuum Rot X)
    (T : FiniteSpinTower A Rot X) (k : ℕ) : T.K k (T.T k A.vacuum) = 0 := by
  have hT : adjoint (T.T k) (T.T k A.vacuum) = A.vacuum :=
    (DFunLike.congr_fun (T.adjoint_comp_T k) _).trans (T.P_vacuum k)
  have hfix (t : ℝ) (ht : 0 ≤ t) : exp (t • -T.K k) (T.T k A.vacuum) = T.T k A.vacuum := by
    have hX : (X ^ t) A.vacuum = A.vacuum := by
      have := ContinuousLinearMap.rpow_apply_of_apply_eq_smul_of_nonneg hdyn.nonneg (a := 1) ht
        (x := A.vacuum) (by simp [hdyn.apply_vacuum])
      simpa using this
    rw [smul_neg, ← neg_smul, exp_real_smul, T.exp_neg_K k t ht]
    simp [hT, hX]
  have hd : HasDerivAt (fun t : ℝ ↦ exp (t • -T.K k) (T.T k A.vacuum))
      ((-T.K k) (T.T k A.vacuum)) 0 := by
    have h := (((ContinuousLinearMap.apply ℂ (SpinWords (T.n k) (T.d k))
      (T.T k A.vacuum)).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-T.K k) 0)
    simpa [Function.comp_def] using h
  have hc : HasDerivWithinAt (fun t : ℝ ↦ exp (t • -T.K k) (T.T k A.vacuum)) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) _ (T.T k A.vacuum)).congr (fun t ht ↦ hfix t ht)
      (hfix 0 le_rfl)
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hc
  simpa using this

/-- The encoded vacuum is not zero. -/
private theorem FiniteSpinTower.T_vacuum_ne_zero (hdyn : NetDynamics A.vacuum Rot X)
    (T : FiniteSpinTower A Rot X) (k : ℕ) : T.T k A.vacuum ≠ 0 := by
  intro h
  have hT : adjoint (T.T k) (T.T k A.vacuum) = A.vacuum :=
    (DFunLike.congr_fun (T.adjoint_comp_T k) _).trans (T.P_vacuum k)
  have := hdyn.norm_vacuum
  rw [← hT, h, map_zero, norm_zero] at this
  exact zero_ne_one this

/-- Heats that approximate the spin heats on isometric copies of the spin spaces approximate the
heat of the net through the encodings. -/
private theorem FiniteSpinTower.tendsto_heat_of_code (T : FiniteSpinTower A Rot X) {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    [∀ k, FiniteDimensional ℂ (E k)] [∀ k, CompleteSpace (E k)]
    {c : ∀ k, SpinWords (T.n k) (T.d k) →L[ℂ] E k} (hc : ∀ k, adjoint (c k) ∘L c k = 1)
    {G : ∀ k, E k →L[ℂ] E k} {ε : ℕ → ℝ} (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) (hG : ∀ᶠ k in atTop, extendedTraceNorm
      (G k - c k ∘L exp ((-t : ℂ) • T.K k) ∘L adjoint (c k)) ≤ ENNReal.ofReal (ε k)) :
    Tendsto (fun k ↦ extendedTraceNorm
      (G k - (c k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (c k ∘L T.T k))) atTop (𝓝 0) := by
  let F (k : ℕ) := ε k + (T.d k : ℝ) ^ T.n k * Real.exp (-(t * T.c k))
  have hF : Tendsto (fun k ↦ ENNReal.ofReal (F k)) atTop (𝓝 0) := by
    simpa [F] using ENNReal.tendsto_ofReal (hε.add (T.tendsto_complement t ht))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF
    (.of_forall fun k ↦ zero_le) (hG.mono fun k hk ↦ ?_)
  let Q := T.T k ∘L adjoint (T.T k)
  let r := Real.exp (-(t * T.c k))
  have hQ : IsStarProjection Q := (T.energy_facts k).1
  have hsplit : G k - (c k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (c k ∘L T.T k) =
      (G k - c k ∘L exp ((-t : ℂ) • T.K k) ∘L adjoint (c k)) +
        (r : ℂ) • (c k ∘L (1 - Q) ∘L adjoint (c k)) := by
    have h1 : c k ∘L exp ((-t : ℂ) • T.K k) ∘L adjoint (c k) =
        (c k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (c k ∘L T.T k) +
          (r : ℂ) • (c k ∘L (1 - Q) ∘L adjoint (c k)) := by
      rw [T.exp_neg_K k t ht.le, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.adjoint_comp]
      rfl
    rw [h1]
    abel
  rw [extendedTraceNorm_eq_traceNorm] at hk ⊢
  rw [ENNReal.ofReal_le_ofReal_iff (hε0 k)] at hk
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hsplit]
  refine (traceNorm_add_le _ _).trans (add_le_add hk ?_)
  rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine ((traceNorm_conj_le (norm_le_one_of_adjoint_comp_self (hc k)) _).trans
    (traceNorm_one_sub_le hQ)).trans_eq ?_
  simp [SpinWords, ZMod.card]

end CftAnyons

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The heat of an element of the stage algebra that is nonnegative at all punctures is a
contraction. -/
private theorem norm_exp_le_one_of_nonneg {Y : C} {M : ℕ} {a : StageAlgebra C Y M}
    (ha : 0 ≤ ((stageEquiv Y M a : naturalFamilyAlgebra C Y M) :
      PunctureSum C Y M →L[ℂ] PunctureSum C Y M)) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((-t : ℂ) • a)‖ ≤ 1 := by
  let φ : StageAlgebra C Y M →⋆ₐ[ℂ] (PunctureSum C Y M →L[ℂ] PunctureSum C Y M) :=
    (naturalFamilyAlgebra C Y M).subtype.comp (StarAlgHom.ofClass (stageEquiv Y M))
  have hφ (b) : ‖φ b‖ = ‖b‖ := norm_stageEquiv Y M b
  let _ : NormedAlgebra ℚ (StageAlgebra C Y M) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (PunctureSum C Y M →L[ℂ] PunctureSum C Y M) := .restrictScalars ℚ ℂ _
  have hcont : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun b ↦ by
    rw [hφ, one_mul]
  have h : φ (exp ((-t : ℂ) • a)) = exp (-t • φ a) := by
    rw [NormedSpace.map_exp φ hcont, map_smul]
    exact (exp_real_smul (φ a) t).symm
  rw [← hφ, h]
  exact CStarAlgebra.norm_exp_neg_smul_le_one ha ht

/-- The rotation by one group is the rotation of the net by `1 / n k` through the comparisons. -/
private theorem rotation_comp_comparison {Y : C} (Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (W : StaticSchedule Y T.n T.d) {k : ℕ} {ρ : unitary (StageAlgebra C Y (W.size k))}
    (hρ : IsStageRotation Y Y' (W.size k) ρ) :
    stageProjection Y _ ((ρ ^ (W.R k * W.m k) : unitary (StageAlgebra C Y (W.size k))) :
      StageAlgebra C Y (W.size k)) ∘L (staticCode (W.copies k) ∘L T.T k) =
      (staticCode (W.copies k) ∘L T.T k) ∘L (Rot (1 / T.n k) : H →L[ℂ] H) := by
  have h2 : stageProjection Y (W.size k) (ρ : StageAlgebra C Y (W.size k)) =
      ringOp Puncture.unit.dual
        (ringRotation Puncture.unit.obj.obj Y Y' (W.size k)).toLinearMap := by
    rw [stageProjection_apply]
    exact hρ Puncture.unit
  rw [SubmonoidClass.coe_pow, map_pow, h2]
  have h3 := rotation_comp_productCode (n := T.n k) (t := W.R k * W.m k) Y'
    (fun p : Fin (T.d k) × Unit ↦ unitWord (W.copies k) (W.R k) (fun i ↦
      if i.val = 0 then .inl (p.1, 0) else .inr none) ≫
        (blockPowerIso Y (W.m k) (W.R k)).hom) (T.isBinShift k)
  exact comp_intertwine h3 (T.shift_comp_T k)

/-- A finite spin tower, a static schedule and static Hamiltonians with the spin energies as low
bands and the spin heats, up to errors that tend to zero, realise the net. -/
private theorem isStaticallyRealised_of_hamiltonians (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (hdyn : NetDynamics A.vacuum Rot X) (hRot : A.IsRotationCovariant Rot) (hHaag : A.IsHaagDual)
    (hinner : A.IsInnerContinuous) (T : FiniteSpinTower A Rot X) (hn : 2 ≤ T.n 0)
    (hnc : ∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) (W : StaticSchedule D.obj.1 T.n T.d)
    (h : ∀ k, StageAlgebra C D.obj.1 (W.size k))
    (hstat : ∀ k, IsStaticHamiltonian D.obj.1 D'.obj.1 (W.two_le k) (Nat.mul_assoc _ _ _)
      (W.copies k) (T.K k) (W.τ k) (h k))
    (hpos : ∀ k, 0 ≤ ((stageEquiv D.obj.1 _ (h k) : naturalFamilyAlgebra C D.obj.1 (W.size k)) :
      PunctureSum C D.obj.1 (W.size k) →L[ℂ] PunctureSum C D.obj.1 (W.size k)))
    (hground : ∀ k, ∃ ω : NeutralRing C D.obj.1 (W.size k),
      ‖ω‖ = 1 ∧ stageProjection D.obj.1 _ (h k) ω = 0)
    (hterms : ∀ k, haveI : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
      ∃ (h2 : 2 * W.m k + (W.size k - 2 * W.m k) = W.size k)
        (x : Fin (T.n k * W.R k) → StageAlgebra C D.obj.1 (W.size k)), h k = ∑ i, x i ∧
        ∀ i, IsSelfAdjoint (x i) ∧ ‖x i‖ ≤ 2 * (W.R k : ℝ) ^ 36 ∧
          x i ∈ stageArc D.obj.1 D'.obj.1 h2 ((i.val * W.m k : ℕ) : ZMod (W.size k)))
    (hper : ∀ k (p : Puncture C), Commute
      (ringOp p.dual (ringRotation p.obj.obj D.obj.1 D'.obj.1 (W.size k)).toLinearMap ^
        (W.R k * W.m k))
      (block ((stageEquiv D.obj.1 _ (h k) : naturalFamilyAlgebra C D.obj.1 (W.size k)) :
        PunctureSum C D.obj.1 _ →L[ℂ] _) p p))
    {ε : ℕ → ℝ} (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0))
    (hband : ∀ k, IsBandApproximation (stageProjection D.obj.1 _ (h k)) (T.K k)
      (staticCode (W.copies k)) (ε k) (ε k) (T.c k))
    (hheat : ∀ (k : ℕ) (t : ℝ), ((k : ℝ) + 1)⁻¹ ≤ t → t ≤ k + 1 → extendedTraceNorm
      (exp ((-t : ℂ) • stageProjection D.obj.1 _ (h k)) - staticCode (W.copies k) ∘L
        exp ((-t : ℂ) • T.K k) ∘L adjoint (staticCode (W.copies k))) ≤ ENNReal.ofReal (ε k)) :
    IsStaticallyRealised D.obj.1 D'.obj.1 A Rot X := by
  obtain ⟨S, α, hα, hV, hΛ, hVC, L, hL⟩ :=
    exists_staticStageTower D D' hD i hi T W
  have hR (k) : 0 < W.R k := two_pos.trans_le (W.two_le_R k)
  have hs (k) : NeZero (W.R k * W.m k) := ⟨(Nat.mul_pos (hR k) (W.m_pos k)).ne'⟩
  have hM (k) : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
  let 𝓛 : StaticVacuumModel D.obj.1 D'.obj.1 T W :=
    ⟨S, α, hα, hV, L, h, hΛ, hVC, hL, hpos, hground, hstat, hterms,
      hper⟩
  have hC (k) := staticCode_isometry (n := T.n k) (d := T.d k) (hR k) (W.isUnitCopies k)
  have hrep : L.Represents A := represents_latticeArc_of_lift _ _ T (t := fun k ↦ W.R k * W.m k)
    hC (fun k r l hr h j O hO ↦ exists_productLift D'.obj.1
      (isUnitCopies_staticLetters (hR k) (W.isUnitCopies k)) hr h j O hO) S α hα hV hΛ L hL
  have hlim (t : ℝ) (ht : 0 < t) : Tendsto (fun k ↦ extendedTraceNorm
      (exp ((-t : ℂ) • stageProjection D.obj.1 _ (h k)) -
        S.Λ k ∘L (X ^ t) ∘L adjoint (S.Λ k))) atTop (𝓝 0) := by
    simp only [hΛ]
    refine T.tendsto_heat_of_code hC hε0 hε ht ?_
    filter_upwards [eventually_ge_atTop ⌈max t t⁻¹⌉₊] with k hk
    have h1 : max t t⁻¹ ≤ k + 1 :=
      (Nat.le_ceil _).trans ((Nat.cast_le.2 hk).trans (by linarith))
    exact hheat k t (inv_le_of_inv_le₀ ht ((le_max_right _ _).trans h1))
      ((le_max_left _ _).trans h1)
  obtain ⟨G, i1, i2, i3, j, J, σ, Q⟩ := exists_isVacuumScalingLimit L h A hdyn hHaag hinner hrep
    hlim fun t ht ↦ ⟨1, fun k ↦ norm_exp_le_one_of_nonneg (hpos k) ht.le⟩
  choose ρ hρ using fun k ↦
    (exists_stageRotation D.obj.1 D'.obj.1 (W.size k)).exists
  refine ⟨T, W, 𝓛, G, i1, i2, i3, j, J, σ, hn, hnc, ⟨ε, hε, hband⟩, hrep,
    fun k ↦ stageProjection_surjective _ _, Q, ρ, hρ, fun q x hq ξ ↦ ?_⟩
  refine Q.tendsto_rotation hRot (fun k ↦ ρ k ^ (W.R k * W.m k)) (fun k ↦ 1 / T.n k)
    (fun k ↦ ?_) q x hq ξ
  rw [hΛ k]
  exact rotation_comp_comparison D'.obj.1 T W (hρ k)

/-- Every net with a finite spin tower is statically realised on every unit site, with any dual in
the unitary centre whose pairing is standard and central. The energies come from the supplied net,
the couplings grow with the numbers of blocks, and nothing selects an interaction from the category.
`module: static-vacuum-limit.main` -/
theorem UnitSite.isStaticallyRealised (u : UnitSite C)
    {D' : (Center.isUnitary C).FullSubcategory} [ExactPairing u.unitaryObj.obj.1 D'.obj.1]
    [IsStandard u.unitaryObj.obj.1 D'.obj.1] (hD : IsCentralPairing u.unitaryObj D')
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (hdyn : NetDynamics A.vacuum Rot X) (hRot : A.IsRotationCovariant Rot) (hHaag : A.IsHaagDual)
    (hinner : A.IsInnerContinuous) (hT : Nonempty (FiniteSpinTower A Rot X)) :
    IsStaticallyRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X := by
  -- the constant of the site, before the net
  obtain ⟨a, -, hsched⟩ := u.exists_staticSchedule
  -- the spin tower
  obtain ⟨T, hn, hnc⟩ := hT.some.exists_ready
  have hn2 (k : ℕ) : 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  -- the parameters of the links and the thresholds
  let ε (k : ℕ) : ℝ := (1 / 2) ^ k
  have hε0 (k) : 0 < ε k := by positivity
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose τ R₀ hτ hsite using fun k ↦ exists_staticSiteHamiltonian u.unitaryObj.obj.1 D'.obj.1
    (hn2 k) (T.K k) (T.K_nonneg k) ⟨_, T.T_vacuum_ne_zero hdyn k, T.K_apply_vacuum hdyn k⟩
    (T.isBinShift k) (T.shift_comp_K k) (hε0 k) (T.c k) (k + 1) a (by simp)
  -- the schedule
  obtain ⟨W, hWa, hWτ, hWR⟩ := hsched T.n T.d τ hτ R₀
  have hM (k) : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
  choose h hstat hpos hground hterms hper hband hheat using fun k ↦
    hsite k (W.R k) (W.m k) (W.m_pos k) (hWR k) (hWa ▸ W.m_le k) (W.two_le k) (hM k) (W.copies k)
      (W.isUnitCopies k)
  refine isStaticallyRealised_of_hamiltonians u.unitaryObj D' hD u.vacancy u.isCentralVacancy hdyn
    hRot hHaag hinner T hn hnc W h (fun k ↦ ?_) hpos hground hterms hper (fun k ↦ (hε0 k).le) hε
    hband hheat
  rw [hWτ]
  exact hstat k

end CategoryTheory.Center
