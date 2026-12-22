/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.LatticeArc
public import CftAnyons.Defs.LatticeSchedule
public import CftAnyons.Defs.LocalTower
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.NeutralRing
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.RingSpace
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.SiteHamiltonian
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.StageComparison
public import CftAnyons.Defs.StageObservables
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Results.Fusion.LatticeSchedule
import CftAnyons.ForMathlib.ExponentialShift
import CftAnyons.Results.Carrier.SiteExistence
import CftAnyons.Results.Fusion.DualHalfBraiding
import CftAnyons.Results.Fusion.LatticeRepresentatives
import CftAnyons.Results.Fusion.LatticeRingHeat
import CftAnyons.Results.Fusion.LatticeStageTower
import CftAnyons.Results.Fusion.SiteClockHamiltonian
import CftAnyons.Results.Fusion.SpinTowerRepad
import CftAnyons.Results.Fusion.StageAlgebra
import CftAnyons.Results.Fusion.StandardDuals

/-!
# The lattice tower of a finite spin tower

This assembles L41 §§3 and 4. A finite spin tower of a net and a lattice schedule give one stage
tower of neutral rings with embeddings of the stage algebras, local observables that represent the
net, and local Hamiltonians whose heat, real times and rotations converge to those of the net. The
second theorem shows that every net with a finite spin tower meets the other hypotheses in every
unitary fusion category.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Topology

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- heartbeats: the default limit is exhausted at `whnf` in the statement and its assembly.
set_option maxHeartbeats 400000 in
-- The statement is one long conjunction over the stages; elaborating it takes most of the time.
/-- The lattice tower of a finite spin tower. `module: lattice-vector-tower.tower` -/
theorem exists_latticeVectorTower (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (hn : 2 ≤ T.n 0) (hX : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤)
    (W : LatticeSchedule D.obj.1 T.n T.d T.c) :
    ∃ (S : StageTower (fun k ↦ NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k))) H)
      (α : ∀ k, StageAlgebra C D.obj.1 (T.n k * (W.R k * W.m k)) →⋆ₐ[ℂ]
        StageAlgebra C D.obj.1 (T.n (k + 1) * (W.R (k + 1) * W.m (k + 1))))
      (hα : ∀ k, Function.Injective (α k))
      (hV : ∀ k a, stageProjection D.obj.1 _ (α k a) ∘L (S.V k).toContinuousLinearMap =
        (S.V k).toContinuousLinearMap ∘L stageProjection D.obj.1 _ a)
      (L : (stageObservables S α hα hV).Local)
      (h : ∀ k, StageAlgebra C D.obj.1 (T.n k * (W.R k * W.m k))) (δ : ℕ → ℝ),
      (∀ k, S.Λ k = siteCode (W.copies k) ∘L T.T k) ∧
      (∀ k, (S.V k).toContinuousLinearMap ∘L siteCode (W.copies k) =
        siteCode (W.copies (k + 1)) ∘L (T.circuit k).op) ∧
      (∀ k, Function.Surjective ((stageObservables S α hα hV).π k)) ∧
      (∀ k I, L.arc k I = latticeArc D.obj.1 D'.obj.1 (T.n k * (W.R k * W.m k)) I) ∧
      L.Represents A ∧
      (∀ k, IsSelfAdjoint (h k)) ∧
      (∀ k, IsSiteHamiltonian D.obj.1 D'.obj.1 (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
        (Nat.mul_assoc _ _ _) (W.copies k) (T.K k) (h k)) ∧
      (∀ k, ∃ (h2 : 2 * W.m k + (T.n k * (W.R k * W.m k) - 2 * W.m k) = T.n k * (W.R k * W.m k))
        (x : Fin (T.n k * W.R k) → StageAlgebra C D.obj.1 (T.n k * (W.R k * W.m k))),
        h k = ∑ j, x j ∧ ∀ j, IsSelfAdjoint (x j) ∧
          x j ∈ stageArc D.obj.1 D'.obj.1 h2 ((j.val * W.m k : ℕ) : ZMod _)) ∧
      (∀ k (p : Puncture C), Commute
        (ringOp p.dual (ringRotation p.obj.obj D.obj.1 D'.obj.1
          (T.n k * (W.R k * W.m k))).toLinearMap ^ (W.R k * W.m k))
        (block ((stageEquiv D.obj.1 _ (h k) :
          naturalFamilyAlgebra C D.obj.1 (T.n k * (W.R k * W.m k))) :
            PunctureSum C D.obj.1 _ →L[ℂ] _) p p)) ∧
      (∀ k, let U : NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k)) →L[ℂ] NeutralRing C D.obj.1 _ :=
          ringOp Puncture.unit.dual (ringRotation Puncture.unit.obj.obj D.obj.1 D'.obj.1
            (T.n k * (W.R k * W.m k))).toLinearMap ^ (W.R k * W.m k)
        U ∈ unitary
            (NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k)) →L[ℂ] NeutralRing C D.obj.1 _) ∧
          U ∘L S.Λ k = S.Λ k ∘L (Rot (1 / T.n k) : H →L[ℂ] H)) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm
        (NormedSpace.exp ((-t : ℂ) • stageProjection D.obj.1 _ (h k)) -
          S.Λ k ∘L (X ^ t) ∘L adjoint (S.Λ k))) atTop (𝓝 0)) ∧
      (∀ (T₀ ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ T₀ →
        ‖NormedSpace.exp (((t : ℂ) * Complex.I) • stageProjection D.obj.1 _ (h k)) ∘L S.Λ k -
          S.Λ k ∘L stripUnitary X t‖ ≤ ε) ∧
      (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ k (t : ℝ), 0 ≤ t → ‖NormedSpace.exp ((-t : ℂ) • h k)‖ ≤ Real.exp (t * δ k)) ∧
      (∀ k (t : ℝ), 0 ≤ t →
        ‖NormedSpace.exp ((-t : ℂ) • (h k + (δ k : ℂ) • (1 : StageAlgebra C D.obj.1 _)))‖ ≤ 1) ∧
      (∀ k (t : ℝ), 0 ≤ t →
        let G : NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k)) →L[ℂ] NeutralRing C D.obj.1 _ :=
          NormedSpace.exp ((-t : ℂ) • (stageProjection D.obj.1 _ (h k) + (δ k : ℂ) • 1))
        0 ≤ G ∧ G ≤ 1 ∧ Function.Injective G) ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm
        (NormedSpace.exp ((-t : ℂ) • (stageProjection D.obj.1 _ (h k) + (δ k : ℂ) • 1)) -
          S.Λ k ∘L (X ^ t) ∘L adjoint (S.Λ k))) atTop (𝓝 0) := by
  have hR0 (k) : 0 < W.R k := two_pos.trans_le (W.two_le_R k)
  have hn' (k : ℕ) : k + 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  obtain ⟨S, α, hα, hV, hΛ, hVC, L, hL⟩ :=
    exists_latticeStageTower D D' hD i hi T W.R W.m W.R_dvd W.size_lt W.copies W.isUnitCopies
  have h3 (k) : 3 ≤ T.n k * W.R k := (by omega : 3 ≤ 2 * 2).trans
    (Nat.mul_le_mul ((Nat.le_add_left 2 k).trans (hn' k)) (W.two_le_R k))
  have hM (k) : 2 * W.m k + (T.n k * (W.R k * W.m k) - 2 * W.m k) = T.n k * (W.R k * W.m k) := by
    have := Nat.mul_le_mul_right (W.m k) (W.two_le k)
    rw [Nat.mul_assoc] at this
    omega
  choose h hh hs hx using fun k ↦ exists_isSiteHamiltonian D.obj.1 D'.obj.1 (hR0 k) (W.two_le k)
    (h3 k) (W.m_pos k) (Nat.mul_assoc (T.n k) (W.R k) (W.m k))
    (hM k) (W.isUnitCopies k) (K := T.K k)
    (.of_nonneg (T.K_nonneg k))
  obtain ⟨δ, hδ0, hδ, hδ1⟩ := exists_siteShift D.obj.1 D'.obj.1 T hn hR0 W.two_le_R
    (fun k ↦ W.two_le k) W.card_le W.energy_lt W.isUnitCopies h hs hh
  have heat {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :=
    tendsto_siteHeat D.obj.1 D'.obj.1 T hX hn hR0 W.two_le_R (fun k ↦ W.two_le k) W.card_le
      W.energy_lt W.logBound W.m_le W.isUnitCopies h hh hη ht
  refine ⟨S, α, hα, hV, L, h, δ, hΛ, hVC, fun k ↦ stageProjection_surjective _ _, hL,
    represents_latticeArc _ _ T W.isUnitCopies S α hα hV hΛ L hL, hs, hh, fun k ↦ ⟨hM k, hx k⟩,
    fun k p ↦ (hh k).period (T.isBinShift k) (T.shift_comp_K k) p, fun k ↦ ?_, fun t ht ↦ ?_,
    fun T₀ ε hε ↦ ?_, hδ0, hδ, fun k t ht ↦ norm_exp_le_of_shift _ (hδ1 k t ht), hδ1,
    fun k t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hΛ k]
    exact siteRotation_comp_siteCode D.obj.1 D'.obj.1 T (hR0 k) (W.isUnitCopies k)
  · refine (heat (η := fun _ ↦ 0) tendsto_const_nhds ht).congr fun k ↦ ?_
    rw [hΛ k, Complex.ofReal_zero, zero_smul, add_zero]
  · filter_upwards [tendsto_siteEvolution D.obj.1 D'.obj.1 T hn hR0 W.two_le_R (fun k ↦ W.two_le k)
      W.card_le W.energy_lt W.isUnitCopies h hh T₀ hε] with k hk t ht
    rw [hΛ k]
    exact hk t ht
  · intro G
    refine exp_heat_facts ?_ ((map_exp_shift (stageProjection D.obj.1 _) (h k) (δ k) t).trans
      (hδ1 k t ht))
    have h1 : IsSelfAdjoint (stageProjection D.obj.1 _ (h k)) := (hs k).map _
    have h2 := h1.add (IsSelfAdjoint.smul (R := ℂ) (Complex.conj_ofReal (δ k))
      (IsSelfAdjoint.one (NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k)) →L[ℂ] _)))
    exact IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) h2
  · refine (heat hδ ht).congr fun k ↦ ?_
    rw [hΛ k]

/-- For every net with a finite spin tower all other hypotheses of `exists_latticeVectorTower` can
be met, in every unitary fusion category. `module: lattice-vector-tower.data` -/
theorem exists_latticeVectorTower_data (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (hdyn : NetDynamics A.vacuum Rot X) (T₀ : FiniteSpinTower A Rot X) :
    ∃ (D D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing D.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P) (_ : letI := P; IsCentralPairing D D')
      (i : 𝟙_ (Center C) ⟶ D.obj) (_ : IsCentralVacancy i) (T : FiniteSpinTower A Rot X),
      2 ≤ T.n 0 ∧ (∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) ∧
      (∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤) ∧
      Nonempty (LatticeSchedule D.obj.1 T.n T.d T.c) := by
  obtain ⟨u, -⟩ := UnitSite.exists_power_eq_one (C := C)
  obtain ⟨E', P, hP⟩ := hasStandardDuals (C := C) u.obj.1
  let _ := P
  let _ := hP
  obtain ⟨e', he', -, Q, hQ1, hQ2⟩ := HalfBraiding.exists_dual (E := u.obj.1) (E' := E') u.obj.2
    u.isUnitary
  obtain ⟨T, hn, hc⟩ := T₀.exists_ready
  have hn' (k : ℕ) : 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  exact ⟨u.unitaryObj, ⟨⟨E', e'⟩, he'⟩, P, hP, ⟨⟨Q.coevaluation.hom, hQ1⟩, ⟨Q.evaluation.hom, hQ2⟩⟩,
    u.vacancy, u.isCentralVacancy, T, hn, hc, hdyn.extendedTraceNorm_rpow_ne_top,
    u.nonempty_latticeSchedule T.n T.d hn' T.c⟩

end CategoryTheory.Center
