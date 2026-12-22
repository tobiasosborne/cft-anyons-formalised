/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.LatticeSchedule
public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.StageRotation
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.VacuumScalingLimit
import CftAnyons.Results.Fusion.DualHalfBraiding
import CftAnyons.Results.Fusion.LatticeSchedule
import CftAnyons.Results.Fusion.LatticeVectorTower
import CftAnyons.Results.Fusion.SpinTowerRepad
import CftAnyons.Results.Fusion.StageAlgebra
import CftAnyons.Results.Fusion.StageRotation
import CftAnyons.Results.Fusion.StandardDuals
import CftAnyons.Results.Limits.VacuumScalingLimit

/-!
# The lattice half of the common vacuum theorem

For a net on the circle with a finite spin tower, the neutral rings of a unit site carry local
Hamiltonians whose vacuum scaling limit is the net, with its rotations. The site and its dual are
chosen before the net. This assembles L94 §1 from the lattice tower of L41 and the limits of L42.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Topology

namespace CategoryTheory.Center

open CftAnyons.UnitChart

/-- The rings grow, and a term of the Hamiltonian covers `2 m = O(log M)` sites and a
vanishing part of the circle. `module: lattice-vacuum-limit.sizes` -/
theorem LatticeSchedule.sizes {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [DaggerCategory C]
    {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c)
    (hn : 2 ≤ n 0) (hn2 : ∀ k, n (k + 1) = 2 * n k) :
    StrictMono W.size ∧ (∀ k, ((2 * W.m k : ℕ) : ℝ) ≤ 2 * W.logBound * (1 + Real.log (W.size k))) ∧
      Tendsto (fun k ↦ ((2 * W.m k : ℕ) : ℝ) / W.size k) atTop (𝓝 0) := by
  have hn0 (k) : k + 2 ≤ n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [hn2]; omega
  have hR (k) := W.two_le_R k
  have hm (k) := W.m_pos k
  refine ⟨strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · change n k * (W.R k * W.m k) < n (k + 1) * (W.R (k + 1) * W.m (k + 1))
    have h := Nat.mul_lt_mul_of_pos_left (W.size_lt k) (show 0 < n k by linarith [hn0 k])
    rw [hn2]
    nlinarith
  · have h1 : (0 : ℝ) < (n k * W.R k : ℕ) := by
      exact_mod_cast Nat.mul_pos (show 0 < n k by linarith [hn0 k])
        (show 0 < W.R k by linarith [hR k])
    have h2 : ((n k * W.R k : ℕ) : ℝ) ≤ (W.size k : ℕ) := by
      exact_mod_cast show n k * W.R k ≤ n k * (W.R k * W.m k) by
        rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (hm k)
    have h3 := Real.log_le_log h1 h2
    have h4 := mul_le_mul_of_nonneg_left h3 W.logBound_pos.le
    have h5 := W.m_le k
    push_cast at *
    linarith
  · refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : 0 < W.size k := Nat.mul_pos (show 0 < n k by linarith [hn0 k])
      (Nat.mul_pos (show 0 < W.R k by linarith [hR k]) (hm k))
    rw [div_le_div_iff₀ (by exact_mod_cast h1) (by positivity)]
    have : 2 * W.m k * (k + 1) ≤ 1 * W.size k := by
      change _ ≤ 1 * (n k * (W.R k * W.m k))
      calc 2 * W.m k * (k + 1) ≤ (W.R k * W.m k) * n k :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (hR k)) (by linarith [hn0 k])
        _ = _ := by ring
    exact_mod_cast this

/-- The lattice half of the common vacuum theorem L94 §1. For a net with its rotations and
heat, a finite spin tower with at least two bins, a site in the unitary centre with a standard dual
and a central vacancy, and a schedule, there is a lattice vacuum model whose Hamiltonians have the
net as vacuum scaling limit. The rotations by
    whole groups converge to the rotations of the net. `module: lattice-vacuum-limit.limit` -/
theorem exists_latticeVacuumLimit {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
      (hdyn : NetDynamics A.vacuum Rot X)
    (hRot : A.IsRotationCovariant Rot) (hHaag : A.IsHaagDual) (hinner : A.IsInnerContinuous)
    (T : FiniteSpinTower A Rot X) (hn : 2 ≤ T.n 0) (W : LatticeSchedule D.obj.1 T.n T.d T.c) :
    ∃ (𝓛 : LatticeVacuumModel D.obj.1 D'.obj.1 T W)
      (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (j : ∀ k, NeutralRing C D.obj.1 (W.size k) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
      (σ : ∀ k, StageAlgebra C D.obj.1 (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
      𝓛.loc.Represents A ∧ (∀ k, Function.Surjective (𝓛.obs.π k)) ∧
      IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ ∧
      ∃ ρ : ∀ k, unitary (StageAlgebra C D.obj.1 (W.size k)),
        (∀ k, IsStageRotation D.obj.1 D'.obj.1 (W.size k) (ρ k)) ∧
        ∀ (q : ℕ → ℤ) (u : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / T.n k)) atTop (𝓝 u) → ∀ ξ,
          let r := fun k ↦
            (((ρ k ^ (W.R k * W.m k)) ^ q k : unitary (StageAlgebra C D.obj.1 (W.size k))) :
            StageAlgebra C D.obj.1 (W.size k))
          Tendsto (fun k ↦
            j k (stageProjection D.obj.1 _ (r k) (adjoint (j k).toContinuousLinearMap (J ξ))))
            atTop (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) ∧
          Tendsto (fun k ↦ σ k (r k) (J ξ)) atTop (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) := by
  have hX := hdyn.extendedTraceNorm_rpow_ne_top
  obtain ⟨S, α, hα, hV, L, h, δ, hΛ, hVC, hsurj, hL, hrep, hs, hh, hterms, hper, hrot, hheat, -, -,
    hδ, hδ1, -⟩ :=
    exists_latticeVectorTower D D' hD i hi T hn hX W
  let 𝓛 : LatticeVacuumModel D.obj.1 D'.obj.1 T W := ⟨S, α, hα, hV, L, h, hΛ, hVC, hL, hs, hh,
    hterms, hper⟩
  obtain ⟨G, _, _, _, j, J, σ, Q⟩ := exists_isVacuumScalingLimit L h A hdyn hHaag hinner hrep
    hheat (fun t ht ↦ by
      obtain ⟨c, hc⟩ := hδ.bddAbove_range
      exact ⟨Real.exp (t * c), fun k ↦ (hδ1 k t ht.le).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hc ⟨k, rfl⟩) ht.le))⟩)
  have hex (k) := (exists_stageRotation D.obj.1 D'.obj.1 (W.size k)).exists
  choose ρ hρ using hex
  refine ⟨𝓛, G, _, _, _, j, J, σ, hrep, hsurj, Q, ρ, hρ, fun q u hq ξ ↦ ?_⟩
  refine Q.tendsto_rotation hRot (fun k ↦ ρ k ^ (W.R k * W.m k)) (fun k ↦ 1 / T.n k)
    (fun k ↦ ?_) q u hq ξ
  have h2 : stageProjection D.obj.1 (W.size k) (ρ k : StageAlgebra C D.obj.1 (W.size k)) =
      ringOp Puncture.unit.dual
        (ringRotation Puncture.unit.obj.obj D.obj.1 D'.obj.1 (W.size k)).toLinearMap := by
    rw [stageProjection_apply]
    exact hρ k Puncture.unit
  change stageProjection D.obj.1 _ ((ρ k ^ (W.R k * W.m k) : unitary _) :
    StageAlgebra C D.obj.1 _) ∘L S.Λ k =
    S.Λ k ∘L _
  rw [SubmonoidClass.coe_pow, map_pow, h2]
  exact (hrot k).2

/-- A unit site has a standard dual in the unitary centre, chosen before any net.
`module: lattice-vacuum-limit.site` -/
theorem UnitSite.exists_standardDual {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), letI := P; IsCentralPairing u.unitaryObj D' := by
  obtain ⟨E', P, hP⟩ := hasStandardDuals (C := C) u.obj.1
  let _ := P
  let _ := hP
  obtain ⟨e', he', -, Q, hQ1, hQ2⟩ := HalfBraiding.exists_dual (E := u.obj.1)
    (E' := E') u.obj.2 u.isUnitary
  exact ⟨⟨⟨E', e'⟩, he'⟩, P, hP, ⟨⟨Q.coevaluation.hom, hQ1⟩, ⟨Q.evaluation.hom, hQ2⟩⟩⟩

/-- For a unit site, chosen before the net, every net with a finite spin tower has a
finite spin tower and a schedule to which `exists_latticeVacuumLimit` applies,
    with `n² ≤ c`. `module: lattice-vacuum-limit.ready` -/
theorem UnitSite.exists_schedule_tower {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : UnitSite C) {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hT : Nonempty (FiniteSpinTower A Rot X)) :
    ∃ T : FiniteSpinTower A Rot X, 2 ≤ T.n 0 ∧ (∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) ∧
      Nonempty (LatticeSchedule u.unitaryObj.obj.1 T.n T.d T.c) := by
  obtain ⟨T, hn, hc⟩ := hT.some.exists_ready
  have hn' (k : ℕ) : 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  exact ⟨T, hn, hc, u.nonempty_latticeSchedule T.n T.d hn' T.c⟩

/-- The lattice half of L94 §1 with its order of choices. Every unit site has a dual,
chosen before any net, such that every net with rotations, a heat, Haag duality, inner continuity
and a finite spin tower is lattice realised on that site. In the library the trivial net and the
ultralocal net (module ultralocal-example) satisfy the hypotheses. The second is not a conformal
field theory. On the site `1 ⊕ 1` the rings do not see the category.
`module: lattice-vacuum-limit.uniform` -/
theorem UnitSite.exists_dual_forall_isLatticeRealised {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P),
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H},
          NetDynamics A.vacuum Rot X →
        A.IsRotationCovariant Rot → A.IsHaagDual → A.IsInnerContinuous →
          Nonempty (FiniteSpinTower A Rot X) →
        IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X := by
  obtain ⟨D', P, hP, hD⟩ := u.exists_standardDual
  refine ⟨D', P, hP, fun hdyn hRot hHaag hinner hT ↦ ?_⟩
  obtain ⟨T, hn, hc, ⟨W⟩⟩ := u.exists_schedule_tower hT
  obtain ⟨𝓛, G, i1, i2, i3, j, J, σ, h1, h2, h, hr⟩ := exists_latticeVacuumLimit u.unitaryObj D' hD
    u.vacancy u.isCentralVacancy hdyn hRot hHaag hinner T hn W
  exact ⟨T, W, 𝓛, G, i1, i2, i3, j, J, σ, hn, hc, h1, h2, h, hr⟩

private theorem trivialCircleNet_netDynamics :
    NetDynamics trivialCircleNet.vacuum (fun _ ↦ 1) (1 : ℂ →L[ℂ] ℂ) where
  norm_vacuum := trivialCircleNet.vacuum_norm
  nonneg := zero_le_one
  le_one := le_rfl
  injective := Function.injective_id
  apply_vacuum := rfl
  eq_smul_vacuum_of_apply_eq ξ _ := ⟨ξ, by
    change ξ = ξ • trivialMobiusNet.vacuum
    rw [trivialMobiusNet_vacuum, smul_eq_mul, mul_one]⟩
  extendedTraceNorm_rpow_ne_top t _ := by
    rw [CFC.one_rpow]
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun n ↦ iSup_le fun e ↦
      iSup_le fun f ↦ iSup_le fun he ↦ iSup_le fun hf ↦ ?_)
    have hn : n ≤ 1 := by simpa using he.linearIndependent.fintype_card_le_finrank
    have hk (k : Fin n) : ‖inner ℂ (f k) ((1 : ℂ →L[ℂ] ℂ) (e k))‖ₑ ≤ 1 := by
      rw [← eNorm_one (G := ℂ)]
      refine eNorm_le_iff_norm_le.2 ((norm_inner_le_norm _ _).trans ?_)
      rw [hf.1 k, one_apply_eq_self, he.1 k, one_mul, norm_one]
    refine (Finset.sum_le_sum fun k _ ↦ hk k).trans ?_
    simpa using hn
  rotation_comp _ := rfl

/-- All hypotheses of `UnitSite.exists_dual_forall_isLatticeRealised` hold together: the trivial net
is lattice realised on every unit site. -/
example {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P),
      IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 trivialCircleNet (fun _ ↦ 1) 1 := by
  obtain ⟨D', P, hP, h⟩ := u.exists_dual_forall_isLatticeRealised
  exact ⟨D', P, hP, h trivialCircleNet_netDynamics trivialCircleNet_isRotationCovariant
    trivialCircleNet_isHaagDual trivialCircleNet_isInnerContinuous
    nonempty_finiteSpinTower_trivialCircleNet⟩

end CategoryTheory.Center
