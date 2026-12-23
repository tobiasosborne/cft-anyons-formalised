/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.StaticVacuumModel
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Carrier.NeutralRingSchedule
import CftAnyons.Results.Fusion.GroupCode
import CftAnyons.Results.Fusion.LatticeStageTower
import CftAnyons.Results.Fusion.RefinementStep

/-!
# The stage tower for group codes and for product codes

Module `static-stage-tower`. One step of the lattice tower and the tower with its local observables,
for any group codes whose registers split isometrically along the stages. The clock code has the
registers with one mark. The product code of a static schedule has one register state, so its
registers split without a condition on the numbers of blocks.

## Main results

* `CategoryTheory.Center.groupStageStep`, `CategoryTheory.Center.exists_groupStageTower`: the step
  and the tower for group codes.
* `CategoryTheory.Center.staticCode_isometry`, `CategoryTheory.Center.exists_staticStageTower`: the
  product code is an isometry, and the tower of a static schedule.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter
open scoped DaggerCategory

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- One step of the lattice tower for any group codes whose registers split isometrically.
`module: static-stage-tower.step` -/
theorem groupStageStep (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {n m t s d d' depth width : ℕ} [NeZero n] [NeZero m] [NeZero (n * t)] [NeZero (m * s)]
    (hm : m = 2 * n) (hts : t ≤ 2 * s) {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ'] [DecidableEq Λ]
    {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow D.obj.1 t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Λ' → (𝟙_ C ⟶ tensorPow D.obj.1 s)} (hg' : IsUnitCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width)
    (μ : Λ → Λ' × Λ' → ℂ)
    (hμ : ∀ r r', ∑ x, starRingEnd ℂ (μ r x) * μ r' x = if r = r' then 1 else 0)
    (χ : (ZMod n → Λ) → ℂ) (χ' : (ZMod m → Λ') → ℂ)
    (hχ : ∀ l', ∑ l, χ l * ∏ p, μ (l p)
      (l' (2 * (p.val : ZMod m)), l' (2 * (p.val : ZMod m) + 1)) = χ' l') :
    ∃ (V : NeutralRing C D.obj.1 (n * t) →ₗᵢ[ℂ] NeutralRing C D.obj.1 (m * s))
      (α : StageAlgebra C D.obj.1 (n * t) →⋆ₐ[ℂ] StageAlgebra C D.obj.1 (m * s)),
      Function.Injective α ∧
      (∀ a, stageProjection D.obj.1 (m * s) (α a) ∘L V.toContinuousLinearMap =
        V.toContinuousLinearMap ∘L stageProjection D.obj.1 (n * t) a) ∧
      V.toContinuousLinearMap ∘L groupCode g χ = groupCode g' χ' ∘L L.op ∧
      ∀ (k : ℕ) (j : ℤ), 0 < k →
        ∀ (hL : s * (2 * k + 2 * (depth * (width - 1))) < m * s)
          (hold : t * k + (n * t - t * k) = n * t),
        ∀ a ∈ stageArc D.obj.1 D'.obj.1 hold (((t : ℤ) * j : ℤ) : ZMod (n * t)),
          α a ∈ stageArc D.obj.1 D'.obj.1 (Nat.add_sub_of_le hL.le)
            (((s : ℤ) * (2 * j - ((depth * (width - 1) : ℕ) : ℤ)) : ℤ) : ZMod (m * s)) := by
  obtain ⟨hM, hN⟩ := slotWord_length_count hm hts
  obtain ⟨hpairs, pairs, layers, _, V, hP, hLay, rfl, -, hV, hC⟩ :=
    exists_refinementCircuit D.obj.1 D'.obj.1 (i := i.f) hi hm hts hg hg' L μ hμ χ χ' hχ _ rfl hM hN
  obtain ⟨α, hinj, hαV, hcollar⟩ := exists_stageHom_of_circuit D D' hD i hm hts _ rfl hM hN hpairs
    pairs layers hP hLay V hV
  exact ⟨V, α, hinj, hαV, hC, hcollar⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The lattice vector tower for any group codes whose registers split isometrically along the
stages. `module: static-stage-tower.tower` -/
theorem exists_groupStageTower (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (t : ℕ → ℕ) [∀ k, NeZero (t k)] (ht : ∀ k, t k ≤ 2 * t (k + 1))
    {Λ : ℕ → Type*} [∀ k, Fintype (Λ k)] [∀ k, DecidableEq (Λ k)]
    (g : ∀ k, Fin (T.d k) × Λ k → (𝟙_ C ⟶ tensorPow D.obj.1 (t k))) (hg : ∀ k, IsUnitCopies (g k))
    (χ : ∀ k, (ZMod (T.n k) → Λ k) → ℂ) (hχ1 : ∀ k, ∑ l, ‖χ k l‖ ^ 2 = 1)
    (μ : ∀ k, Λ k → Λ (k + 1) × Λ (k + 1) → ℂ)
    (hμ : ∀ k r r', ∑ x, starRingEnd ℂ (μ k r x) * μ k r' x = if r = r' then 1 else 0)
    (hχ : ∀ k l', ∑ l, χ k l * ∏ p, μ k (l p)
      (l' (2 * (p.val : ZMod (T.n (k + 1)))), l' (2 * (p.val : ZMod (T.n (k + 1))) + 1)) =
        χ (k + 1) l') :
    ∃ (S : StageTower (fun k ↦ NeutralRing C D.obj.1 (T.n k * t k)) H)
      (α : ∀ k, StageAlgebra C D.obj.1 (T.n k * t k) →⋆ₐ[ℂ]
        StageAlgebra C D.obj.1 (T.n (k + 1) * t (k + 1)))
      (hα : ∀ k, Function.Injective (α k))
      (hV : ∀ k a, stageProjection D.obj.1 _ (α k a) ∘L (S.V k).toContinuousLinearMap =
        (S.V k).toContinuousLinearMap ∘L stageProjection D.obj.1 _ a),
      (∀ k, S.Λ k = groupCode (g k) (χ k) ∘L T.T k) ∧
      (∀ k, (S.V k).toContinuousLinearMap ∘L groupCode (g k) (χ k) =
        groupCode (g (k + 1)) (χ (k + 1)) ∘L (T.circuit k).op) ∧
      ∃ L : (stageObservables S α hα hV).Local,
        ∀ k I, L.arc k I = latticeArc D.obj.1 D'.obj.1 (T.n k * t k) I :=
  exists_stageTower_of_steps D.obj.1 D'.obj.1 T t (fun k ↦ groupCode (g k) (χ k))
    (fun k ↦ groupCode_isometry (hg k) (hχ1 k)) fun k ↦ groupStageStep D D' hD i hi (T.n_succ k)
      (ht k) (hg k) (hg (k + 1)) (T.circuit k) (μ k) (hμ k) (χ k) (χ (k + 1)) (hχ k)

/-- The group letters of the product code are orthonormal copies of the unit.
Auxiliary to `module: static-stage-tower.isometry`. -/
theorem isUnitCopies_staticLetters {Y : C} {n R m d : ℕ} [NeZero n] [NeZero d] (hR : 0 < R)
    {S : Type*} {b : ChainLetter (LinkLetter n d) S → (𝟙_ C ⟶ tensorPow Y m)}
    (hb : IsUnitCopies b) :
    IsUnitCopies fun p : Fin d × Unit ↦ unitWord b R (fun i ↦
      if i.val = 0 then .inl (p.1, 0) else .inr none) ≫ (blockPowerIso Y m R).hom := by
  have hρ : (blockPowerIso Y m R).hom ≫ (blockPowerIso Y m R).hom† = 𝟙 _ := by
    rw [blockPowerIso_isUnitary Y m R, Iso.hom_inv_id]
  have hw := hb.unitWord R
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩ <;>
    rw [DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hρ]
  · exact hw.1 _
  · refine hw.2 _ _ fun h ↦ hpq (Prod.ext ?_ rfl)
    simpa using congrFun h ⟨0, hR⟩

/-- The product code is an isometry. `module: static-stage-tower.isometry` -/
theorem staticCode_isometry {Y : C} {n R m d : ℕ} [NeZero n] [NeZero d] (hR : 0 < R)
    {S : Type*} {b : ChainLetter (LinkLetter n d) S → (𝟙_ C ⟶ tensorPow Y m)}
    (hb : IsUnitCopies b) : adjoint (staticCode (R := R) b) ∘L staticCode b = 1 :=
  groupCode_isometry (isUnitCopies_staticLetters hR hb) (by simp)

/-- The lattice vector tower for the product codes of a static schedule.
`module: static-stage-tower.static` -/
theorem exists_staticStageTower (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (W : StaticSchedule D.obj.1 T.n T.d) :
    ∃ (S : StageTower (fun k ↦ NeutralRing C D.obj.1 (W.size k)) H)
      (α : ∀ k, StageAlgebra C D.obj.1 (W.size k) →⋆ₐ[ℂ] StageAlgebra C D.obj.1 (W.size (k + 1)))
      (hα : ∀ k, Function.Injective (α k))
      (hV : ∀ k a, stageProjection D.obj.1 _ (α k a) ∘L (S.V k).toContinuousLinearMap =
        (S.V k).toContinuousLinearMap ∘L stageProjection D.obj.1 _ a),
      (∀ k, S.Λ k = staticCode (W.copies k) ∘L T.T k) ∧
      (∀ k, (S.V k).toContinuousLinearMap ∘L staticCode (W.copies k) =
        staticCode (W.copies (k + 1)) ∘L (T.circuit k).op) ∧
      ∃ L : (stageObservables S α hα hV).Local,
        ∀ k I, haveI : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
          L.arc k I = latticeArc D.obj.1 D'.obj.1 (W.size k) I := by
  have hR (k) : 0 < W.R k := two_pos.trans_le (W.two_le_R k)
  have _ (k : ℕ) : NeZero (W.R k * W.m k) := ⟨(Nat.mul_pos (hR k) (W.m_pos k)).ne'⟩
  exact exists_groupStageTower D D' hD i hi T (fun k ↦ W.R k * W.m k)
    (fun k ↦ by
      linarith [W.size_lt k, mul_comm (W.R k) (W.m k), mul_comm (W.R (k + 1)) (W.m (k + 1))])
    (Λ := fun _ ↦ Unit) _ (fun k ↦ isUnitCopies_staticLetters (hR k) (W.isUnitCopies k))
    (fun _ _ ↦ 1) (by simp) (fun _ _ _ ↦ 1) (by simp) (by simp)

end CategoryTheory.Center
