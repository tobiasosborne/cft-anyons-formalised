/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StaticVacuumModel
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.UnitSite

/-! # DRAFT: the stage tower for group codes and for product codes -/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter
open scoped InnerProductSpace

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
  sorry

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
        ∀ k I, L.arc k I = latticeArc D.obj.1 D'.obj.1 (T.n k * t k) I := by
  sorry

/-- The product code is an isometry. `module: static-stage-tower.isometry` -/
theorem staticCode_isometry {Y : C} {n R m d : ℕ} [NeZero n] [NeZero d] (hR : 0 < R)
    {S : Type*} {b : ChainLetter (LinkLetter n d) S → (𝟙_ C ⟶ tensorPow Y m)}
    (hb : IsUnitCopies b) : adjoint (staticCode (R := R) b) ∘L staticCode b = 1 := by
  sorry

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
  sorry

end CategoryTheory.Center
