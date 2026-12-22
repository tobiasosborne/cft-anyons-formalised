/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.LatticeArc
public import CftAnyons.Defs.LocalTower
public import CftAnyons.Defs.NeutralRing
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.StageComparison
public import CftAnyons.Defs.StageObservables
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Fusion.ClockGroupCode
import CftAnyons.Results.Fusion.LatticeArcs
import CftAnyons.Results.Fusion.LatticeCollars
import CftAnyons.Results.Fusion.RefinementStep
import CftAnyons.Results.Fusion.SpinTowerRepad

/-!
# The stage tower with its local observables

The site codes carry the refinement circuits of a finite spin tower to isometries of the neutral
rings. These make a stage tower whose comparison maps are the encodings of the net followed by the
site codes. The stage algebras embed in each other along the tower, and the lattice arc algebras are
its local observables.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Isometries `c k` of the spin spaces into Hilbert spaces `K k` that carry the refinement
circuits to isometries `V k` make a stage tower with the comparison maps `c k ∘L T.T k`. -/
private theorem FiniteSpinTower.exists_stageTower {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] [∀ k, CompleteSpace (K k)]
    (c : ∀ k, SpinWords (T.n k) (T.d k) →L[ℂ] K k) (hc : ∀ k, adjoint (c k) ∘L c k = 1)
    (V : ∀ k, K k →ₗᵢ[ℂ] K (k + 1))
    (hV : ∀ k, (V k).toContinuousLinearMap ∘L c k = c (k + 1) ∘L (T.circuit k).op) :
    ∃ S : StageTower K H, (∀ k, S.Λ k = c k ∘L T.T k) ∧ S.V = V := by
  have hnc (k) (x) : ‖c k x‖ = ‖x‖ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (c k)).2 (hc k) x
  have hP (k) : adjoint (c k ∘L T.T k) ∘L (c k ∘L T.T k) = T.P k := by
    calc _ = adjoint (T.T k) ∘L (adjoint (c k) ∘L c k) ∘L T.T k := by
          rw [ContinuousLinearMap.adjoint_comp]; rfl
      _ = T.P k := by rw [hc]; exact T.adjoint_comp_T k
  have hnT (k) (ξ : H) : ‖T.T k ξ‖ = ‖T.P k ξ‖ := by
    have hPP : T.P k (T.P k ξ) = T.P k ξ :=
      DFunLike.congr_fun (T.isStarProjection k).isIdempotentElem ξ
    have hs : adjoint (T.P k) = T.P k := (T.isStarProjection k).isSelfAdjoint
    have h1 : adjoint (T.T k) (T.T k ξ) = T.P k ξ := DFunLike.congr_fun (T.adjoint_comp_T k) ξ
    have h : ⟪T.T k ξ, T.T k ξ⟫_ℂ = ⟪T.P k ξ, T.P k ξ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, h1, ← ContinuousLinearMap.adjoint_inner_right,
        hs, hPP]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖T.T k ξ‖ ^ 2 = ‖T.P k ξ‖ ^ 2 := by exact_mod_cast h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'
  refine ⟨{ Λ := fun k ↦ c k ∘L T.T k, norm_le_one := fun k ↦ ?_, tendsto_norm := fun ξ ↦ ?_,
            comp_adjoint_comp_self := fun k ↦ ?_, proj_comp_proj_of_le := fun k l h ↦ ?_,
            V := V, summable_norm_sub := ?_ }, fun _ ↦ rfl, rfl⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    change ‖c k (T.T k ξ)‖ ≤ _
    rw [hnc, hnT, one_mul]
    exact ((T.P k).le_opNorm ξ).trans
      (mul_le_of_le_one_left (norm_nonneg _) (T.isStarProjection k).norm_le)
  · have h : (fun k ↦ ‖(c k ∘L T.T k) ξ‖) = fun k ↦ ‖T.P k ξ‖ :=
      funext fun k ↦ (hnc k _).trans (hnT k ξ)
    rw [h]
    exact (T.tendsto_P ξ).norm
  · rw [hP, ContinuousLinearMap.comp_assoc, T.T_comp_P]
  · rw [hP, hP, T.P_comp_P_of_le h]
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) T.summable
    have h : (V k).toContinuousLinearMap ∘L (c k ∘L T.T k) -
        (c (k + 1) ∘L T.T (k + 1)) ∘L (adjoint (c k ∘L T.T k) ∘L (c k ∘L T.T k)) =
        c (k + 1) ∘L ((T.circuit k).op ∘L T.T k - T.T (k + 1) ∘L T.P k) := by
      rw [hP, ← ContinuousLinearMap.comp_assoc, hV, ContinuousLinearMap.comp_sub]
      rfl
    rw [h]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    exact (hnc _ _).trans_le (ContinuousLinearMap.le_opNorm _ ξ)

end CftAnyons

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The lattice vector tower. `module: lattice-stage-tower.tower` -/
theorem exists_latticeStageTower (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (R m : ℕ → ℕ) [∀ k, NeZero (R k)] [∀ k, NeZero (m k)] (hR : ∀ k, R k ∣ R (k + 1))
    (hm : ∀ k, m k * R k < 2 * m (k + 1) * R (k + 1))
    (b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow D.obj.1 (m k)))
    (hb : ∀ k, IsUnitCopies (b k)) :
    ∃ (S : StageTower (fun k ↦ NeutralRing C D.obj.1 (T.n k * (R k * m k))) H)
      (α : ∀ k, StageAlgebra C D.obj.1 (T.n k * (R k * m k)) →⋆ₐ[ℂ]
        StageAlgebra C D.obj.1 (T.n (k + 1) * (R (k + 1) * m (k + 1))))
      (hα : ∀ k, Function.Injective (α k))
      (hV : ∀ k a, stageProjection D.obj.1 _ (α k a) ∘L (S.V k).toContinuousLinearMap =
        (S.V k).toContinuousLinearMap ∘L stageProjection D.obj.1 _ a),
      (∀ k, S.Λ k = siteCode (b k) ∘L T.T k) ∧
      (∀ k, (S.V k).toContinuousLinearMap ∘L siteCode (b k) =
        siteCode (b (k + 1)) ∘L (T.circuit k).op) ∧
      ∃ L : (stageObservables S α hα hV).Local,
        ∀ k I, L.arc k I = latticeArc D.obj.1 D'.obj.1 (T.n k * (R k * m k)) I := by
  have hR0 (k) : 0 < R k := NeZero.pos (R k)
  have step (k : ℕ) := stageStep D D' hD i hi (T.n_succ k) (t := R k * m k)
    (s := R (k + 1) * m (k + 1)) (by
      linarith [hm k, mul_comm (R k) (m k), mul_comm (R (k + 1)) (m (k + 1))])
    (hR0 k) (hR0 (k + 1)) ((hR k).mul_left 2) (isUnitCopies_groupCopies (hR0 k) (hb k))
    (isUnitCopies_groupCopies (hR0 (k + 1)) (hb (k + 1))) (T.circuit k)
  choose V α hinj hπ hC hcollar using step
  obtain ⟨S, hΛ, rfl⟩ := T.exists_stageTower (fun k ↦ siteCode (b k))
    (fun k ↦ siteCode_isometry (hR0 k) (hb k)) V hC
  refine ⟨S, α, hinj, hπ, hΛ, hC, ⟨fun k I ↦ latticeArc D.obj.1 D'.obj.1 _ I,
    fun k I J h ↦ latticeArc_mono _ _ _ h, fun k I J h x hx y hy ↦ latticeArc_commute _ _ _ h hx hy,
    fun I J hIJ ↦ ?_⟩, fun _ _ ↦ rfl⟩
  obtain ⟨k₀, h⟩ := exists_latticeCollar D.obj.1 D'.obj.1 (n := T.n) (s := fun k ↦ R k * m k)
    T.n_succ T.depth T.width α hcollar hIJ
  refine eventually_atTop.2 ⟨k₀, fun k hk l hkl a ha ↦ ?_⟩
  let O := stageObservables S α hinj hπ
  let x (l : ℕ) : StageAlgebra C D.obj.1 (T.n l * (R l * m l)) :=
    if h : k ≤ l then O.carry h a else 0
  have hx (l) (h : k ≤ l) : x l = O.carry h a := dite_eq_left h
  have := h k hk x (by rw [hx k le_rfl, O.carry_refl]; exact ha)
    (fun l hl ↦ by rw [hx l hl, hx (l + 1) (Nat.le_succ_of_le hl), O.carry_succ hl]; rfl) l hkl
  rwa [hx l hkl] at this

end CategoryTheory.Center
