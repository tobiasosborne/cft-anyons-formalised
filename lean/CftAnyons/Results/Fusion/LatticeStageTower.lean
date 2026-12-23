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
import CftAnyons.ForMathlib.PartialIsometryCode
import CftAnyons.ForMathlib.SequenceFromIndex
import CftAnyons.Results.Fusion.ClockGroupCode
import CftAnyons.Results.Fusion.LatticeArcs
import CftAnyons.Results.Fusion.LatticeCollars
import CftAnyons.Results.Fusion.RefinementStep

/-!
# The stage tower with its local observables

The site codes carry the refinement circuits of a finite spin tower to isometries of the neutral
rings. These make a stage tower whose comparison maps are the encodings of the net followed by the
site codes. The stage algebras embed in each other along the tower, and the lattice arc algebras are
its local observables. The passage from the steps to the tower is stated for any isometric codes,
and the module `static-stage-tower` uses it too.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter
open scoped InnerProductSpace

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
  have hP (k) : adjoint (c k ∘L T.T k) ∘L (c k ∘L T.T k) = T.P k :=
    (adjoint_comp_self_isometry_comp (hc k)).trans (T.adjoint_comp_T k)
  refine ⟨{ Λ := fun k ↦ c k ∘L T.T k
            norm_le_one := fun k ↦
              norm_isometry_comp_le_one (T.isStarProjection k) (T.adjoint_comp_T k) (hc k)
            tendsto_norm := fun ξ ↦ (T.tendsto_P ξ).norm.congr fun k ↦
              (norm_isometry_comp_apply (T.isStarProjection k) (T.adjoint_comp_T k) (hc k) ξ).symm
            comp_adjoint_comp_self := fun k ↦ ?_, proj_comp_proj_of_le := fun k l h ↦ ?_,
            V := V, summable_norm_sub := ?_ }, fun _ ↦ rfl, rfl⟩
  · rw [hP, comp_assoc,
      comp_eq_self_of_adjoint_comp_self (T.isStarProjection k) (T.adjoint_comp_T k)]
  · rw [hP, hP, comp_of_le_of_succ_comp T.isStarProjection T.P_succ_comp h]
  · refine T.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [hP]
    exact norm_comp_sub_comp_le_of_intertwine (hc (k + 1)) (hV k)

end CftAnyons

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The lattice vector tower for any isometric codes `c k` of the spin words in rings of `T.n k`
groups of `t k` sites, from the steps between neighbouring stages. The modules
`lattice-stage-tower` and `static-stage-tower` use it. -/
theorem exists_stageTower_of_steps (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (t : ℕ → ℕ) [∀ k, NeZero (t k)]
    (c : ∀ k, SpinWords (T.n k) (T.d k) →L[ℂ] NeutralRing C Y (T.n k * t k))
    (hc : ∀ k, adjoint (c k) ∘L c k = 1)
    (step : ∀ k, ∃ (V : NeutralRing C Y (T.n k * t k) →ₗᵢ[ℂ]
          NeutralRing C Y (T.n (k + 1) * t (k + 1)))
        (α : StageAlgebra C Y (T.n k * t k) →⋆ₐ[ℂ] StageAlgebra C Y (T.n (k + 1) * t (k + 1))),
      Function.Injective α ∧
      (∀ a, stageProjection Y _ (α a) ∘L V.toContinuousLinearMap =
        V.toContinuousLinearMap ∘L stageProjection Y _ a) ∧
      V.toContinuousLinearMap ∘L c k = c (k + 1) ∘L (T.circuit k).op ∧
      ∀ (r : ℕ) (j : ℤ), 0 < r →
        ∀ (hL : t (k + 1) * (2 * r + 2 * (T.depth * (T.width - 1))) < T.n (k + 1) * t (k + 1))
          (hold : t k * r + (T.n k * t k - t k * r) = T.n k * t k),
        ∀ a ∈ stageArc Y Y' hold (((t k : ℤ) * j : ℤ) : ZMod (T.n k * t k)),
          α a ∈ stageArc Y Y' (Nat.add_sub_of_le hL.le)
            (((t (k + 1) : ℤ) * (2 * j - ((T.depth * (T.width - 1) : ℕ) : ℤ)) : ℤ) :
              ZMod (T.n (k + 1) * t (k + 1)))) :
    ∃ (S : StageTower (fun k ↦ NeutralRing C Y (T.n k * t k)) H)
      (α : ∀ k, StageAlgebra C Y (T.n k * t k) →⋆ₐ[ℂ] StageAlgebra C Y (T.n (k + 1) * t (k + 1)))
      (hα : ∀ k, Function.Injective (α k))
      (hV : ∀ k a, stageProjection Y _ (α k a) ∘L (S.V k).toContinuousLinearMap =
        (S.V k).toContinuousLinearMap ∘L stageProjection Y _ a),
      (∀ k, S.Λ k = c k ∘L T.T k) ∧
      (∀ k, (S.V k).toContinuousLinearMap ∘L c k = c (k + 1) ∘L (T.circuit k).op) ∧
      ∃ L : (stageObservables S α hα hV).Local,
        ∀ k I, L.arc k I = latticeArc Y Y' (T.n k * t k) I := by
  choose V α hinj hπ hC hcollar using step
  obtain ⟨S, hΛ, rfl⟩ := T.exists_stageTower c hc V hC
  refine ⟨S, α, hinj, hπ, hΛ, hC, ⟨fun k I ↦ latticeArc Y Y' _ I,
    fun k I J h ↦ latticeArc_mono _ _ _ h, fun k I J h x hx y hy ↦ latticeArc_commute _ _ _ h hx hy,
    fun I J hIJ ↦ ?_⟩, fun _ _ ↦ rfl⟩
  obtain ⟨k₀, h⟩ := exists_latticeCollar Y Y' (n := T.n) (s := t) T.n_succ T.depth T.width α hcollar
    hIJ
  refine eventually_atTop.2 ⟨k₀, fun k hk l hkl a ha ↦ ?_⟩
  let O := stageObservables S α hinj hπ
  exact Nat.forall_mem_of_forall_seq (A := O.𝔄) (S := fun l ↦ latticeArc Y Y' (T.n l * t l) I)
    (T := fun l ↦ latticeArc Y Y' (T.n l * t l) J) (h k hk)
    (fun _ hl ↦ O.carry hl a) (by rw [O.carry_refl]; exact ha)
    (fun _ hl ↦ DFunLike.congr_fun (O.carry_succ hl) a) l hkl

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
  exact exists_stageTower_of_steps D.obj.1 D'.obj.1 T (fun k ↦ R k * m k) (fun k ↦ siteCode (b k))
    (fun k ↦ siteCode_isometry (hR0 k) (hb k)) fun k ↦
      stageStep D D' hD i hi (T.n_succ k) (t := R k * m k) (s := R (k + 1) * m (k + 1))
        (by linarith [hm k, mul_comm (R k) (m k), mul_comm (R (k + 1)) (m (k + 1))])
        (hR0 k) (hR0 (k + 1)) ((hR k).mul_left 2) (isUnitCopies_groupCopies (hR0 k) (hb k))
        (isUnitCopies_groupCopies (hR0 (k + 1)) (hb (k + 1))) (T.circuit k)

end CategoryTheory.Center
