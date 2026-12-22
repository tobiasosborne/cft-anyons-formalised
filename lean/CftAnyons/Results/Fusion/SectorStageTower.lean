/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.ChargedGroupCode
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.LatticeArc
public import CftAnyons.Defs.LocalTower
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.ProperArc
public import CftAnyons.Defs.PunctureProjection
public import CftAnyons.Defs.SectorSpins
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.StageComparison
public import CftAnyons.Defs.TwistMatching
import CftAnyons.ForMathlib.PartialIsometryCode
import CftAnyons.ForMathlib.SequenceFromIndex
import CftAnyons.Results.Fusion.ChargedGateLift
import CftAnyons.Results.Fusion.ChargedGroupCode
import CftAnyons.Results.Fusion.ChargedRefinementStep
import CftAnyons.Results.Fusion.LatticeArcs
import CftAnyons.Results.Fusion.LatticeCollars
import CftAnyons.Results.Fusion.RingOfBlocks

/-!
# The stage towers of a finite list of sectors

Module `sector-stage-tower`. The refinement circuits of a finite spin tower lift to one sequence of
stage algebras with injective connecting maps. For every sector of a finite list, with finite spins
on the same circuits and a puncture that matches its spin, the ring spaces at that puncture form a
stage tower on which these algebras act. The lattice arc algebras are its local observables, and one
sequence of lattice elements represents a local observable of the net in all the sectors at once.

## Main results

* `CategoryTheory.Center.exists_sectorStageTower`: the stage towers and their local observables.
* `CategoryTheory.Center.exists_sectorRepresentatives`: the common lattice representatives.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter
open scoped Topology

namespace CftAnyons

variable {H K₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]

/-- Isometries `c k` of the spin spaces into Hilbert spaces `K k` that carry the refinement
circuits to isometries `V k` make a stage tower with the comparison maps `c k ∘L T.T k`. -/
private theorem SectorSpins.exists_stageTower {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
    {π : ProperArc → (H →L[ℂ] H) → (K₀ →L[ℂ] K₀)} {U : ℝ → unitary (K₀ →L[ℂ] K₀)}
    {X : K₀ →L[ℂ] K₀} {spin : ℝ} (T : SectorSpins F π U X spin) {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)] [∀ k, CompleteSpace (K k)]
    (c : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] K k) (hc : ∀ k, adjoint (c k) ∘L c k = 1)
    (V : ∀ k, K k →ₗᵢ[ℂ] K (k + 1))
    (hV : ∀ k, (V k).toContinuousLinearMap ∘L c k = c (k + 1) ∘L (F.circuit k).op) :
    ∃ S : StageTower K K₀, (∀ k, S.Λ k = c k ∘L T.T k) ∧ S.V = V := by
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
    exact norm_comp_sub_comp_le (hc (k + 1)) (hV k)

end CftAnyons

namespace CategoryTheory.Center

/-- The cell arc of a run of whole groups on the ring of sites is that of the run of bins. -/
private theorem cellArc_groups {n s r : ℕ} [NeZero n] [NeZero (n * s)] (j : ℤ)
    (hr : 0 < r) (hrn : r < n) (h0 : 0 < s * r) (h1 : s * r < n * s) :
    cellArc (n * s) (s * r) (((s : ℤ) * j : ℤ) : ZMod (n * s)) h0 h1 =
      cellArc n r (j : ZMod n) hr hrn := by
  simp only [mul_comm s r, mul_comm (s : ℤ) j]
  exact cellArc_mul j hr hrn _ _

/-- The lattice arc algebras are local observables of a stage tower on which the stage algebras act
by any representations, if the connecting maps carry the arcs of groups to their collars. -/
private theorem exists_latticeLocal {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n s : ℕ → ℕ} [∀ k, NeZero (n k)]
    [∀ k, NeZero (s k)] (hn : ∀ k, n (k + 1) = 2 * n k) (depth width : ℕ) {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)] [∀ k, CompleteSpace (K k)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StageTower K H)
    (α : ∀ k, StageAlgebra C Y (n k * s k) →⋆ₐ[ℂ] StageAlgebra C Y (n (k + 1) * s (k + 1)))
    (hα : ∀ k, Function.Injective (α k))
    (π : ∀ k, StageAlgebra C Y (n k * s k) →⋆ₐ[ℂ] (K k →L[ℂ] K k))
    (hV : ∀ k a, π (k + 1) (α k a) ∘L (S.V k).toContinuousLinearMap =
      (S.V k).toContinuousLinearMap ∘L π k a)
    (hcollar : ∀ (i k : ℕ) (j : ℤ), 0 < k →
      ∀ (hL : s (i + 1) * (2 * k + 2 * (depth * (width - 1))) < n (i + 1) * s (i + 1))
        (hold : s i * k + (n i * s i - s i * k) = n i * s i),
      ∀ a ∈ stageArc Y Y' hold (((s i : ℤ) * j : ℤ) : ZMod (n i * s i)),
        α i a ∈ stageArc Y Y' (Nat.add_sub_of_le hL.le)
          (((s (i + 1) : ℤ) * (2 * j - ((depth * (width - 1) : ℕ) : ℤ)) : ℤ) :
            ZMod (n (i + 1) * s (i + 1)))) :
    ∃ L : StageTower.Observables.Local (T := S)
        { 𝔄 := fun k ↦ StageAlgebra C Y (n k * s k), α := α, injective_α := hα, π := π,
          π_α_comp_V := hV },
      ∀ k I, L.arc k I = latticeArc Y Y' (n k * s k) I := by
  refine ⟨⟨fun k I ↦ latticeArc Y Y' _ I, fun k I J h ↦ latticeArc_mono _ _ _ h,
    fun k I J h x hx y hy ↦ latticeArc_commute _ _ _ h hx hy, fun I J hIJ ↦ ?_⟩, fun _ _ ↦ rfl⟩
  obtain ⟨k₀, h⟩ := exists_latticeCollar Y Y' hn depth width α hcollar hIJ
  refine eventually_atTop.2 ⟨k₀, fun k hk l hkl a ha ↦ ?_⟩
  let O : S.Observables :=
    { 𝔄 := fun k ↦ StageAlgebra C Y (n k * s k), α := α, injective_α := hα, π := π,
      π_α_comp_V := hV }
  exact Nat.forall_mem_of_forall_seq (A := O.𝔄) (S := fun l ↦ latticeArc Y Y' (n l * s l) I)
    (T := fun l ↦ latticeArc Y Y' (n l * s l) J) (h k hk) (fun _ hl ↦ O.carry hl a)
    (by rw [O.carry_refl]; exact ha) (fun _ hl ↦ DFunLike.congr_fun (O.carry_succ hl) a) l hkl

/-- The towers from one step for every stage, with the data of the step common to the sectors. -/
private theorem exists_sectorStageTower_of_steps {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Finite ι] {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} (F : FiniteSpinTower A Rot X₀)
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ} (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
    {ζ : ι → Puncture C} (hζ : IsTwistMatching ζ spin)
    (R m : ℕ → ℕ) [∀ k, NeZero (R k)] [∀ k, NeZero (m k)]
    (e : ∀ k, ∀ x : Option (Fin (F.d k)) × Option ι,
      markObj (fun s ↦ (ζ s).obj.obj.1) x.2 ⟶ tensorPow Y (m k))
    (he : ∀ k, IsObjectCopies (e k))
    (hstep : ∀ k, ∃ (E : tensorPow Y (F.n k * (R k * m k)) ⟶
          tensorPow Y (F.n (k + 1) * (R (k + 1) * m (k + 1))))
        (G : unitary (StageAlgebra C Y (F.n (k + 1) * (R (k + 1) * m (k + 1)))))
        (α : StageAlgebra C Y (F.n k * (R k * m k)) →⋆ₐ[ℂ]
          StageAlgebra C Y (F.n (k + 1) * (R (k + 1) * m (k + 1)))),
      Function.Injective α ∧
      (∀ s, ∃ V : RingSpace (ζ s).obj.obj (ζ s).dual Y (F.n k * (R k * m k)) →ₗᵢ[ℂ]
          RingSpace (ζ s).obj.obj (ζ s).dual Y (F.n (k + 1) * (R (k + 1) * m (k + 1))),
        V.toContinuousLinearMap = stagePunctureProjection (ζ s) Y _
            (G : StageAlgebra C Y (F.n (k + 1) * (R (k + 1) * m (k + 1)))) ∘L
          ringPostcomp (ζ s).obj.obj (ζ s).dual E ∧
        (∀ a, stagePunctureProjection (ζ s) Y _ (α a) ∘L V.toContinuousLinearMap =
          V.toContinuousLinearMap ∘L stagePunctureProjection (ζ s) Y _ a) ∧
        V.toContinuousLinearMap ∘L chargedSiteCode ζ spin (R := R k) (e k) s =
          chargedSiteCode ζ spin (R := R (k + 1)) (e (k + 1)) s ∘L (F.circuit k).op) ∧
      ∀ (l : ℕ) (j : ℤ), 0 < l →
        ∀ (hL : R (k + 1) * m (k + 1) * (2 * l + 2 * (F.depth * (F.width - 1))) <
            F.n (k + 1) * (R (k + 1) * m (k + 1)))
          (hold : R k * m k * l + (F.n k * (R k * m k) - R k * m k * l) = F.n k * (R k * m k)),
        ∀ a ∈ stageArc Y Y' hold (((R k * m k : ℕ) : ℤ) * j : ℤ),
          α a ∈ stageArc Y Y' (Nat.add_sub_of_le hL.le)
            (((R (k + 1) * m (k + 1) : ℕ) : ℤ) *
              (2 * j - ((F.depth * (F.width - 1) : ℕ) : ℤ)) : ℤ)) :
    ∃ (S : ∀ s, StageTower (fun k ↦
        RingSpace (ζ s).obj.obj (ζ s).dual Y (F.n k * (R k * m k))) (K s))
      (α : ∀ k, StageAlgebra C Y (F.n k * (R k * m k)) →⋆ₐ[ℂ]
        StageAlgebra C Y (F.n (k + 1) * (R (k + 1) * m (k + 1))))
      (hα : ∀ k, Function.Injective (α k))
      (hV : ∀ s k a, stagePunctureProjection (ζ s) Y _ (α k a) ∘L
          ((S s).V k).toContinuousLinearMap =
        ((S s).V k).toContinuousLinearMap ∘L stagePunctureProjection (ζ s) Y _ a),
      (∀ s k, (S s).Λ k = chargedSiteCode ζ spin (R := R k) (e k) s ∘L (T s).T k) ∧
      (∀ s k, ((S s).V k).toContinuousLinearMap ∘L chargedSiteCode ζ spin (R := R k) (e k) s =
        chargedSiteCode ζ spin (R := R (k + 1)) (e (k + 1)) s ∘L (F.circuit k).op) ∧
      (∀ k, ∃ (E : tensorPow Y (F.n k * (R k * m k)) ⟶
            tensorPow Y (F.n (k + 1) * (R (k + 1) * m (k + 1))))
          (G : unitary (StageAlgebra C Y (F.n (k + 1) * (R (k + 1) * m (k + 1))))), ∀ s,
        ((S s).V k).toContinuousLinearMap = stagePunctureProjection (ζ s) Y _
            (G : StageAlgebra C Y (F.n (k + 1) * (R (k + 1) * m (k + 1)))) ∘L
          ringPostcomp (ζ s).obj.obj (ζ s).dual E) ∧
      ∃ L : ∀ s, StageTower.Observables.Local (T := S s)
          { 𝔄 := fun k ↦ StageAlgebra C Y (F.n k * (R k * m k)), α := α, injective_α := hα,
            π := fun _ ↦ stagePunctureProjection (ζ s) Y _, π_α_comp_V := hV s },
        ∀ s k I, (L s).arc k I = latticeArc Y Y' (F.n k * (R k * m k)) I := by
  choose E G α hinj hV hcollar using hstep
  choose V hVG hVa hVc using hV
  have hS (s) := (T s).exists_stageTower (fun k ↦ chargedSiteCode ζ spin (R := R k) (e k) s)
    (fun k ↦ chargedSiteCode_isometry hζ (he k) (NeZero.pos (R k)) s) (fun k ↦ V k s)
    fun k ↦ hVc k s
  choose S hΛ hSV using hS
  have hSV' (s k) : (S s).V k = V k s := congrFun (hSV s) k
  have hSa (s k a) : stagePunctureProjection (ζ s) Y _ (α k a) ∘L
        ((S s).V k).toContinuousLinearMap =
      ((S s).V k).toContinuousLinearMap ∘L stagePunctureProjection (ζ s) Y _ a := by
    rw [hSV']; exact hVa k s a
  have hL (s) := exists_latticeLocal Y Y' (n := F.n) (s := fun k ↦ R k * m k) F.n_succ F.depth
    F.width (S s) α hinj (fun _ ↦ stagePunctureProjection (ζ s) Y _) (hSa s) hcollar
  choose L hL using hL
  exact ⟨S, α, hinj, hSa, hΛ, fun s k ↦ by rw [hSV']; exact hVc k s,
    fun k ↦ ⟨E k, G k, fun s ↦ by rw [hSV']; exact hVG k s⟩, L, hL⟩

/-- One sequence of lattice elements represents a local observable of the net in all the sectors of
the list, for the operator and its adjoint, with the bound `‖a‖`.
`module: sector-stage-tower.representatives` -/
theorem exists_sectorRepresentatives {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Finite ι] {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} (F : FiniteSpinTower A Rot X₀)
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ} (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
    {ζ : ι → Puncture C} (hζ : IsTwistMatching ζ spin)
    {R m : ℕ → ℕ} [∀ k, NeZero (R k)] [∀ k, NeZero (m k)]
    {e : ∀ k, ∀ x : Option (Fin (F.d k)) × Option ι,
      markObj (fun s ↦ (ζ s).obj.obj.1) x.2 ⟶ tensorPow Y (m k)}
    (he : ∀ k, IsObjectCopies (e k)) {I₀ I : ProperArc} (hI : I₀.CompactlyInside I)
    {a : H →L[ℂ] H} (ha : a ∈ A.algebras I₀) :
    ∃ x : ∀ k, StageAlgebra C Y (F.n k * (R k * m k)),
      (∀ᶠ k in atTop, x k ∈ latticeArc Y Y' (F.n k * (R k * m k)) I) ∧ (∀ k, ‖x k‖ ≤ ‖a‖) ∧
      ∀ s (ξ : K s), let Λ k := chargedSiteCode ζ spin (R := R k) (e k) s ∘L (T s).T k
        Tendsto (fun k ↦ ‖stagePunctureProjection (ζ s) Y _ (x k) (Λ k ξ) - Λ k (π s I₀ a ξ)‖) atTop
          (𝓝 0) ∧
        Tendsto (fun k ↦ ‖stagePunctureProjection (ζ s) Y _ (star (x k)) (Λ k ξ) -
          Λ k (π s I₀ (adjoint a) ξ)‖) atTop (𝓝 0) := by
  classical
  have hR0 (k) : 0 < R k := NeZero.pos (R k)
  let φ (k : ℕ) := F.lift I₀ I hI ⟨a, ha⟩ k
  let good (k : ℕ) (x : StageAlgebra C Y (F.n k * (R k * m k))) : Prop :=
    x ∈ latticeArc Y Y' (F.n k * (R k * m k)) I ∧ ‖x‖ ≤ ‖a‖ ∧
      ∀ s, stagePunctureProjection (ζ s) Y _ x ∘L chargedSiteCode ζ spin (R := R k) (e k) s =
          chargedSiteCode ζ spin (R := R k) (e k) s ∘L φ k ∧
        stagePunctureProjection (ζ s) Y _ (star x) ∘L chargedSiteCode ζ spin (R := R k) (e k) s =
          chargedSiteCode ζ spin (R := R k) (e k) s ∘L adjoint (φ k)
  have hgood : ∀ᶠ k in atTop, ∃ x, good k x := by
    filter_upwards [F.eventually_isBinSupportedOn I₀ I hI ⟨a, ha⟩] with k hk
    obtain ⟨j, r, hr, hrn, hJ, hO⟩ := hk
    have hs : 0 < R k * m k := NeZero.pos _
    have hj : ((j.val : ℤ) : ZMod (F.n k)) = j := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h1 : R k * m k * r < F.n k * (R k * m k) := by
      rw [mul_comm (F.n k)]; exact Nat.mul_lt_mul_of_pos_left hrn hs
    obtain ⟨x, hx, hn, h⟩ := exists_chargedSiteLift Y Y' spin (hR0 k) (he k) hrn
      (Nat.add_sub_of_le h1.le) (j.val : ℤ) (φ k) (by rw [hj]; exact hO)
    refine ⟨x, ?_, hn.trans (F.norm_lift_le I₀ I hI ⟨a, ha⟩ k), h⟩
    refine stageArc_le_latticeArc Y Y' _ _ (Nat.mul_pos hs hr) h1 ?_ hx
    rw [cellArc_groups _ hr hrn, hj]
    exact subset_closure.trans hJ
  -- one choice for all sectors, and `0` at the finitely many other stages
  have hex (k) : ∃ x : StageAlgebra C Y (F.n k * (R k * m k)),
      ‖x‖ ≤ ‖a‖ ∧ ((∃ x, good k x) → good k x) := by
    by_cases h : ∃ x, good k x
    · exact ⟨h.choose, h.choose_spec.2.1, fun _ ↦ h.choose_spec⟩
    · exact ⟨0, norm_zero.trans_le (norm_nonneg a), fun h' ↦ (h h').elim⟩
  choose x hxn hx using hex
  have hxg : ∀ᶠ k in atTop, good k (x k) := hgood.mono fun k ↦ hx k
  refine ⟨x, hxg.mono fun k hk ↦ hk.1, hxn, fun s ξ ↦ ⟨?_, ?_⟩⟩
  · refine ((T s).tendsto_lift I₀ I hI ⟨a, ha⟩ ξ).congr' ?_
    filter_upwards [hxg] with k hk
    exact (norm_sub_eq_of_intertwine (chargedSiteCode_isometry hζ (he k) (hR0 k) s)
      (hk.2.2 s).1 (π s I₀ a) ξ).symm
  · refine ((T s).tendsto_lift I₀ I hI (star ⟨a, ha⟩) ξ).congr' ?_
    filter_upwards [hxg] with k hk
    rw [← F.adjoint_lift I₀ I hI ⟨a, ha⟩ k]
    exact (norm_sub_eq_of_intertwine (chargedSiteCode_isometry hζ (he k) (hR0 k) s)
      (hk.2.2 s).2 (π s I₀ (adjoint a)) ξ).symm

end CategoryTheory.Center
