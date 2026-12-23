/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.LatticeArc
public import CftAnyons.Defs.LocalTower
public import CftAnyons.Defs.ProperArc
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.StageComparison
public import CftAnyons.Defs.StageObservables
public import CftAnyons.Defs.UnitSite
import CftAnyons.ForMathlib.PartialIsometryCode
import CftAnyons.Results.Fusion.ClockGroupCode
import CftAnyons.Results.Fusion.LatticeArcs
import CftAnyons.Results.Fusion.RingOfBlocks
import CftAnyons.Results.Fusion.SiteSpinLift

/-!
# Lattice representatives of the local observables

A finite spin tower approximates every local observable of the net by spin operators on a run of
bins. The lifts of these operators to the rings of sites lie in the lattice arc algebras, have at
most the norm of the observable and converge to it on the comparison maps, as do their adjoints.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The cell arc of a run of whole groups on the ring of sites is that of the run of bins. -/
private theorem cellArc_groups {n s r : ℕ} [NeZero n] [NeZero (n * s)] (j : ℤ)
    (hr : 0 < r) (hrn : r < n) (h0 : 0 < s * r) (h1 : s * r < n * s) :
    cellArc (n * s) (s * r) (((s : ℤ) * j : ℤ) : ZMod (n * s)) h0 h1 =
      cellArc n r (j : ZMod n) hr hrn := by
  have key (a : ℕ) (i : ZMod (n * s)) (ha : a = r * s) (hi : i = ((j * s : ℤ) : ZMod (n * s)))
      (h0 : 0 < a) (h1 : a < n * s) :
      cellArc (n * s) a i h0 h1 = cellArc n r (j : ZMod n) hr hrn := by
    subst ha hi
    exact cellArc_mul j hr hrn h0 h1
  exact key _ _ (Nat.mul_comm _ _) (by rw [mul_comm (s : ℤ) j]) h0 h1

/-- Local representatives for any isometric codes with lifts: if every spin operator on a run of
bins lifts through the codes to the algebra of the run without increasing the norm, as does its
adjoint, the lifts of the tower represent the local observables of the net, with the bound `‖a‖`.
Auxiliary to `module: lattice-representatives.represents`. -/
theorem represents_latticeArc_of_lift (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    {t : ℕ → ℕ} [∀ k, NeZero (t k)]
    {c : ∀ k, SpinWords (T.n k) (T.d k) →L[ℂ] NeutralRing C Y (T.n k * t k)}
    (hc : ∀ k, adjoint (c k) ∘L c k = 1)
    (hlift : ∀ k {r l : ℕ} (_ : r < T.n k) (h : t k * r + l = T.n k * t k) (j : ZMod (T.n k))
      (O : SpinWords (T.n k) (T.d k) →L[ℂ] SpinWords (T.n k) (T.d k)),
      IsBinSupportedOn (spinWordBasis (T.n k) (T.d k))
        (cyclicArc (T.n k) r j : Set (ZMod (T.n k))) O →
      ∃ x ∈ stageArc Y Y' h (((t k : ℤ) * (j.val : ℤ) : ℤ) : ZMod (T.n k * t k)), ‖x‖ ≤ ‖O‖ ∧
        stageProjection Y _ x ∘L c k = c k ∘L O ∧
        stageProjection Y _ (star x) ∘L c k = c k ∘L adjoint O)
    (S : StageTower (fun k ↦ NeutralRing C Y (T.n k * t k)) H)
    (α : ∀ k, StageAlgebra C Y (T.n k * t k) →⋆ₐ[ℂ] StageAlgebra C Y (T.n (k + 1) * t (k + 1)))
    (hα : ∀ k, Function.Injective (α k))
    (hV : ∀ k a, stageProjection Y _ (α k a) ∘L (S.V k).toContinuousLinearMap =
      (S.V k).toContinuousLinearMap ∘L stageProjection Y _ a)
    (hΛ : ∀ k, S.Λ k = c k ∘L T.T k) (L : (stageObservables S α hα hV).Local)
    (hL : ∀ k I, L.arc k I = latticeArc Y Y' (T.n k * t k) I) : L.Represents A := by
  classical
  intro I₀ I hI a ha
  let φ (k : ℕ) := T.lift I₀ I hI ⟨a, ha⟩ k
  let good (k : ℕ) (x : StageAlgebra C Y (T.n k * (t k))) : Prop :=
    x ∈ latticeArc Y Y' (T.n k * (t k)) I ∧ ‖x‖ ≤ ‖a‖ ∧
      stageProjection Y _ x ∘L c k = c k ∘L φ k ∧
      stageProjection Y _ (star x) ∘L c k = c k ∘L adjoint (φ k)
  have hgood : ∀ᶠ k in atTop, ∃ x, good k x := by
    filter_upwards [T.eventually_isBinSupportedOn I₀ I hI ⟨a, ha⟩] with k hk
    obtain ⟨j, r, hr, hrn, hJ, hO⟩ := hk
    have hs : 0 < t k := NeZero.pos _
    have hj : ((j.val : ℤ) : ZMod (T.n k)) = j := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h1 : t k * r < T.n k * (t k) := by
      rw [mul_comm (T.n k)]; exact Nat.mul_lt_mul_of_pos_left hrn hs
    obtain ⟨x, hx, hn, h⟩ := hlift k hrn (Nat.add_sub_of_le h1.le) j (φ k) hO
    refine ⟨x, ?_, hn.trans (T.norm_lift_le I₀ I hI ⟨a, ha⟩ k), h⟩
    refine stageArc_le_latticeArc Y Y' _ _ (Nat.mul_pos hs hr) h1 ?_ hx
    rw [cellArc_groups _ hr hrn, hj]
    exact subset_closure.trans hJ
  let x (k : ℕ) : StageAlgebra C Y (T.n k * (t k)) :=
    if h : ∃ x, good k x then h.choose else 0
  have hx : ∀ᶠ k in atTop, good k (x k) := by
    filter_upwards [hgood] with k hk
    have : x k = hk.choose := dite_eq_left hk
    rw [this]
    exact hk.choose_spec
  have key (k : ℕ)
      (y : NeutralRing C Y (T.n k * (t k)) →L[ℂ] NeutralRing C Y (T.n k * (t k)))
      (O : SpinWords (T.n k) (T.d k) →L[ℂ] SpinWords (T.n k) (T.d k)) (a' : H →L[ℂ] H) (ξ : H)
      (h : y ∘L c k = c k ∘L O) :
      ‖y (S.Λ k ξ) - S.Λ k (a' ξ)‖ = ‖O (T.T k ξ) - T.T k (a' ξ)‖ := by
    rw [hΛ]
    exact norm_sub_eq_of_intertwine (hc k) h a' ξ
  refine ⟨x, ‖a‖, ?_, fun k ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · filter_upwards [hx] with k hk
    rw [hL]
    exact hk.1
  · by_cases h : ∃ x, good k x
    · have : x k = h.choose := dite_eq_left h
      rw [this]
      exact h.choose_spec.2.1
    · have : x k = 0 := dite_eq_right h
      rw [this]
      exact norm_zero.trans_le (norm_nonneg a)
  · refine (T.tendsto_lift I₀ I hI ⟨a, ha⟩ ξ).congr' ?_
    filter_upwards [hx] with k hk
    exact (key k _ (φ k) a ξ hk.2.2.1).symm
  · refine (T.tendsto_lift I₀ I hI (star ⟨a, ha⟩) ξ).congr' ?_
    filter_upwards [hx] with k hk
    have h := hk.2.2.2
    rw [show adjoint (φ k) = T.lift I₀ I hI (star ⟨a, ha⟩) k from
      T.adjoint_lift I₀ I hI ⟨a, ha⟩ k] at h
    exact (key k _ _ (adjoint a) ξ h).symm

/-- Local representatives: the site lifts of the spin lifts of the tower represent the local
observables of the net, for the operator and its adjoint, with the bound `‖a‖`.
`module: lattice-representatives.represents` -/
theorem represents_latticeArc (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    {R m : ℕ → ℕ} [∀ k, NeZero (R k)] [∀ k, NeZero (m k)]
    {b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y (m k))}
    (hb : ∀ k, IsUnitCopies (b k))
    (S : StageTower (fun k ↦ NeutralRing C Y (T.n k * (R k * m k))) H)
    (α : ∀ k, StageAlgebra C Y (T.n k * (R k * m k)) →⋆ₐ[ℂ]
      StageAlgebra C Y (T.n (k + 1) * (R (k + 1) * m (k + 1)))) (hα : ∀ k, Function.Injective (α k))
    (hV : ∀ k a, stageProjection Y _ (α k a) ∘L (S.V k).toContinuousLinearMap =
      (S.V k).toContinuousLinearMap ∘L stageProjection Y _ a)
    (hΛ : ∀ k, S.Λ k = siteCode (b k) ∘L T.T k) (L : (stageObservables S α hα hV).Local)
    (hL : ∀ k I, L.arc k I = latticeArc Y Y' (T.n k * (R k * m k)) I) : L.Represents A := by
  refine represents_latticeArc_of_lift Y Y' T (t := fun k ↦ R k * m k)
    (fun k ↦ siteCode_isometry (NeZero.pos (R k)) (hb k)) (fun k r l hr h j O hO ↦ ?_)
    S α hα hV hΛ L hL
  refine exists_siteLift Y Y' (NeZero.pos (R k)) (hb k) hr h (j.val : ℤ) O ?_
  rwa [show ((j.val : ℤ) : ZMod (T.n k)) = j by rw [Int.cast_natCast, ZMod.natCast_zmod_val]]

end CategoryTheory.Center
