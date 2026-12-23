/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.StaticSiteHamiltonianDraft
public import CftAnyons.Defs.BandApproximation
public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.StaticVacuumModel
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Carrier.RingDimensionBound
import CftAnyons.Results.Fusion.ClockGroupCode
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.StageAlgebra
import CftAnyons.Results.Fusion.StaticStageTower

/-! # DRAFT, not for main: the four interfaces fit

The assembly of `static-site-hamiltonian` from the other three modules. What is left as `sorry` is
arithmetic and the transport by the unitary regrouping. -/

@[expose] public section

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap
open NormedSpace (exp)
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]


/-- The numerical thresholds of the assembly, with the quantifiers in the order `κ, c, a` before
`R` and before `m`. -/
theorem exists_threshold (n : ℕ) (hn : 2 ≤ n) {ε T : ℝ} (hε : 0 < ε) (hT : 1 ≤ T) (a : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (c : ℕ) (R₁ : ℕ) :
    ∃ R₀ : ℕ, R₁ ≤ R₀ ∧ 3 ≤ R₀ ∧ ∀ R, R₀ ≤ R → 4 * κ ≤ (R : ℝ) ^ 4 ∧ 8 * n * κ ≤ (R : ℝ) ^ 3 ∧
      ∀ m : ℕ, 0 < m → (m : ℝ) ≤ a * (1 + Real.log (n * R : ℕ)) →
        (c : ℝ) ^ (n * (R * m) + 1) * Real.exp (-(T⁻¹ * (3 / 4 * (R : ℝ) ^ 30))) ≤ ε / 2 := by
  sorry

set_option maxHeartbeats 1600000 in
-- Draft only: one long skeleton. The real proof is split into lemmas.
example (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1]
    {n d : ℕ} [NeZero n] [NeZero d] (hn : 2 ≤ n) (K : SpinWords n d →L[ℂ] SpinWords n d)
    (hK : 0 ≤ K) (hK0 : ∃ ψ, ψ ≠ 0 ∧ K ψ = 0) {sh : SpinWords n d →L[ℂ] SpinWords n d}
    (hsh : IsBinShift (spinWordBasis n d) sh) (hKsh : sh ∘L K = K ∘L sh) {ε : ℝ} (hε : 0 < ε)
    (G T a : ℝ) (hT : 1 ≤ T) :
    ∃ (τ : ℝ) (R₀ : ℕ), 0 < τ ∧ ∀ (R m : ℕ) (_ : 0 < m) (_ : R₀ ≤ R)
      (_ : (m : ℝ) ≤ a * (1 + Real.log (n * R : ℕ))) (h : 2 ≤ n * R)
      (_ : NeZero (n * (R * m)))
      (b : ChainLetter (LinkLetter n d) (LinkLetter n d × LinkLetter n d) →
        (𝟙_ C ⟶ tensorPow D.obj.1 m)), IsUnitCopies b →
      ∃ S : StageAlgebra C D.obj.1 (n * (R * m)),
        IsStaticHamiltonian D.obj.1 D'.obj.1 h (Nat.mul_assoc _ _ _) b K τ S ∧
        0 ≤ ((stageEquiv D.obj.1 _ S : naturalFamilyAlgebra C D.obj.1 (n * (R * m))) :
          PunctureSum C D.obj.1 (n * (R * m)) →L[ℂ] PunctureSum C D.obj.1 (n * (R * m))) ∧
        (∃ ω : NeutralRing C D.obj.1 (n * (R * m)), ‖ω‖ = 1 ∧ stageProjection D.obj.1 _ S ω = 0) ∧
        (∃ (h2 : 2 * m + (n * (R * m) - 2 * m) = n * (R * m))
          (x : Fin (n * R) → StageAlgebra C D.obj.1 (n * (R * m))), S = ∑ i, x i ∧
          ∀ i, IsSelfAdjoint (x i) ∧ ‖x i‖ ≤ 2 * (R : ℝ) ^ 36 ∧
            x i ∈ stageArc D.obj.1 D'.obj.1 h2 ((i.val * m : ℕ) : ZMod (n * (R * m)))) ∧
        (∀ p : Puncture C, Commute
          (ringOp p.dual (ringRotation p.obj.obj D.obj.1 D'.obj.1 (n * (R * m))).toLinearMap ^
            (R * m))
          (block ((stageEquiv D.obj.1 _ S : naturalFamilyAlgebra C D.obj.1 (n * (R * m))) :
            PunctureSum C D.obj.1 _ →L[ℂ] _) p p)) ∧
        IsBandApproximation (stageProjection D.obj.1 _ S) K (staticCode b) ε ε G ∧
        ∀ t : ℝ, T⁻¹ ≤ t → t ≤ T → extendedTraceNorm
          (exp ((-t : ℂ) • stageProjection D.obj.1 _ S) -
            staticCode b ∘L exp ((-t : ℂ) • K) ∘L adjoint (staticCode b)) ≤
              ENNReal.ofReal ε := by
  obtain ⟨τ, P, Q, R₁, hτ, hPQ, hring, hR₁⟩ :=
    exists_spinBand_chainHamiltonian.{v} hn K hK hK0 hsh hKsh hε G T hT
  obtain ⟨κ, hκ0, hκ⟩ := exists_norm_chainMatrix_le P Q
  obtain ⟨c', hc'⟩ := exists_finrank_hom_tensorPow_le (𝟙_ C) D.obj.1
  obtain ⟨R₀, hR₀1, hR₀3, hR₀⟩ := exists_threshold n hn hε hT a hκ0 c' R₁
  refine ⟨τ, R₀, hτ, fun R m hm hR hma h hM b hb ↦ ?_⟩
  have : NeZero (n * R) := ⟨by omega⟩
  obtain ⟨h4κ, h8κ, hdim⟩ := hR₀ R hR
  obtain ⟨e, hL, hLφ, hband⟩ := hR₁ R (hR₀1.trans hR) inferInstance
  have hκR i := hκ R i (by omega)
  have he := abs_le_of_ground_chainHamiltonian (by omega) P Q hκR hL hLφ
  set c : ℝ := e / (n * R : ℕ) with hc
  have hce : (((n * R : ℕ) * c : ℝ) : ℂ) = (e : ℂ) := by
    sorry
  have hc2 : |c| ≤ 2 * κ * (R : ℝ) ^ 32 := by sorry
  have hcb : (n * R : ℕ) * (2 * κ * (R : ℝ) ^ 32 + |c|) ≤ (R : ℝ) ^ 36 / 2 := by sorry
  have hxn : (R : ℝ) ^ 36 + 2 * κ * (R : ℝ) ^ 32 + |c| ≤ 2 * (R : ℝ) ^ 36 := by sorry
  have h3 : 3 ≤ n * R := by sorry
  have h2 : 2 * m + (n * (R * m) - 2 * m) = n * (R * m) := by sorry
  let _ := tensorPowExactPairing D.obj.1 D'.obj.1 m
  have _ : IsStandard (tensorPow D.obj.1 m) (dualPow D'.obj.1 m) :=
    isStandard_tensorPowExactPairing D.obj.1 D'.obj.1 m
  obtain ⟨x, hx, hS⟩ := exists_staticTerms D.obj.1 D'.obj.1 h h3 hm (Nat.mul_assoc _ _ _) h2 hb
    hPQ c hκR
  have hL' : 0 ≤ chainHamiltonian n R P Q - (((n * R : ℕ) * c : ℝ) : ℂ) • 1 := by rwa [hce]
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have _ : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  obtain ⟨W, hW, hWH, hWx⟩ := exists_wordIsometry_chain (n := n) (R := R) (tensorPow D.obj.1 m)
    (dualPow D'.obj.1 m) hb h
  let Ω := siteRegroup (𝟙_ (Center C)) (𝟙_ C) D.obj.1 m (n * R) (Nat.mul_assoc n R m)
  have hΩ : ∀ y, ‖Ω y‖ = ‖y‖ := by sorry
  let W' : ChainWords (n * R) (LinkLetter n d) (LinkLetter n d × LinkLetter n d) →ₗᵢ[ℂ]
      NeutralRing C D.obj.1 (n * (R * m)) :=
    ⟨(Ω ∘L W.toContinuousLinearMap).toLinearMap, fun y ↦ (hΩ _).trans (W.norm_map y)⟩
  have hcode : W'.toContinuousLinearMap ∘L chainInsert n R _ _ ∘L linkRingInsert n d =
      staticCode b := siteRegroup_comp_chainInsert b W.toContinuousLinearMap hW
  have hH : stageProjection D.obj.1 _ (∑ i, x i) ∘L W'.toContinuousLinearMap =
      W'.toContinuousLinearMap ∘L (chainHamiltonian n R P Q - (e : ℂ) • 1) := by
    have h1 := hS Puncture.unit
    have h2 := hWH P Q c
    rw [hce] at h2
    rw [stageProjection_apply]
    refine ContinuousLinearMap.ext fun φ ↦ ?_
    exact (DFunLike.congr_fun h1 (W φ)).trans (congrArg Ω (DFunLike.congr_fun h2 φ))
  have hpos : 0 ≤ stageProjection D.obj.1 _ (∑ i, x i) := by sorry
  have hoff : ∀ y ∈ (LinearMap.range W'.toLinearMap)ᗮ, 3 / 4 * (R : ℝ) ^ 30 * ‖y‖ ^ 2 ≤
      (⟪y, stageProjection D.obj.1 _ (∑ i, x i) y⟫_ℂ).re := by
    have := fun y hy ↦ staticHamiltonian_ge_of_orthogonal (𝟙_ (Center C))
      (isUnitary C).prop_unit (𝟙_ C) (tensorPow D.obj.1 m) (dualPow D'.obj.1 m) hb h P Q c hκR hcb y
      (hWx y hy)
    sorry
  obtain ⟨hB, hheat⟩ := hband _ W' hpos hH hoff
  rw [hcode] at hB
  simp only [hcode] at hheat
  refine ⟨∑ i, x i, ⟨P, Q, c, hPQ, hring, hS⟩, nonneg_of_blocks _ fun p ↦ ?_, ?_,
    ⟨h2, x, rfl, fun i ↦ ⟨(hx i).1, (hx i).2.1.trans hxn, (hx i).2.2⟩⟩,
    fun p ↦ commute_rotation_of_static D.obj.1 D'.obj.1 h (Nat.mul_assoc _ _ _) p (hS p), hB,
    fun t ht ht' ↦ (hheat t ht ht').trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have := staticHamiltonian_nonneg p.obj.obj p.obj.property p.dual (tensorPow D.obj.1 m)
      (dualPow D'.obj.1 m) hb h hPQ hκR hcb hL'
    sorry
  · obtain ⟨φ, hφ, hLφ⟩ := hLφ
    have := DFunLike.congr_fun hH φ
    sorry
  · have h1 := hc' (n * (R * m))
    have h2 := hdim m hm hma
    sorry

end CategoryTheory.Center
