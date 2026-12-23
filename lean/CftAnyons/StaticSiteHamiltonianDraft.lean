/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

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

/-! # DRAFT, not for main: the split of the static Hamiltonian on the neutral rings

Signatures of the modules `static-ring-code`, `static-ring-local`, `static-spin-band` and
`static-site-hamiltonian`. -/

@[expose] public section

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap
open NormedSpace (exp)
open scoped DaggerCategory InnerProductSpace

/-! ### static-spin-band -/

namespace CftAnyons

/-- `module: static-spin-band.matrices` -/
theorem exists_norm_chainMatrix_le {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S]
    [DecidableEq S] (P Q : S → Matrix X X ℂ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ R i : ℕ, 1 ≤ R →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ := by
  sorry

/-- `module: static-spin-band.ground` -/
theorem abs_le_of_ground_chainHamiltonian {n R : ℕ} [NeZero n] [NeZero (n * R)] (hR : 2 ≤ R)
    {X S : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S] [DecidableEq S]
    (P Q : S → Matrix X X ℂ) {κ : ℝ}
    (hκ : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ) {e : ℝ}
    (he : 0 ≤ chainHamiltonian n R P Q - (e : ℂ) • 1)
    (he0 : ∃ φ, φ ≠ 0 ∧ (chainHamiltonian n R P Q - (e : ℂ) • 1) φ = 0) :
    |e| ≤ (n * R : ℕ) * (2 * κ * (R : ℝ) ^ 32) := by
  sorry

/-- `module: static-spin-band.main` -/
theorem exists_spinBand_chainHamiltonian {n d : ℕ} [NeZero n] [NeZero d] (hn : 2 ≤ n)
    (K : SpinWords n d →L[ℂ] SpinWords n d) (hK : 0 ≤ K) (hK0 : ∃ ψ, ψ ≠ 0 ∧ K ψ = 0)
    {sh : SpinWords n d →L[ℂ] SpinWords n d} (hsh : IsBinShift (spinWordBasis n d) sh)
    (hKsh : sh ∘L K = K ∘L sh) {ε : ℝ} (hε : 0 < ε) (G T : ℝ) (hT : 1 ≤ T) :
    ∃ (τ : ℝ) (P Q : LinkLetter n d × LinkLetter n d →
        Matrix (LinkLetter n d) (LinkLetter n d) ℂ) (R₀ : ℕ), 0 < τ ∧
      (∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) ∧ pairEnergy n P Q = linkRing K τ ∧
      ∀ R, R₀ ≤ R → ∀ _ : NeZero (n * R), ∃ e : ℝ,
        let L := chainHamiltonian n R P Q - (e : ℂ) • 1
        0 ≤ L ∧ (∃ φ, φ ≠ 0 ∧ L φ = 0) ∧
        ∀ {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
          [CompleteSpace F] (H : F →L[ℂ] F)
          (W : ChainWords (n * R) (LinkLetter n d) (LinkLetter n d × LinkLetter n d) →ₗᵢ[ℂ] F),
          0 ≤ H → H ∘L W.toContinuousLinearMap = W.toContinuousLinearMap ∘L L →
          (∀ y ∈ (LinearMap.range W.toLinearMap)ᗮ,
            3 / 4 * (R : ℝ) ^ 30 * ‖y‖ ^ 2 ≤ (⟪y, H y⟫_ℂ).re) →
          let J := W.toContinuousLinearMap ∘L chainInsert n R _ _ ∘L linkRingInsert n d
          IsBandApproximation H K J ε ε G ∧
          ∀ t : ℝ, T⁻¹ ≤ t → t ≤ T →
            extendedTraceNorm (exp ((-t : ℂ) • H) - J ∘L exp ((-t : ℂ) • K) ∘L adjoint J) ≤
              ENNReal.ofReal (ε / 2 +
                Module.finrank ℂ F * Real.exp (-(t * (3 / 4 * (R : ℝ) ^ 30)))) := by
  sorry

end CftAnyons

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-! ### static-ring-code -/

section Code

/-- `module: static-ring-code.code` -/
theorem staticHamiltonian_comp_unitWord (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing B B'] [IsStandard B B'] {n R : ℕ}
    [NeZero (n * R)] {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (P Q : S → Matrix X X ℂ) (c : ℝ) (f : z.1 ⟶ 𝟙_ C) (u : ZMod (n * R) → ChainLetter X S) :
    staticHamiltonian z a' B B' h b P Q c (f ≫ unitWord b (n * R) (u ∘ ZMod.finEquiv (n * R))) =
      ∑ w, ⟪(EuclideanSpace.single w 1 : ChainWords (n * R) X S),
        (chainHamiltonian n R P Q - (((n * R : ℕ) * c : ℝ) : ℂ) • 1)
          (EuclideanSpace.single u 1)⟫_ℂ •
        (f ≫ unitWord b (n * R) (w ∘ ZMod.finEquiv (n * R))) := by
  sorry

/-- `module: static-ring-code.terms` -/
theorem staticTerm_spec (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing B B'] [IsStandard B B'] {R N l₁ l₂ : ℕ}
    (h₁ : 1 + l₁ = N) (h₂ : 2 + l₂ = N) {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S]
    [DecidableEq S] {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b)
    {P Q : S → Matrix X X ℂ} (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) (c : ℝ) {κ : ℝ}
    {i : ℕ} (hκ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ) (j : ℤ) :
    let x : RingSpace z a' B N →L[ℂ] RingSpace z a' B N :=
      ringOp a' (arcOp z B B' h₁ j (staticSiteTerm R b P Q c i)) +
        ringOp a' (arcOp z B B' h₂ j (staticBondTerm R b P Q i))
    IsSelfAdjoint x ∧ ‖x‖ ≤ (R : ℝ) ^ 36 + 2 * κ * (R : ℝ) ^ 32 + |c| := by
  sorry

/-- `module: static-ring-code.bound` -/
theorem staticHamiltonian_ge_of_orthogonal (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing B B'] [IsStandard B B'] {n R : ℕ}
    {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (P Q : S → Matrix X X ℂ) (c : ℝ) {κ : ℝ}
    (hκ : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ)
    (hc : (n * R : ℕ) * (2 * κ * (R : ℝ) ^ 32 + |c|) ≤ (R : ℝ) ^ 36 / 2)
    (x : RingSpace z a' B (n * R))
    (hx : ∀ (f : z.1 ⟶ 𝟙_ C) (w : Fin (n * R) → ChainLetter X S),
      inner ℂ (E := RingSpace z a' B (n * R)) (f ≫ unitWord b (n * R) w) x = 0) :
    (R : ℝ) ^ 36 / 2 * ‖x‖ ^ 2 ≤ (⟪x, staticHamiltonian z a' B B' h b P Q c x⟫_ℂ).re := by
  sorry

/-- `module: static-ring-code.nonneg` -/
theorem staticHamiltonian_nonneg (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing B B'] [IsStandard B B'] {n R : ℕ}
    [NeZero (n * R)] {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    {P Q : S → Matrix X X ℂ} (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) {c κ : ℝ}
    (hκ : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ)
    (hc : (n * R : ℕ) * (2 * κ * (R : ℝ) ^ 32 + |c|) ≤ (R : ℝ) ^ 36 / 2)
    (hL : 0 ≤ chainHamiltonian n R P Q - (((n * R : ℕ) * c : ℝ) : ℂ) • 1) :
    0 ≤ staticHamiltonian z a' B B' h b P Q c := by
  sorry

/-- `module: static-ring-code.words` -/
theorem exists_wordIsometry_chain (B B' : C) [ExactPairing B B'] [IsStandard B B']
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)] {n R : ℕ}
    [NeZero (n * R)] {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R) :
    ∃ W : ChainWords (n * R) X S →ₗᵢ[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R),
      (∀ w, W (EuclideanSpace.single w 1) = unitWord b (n * R) (w ∘ ZMod.finEquiv (n * R))) ∧
      (∀ (P Q : S → Matrix X X ℂ) (c : ℝ),
        staticHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' h b P Q c ∘L W.toContinuousLinearMap =
          W.toContinuousLinearMap ∘L
            (chainHamiltonian n R P Q - (((n * R : ℕ) * c : ℝ) : ℂ) • 1)) ∧
      ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ, ∀ (f : 𝟙_ C ⟶ 𝟙_ C)
        (w : Fin (n * R) → ChainLetter X S),
        inner ℂ (E := RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R))
          (f ≫ unitWord b (n * R) w) x = 0 := by
  sorry

end Code

/-! ### static-ring-local -/

section Local

/-- `module: static-ring-local.terms` -/
theorem exists_staticTerms (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m M l : ℕ}
    [NeZero M] (h : 2 ≤ n * R) (h3 : 3 ≤ n * R) (hm : 0 < m) (e : n * R * m = M)
    (h2 : 2 * m + l = M) {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    {b : ChainLetter X S → (𝟙_ C ⟶ tensorPow Y m)} (hb : IsUnitCopies b)
    {P Q : S → Matrix X X ℂ} (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) (c : ℝ) {κ : ℝ}
    (hκ : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ) :
    letI := tensorPowExactPairing Y Y' m
    ∃ x : Fin (n * R) → StageAlgebra C Y M,
      (∀ i, IsSelfAdjoint (x i) ∧ ‖x i‖ ≤ (R : ℝ) ^ 36 + 2 * κ * (R : ℝ) ^ 32 + |c| ∧
        x i ∈ stageArc Y Y' h2 ((i.val * m : ℕ) : ZMod M)) ∧
      ∀ p : Puncture C,
        block ((stageEquiv Y M (∑ i, x i) : naturalFamilyAlgebra C Y M) :
            PunctureSum C Y M →L[ℂ] _) p p ∘L siteRegroup p.obj.obj p.dual Y m (n * R) e =
          siteRegroup p.obj.obj p.dual Y m (n * R) e ∘L
            staticHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) h b P Q c := by
  sorry

/-- `module: static-ring-local.period` -/
theorem commute_rotation_of_static (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {n R m M : ℕ} (h : 2 ≤ n * R) (e : n * R * m = M) {X S : Type*} [Fintype X]
    [Fintype S] [DecidableEq S] {b : ChainLetter X S → (𝟙_ C ⟶ tensorPow Y m)}
    {P Q : S → Matrix X X ℂ} {c : ℝ} (p : Puncture C)
    {A : RingSpace p.obj.obj p.dual Y M →L[ℂ] RingSpace p.obj.obj p.dual Y M}
    (hA : letI := tensorPowExactPairing Y Y' m
      A ∘L siteRegroup p.obj.obj p.dual Y m (n * R) e =
        siteRegroup p.obj.obj p.dual Y m (n * R) e ∘L
          staticHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) h b P Q c) :
    Commute (ringOp p.dual (ringRotation p.obj.obj Y Y' M).toLinearMap ^ (R * m)) A := by
  sorry

/-- `module: static-ring-local.nonneg` -/
theorem nonneg_of_blocks {Y : C} {M : ℕ} (x : StageAlgebra C Y M)
    (hx : ∀ p : Puncture C, 0 ≤ block ((stageEquiv Y M x : naturalFamilyAlgebra C Y M) :
      PunctureSum C Y M →L[ℂ] _) p p) :
    0 ≤ ((stageEquiv Y M x : naturalFamilyAlgebra C Y M) :
      PunctureSum C Y M →L[ℂ] PunctureSum C Y M) := by
  sorry

/-- `module: static-ring-local.code` -/
theorem siteRegroup_comp_chainInsert {Y : C} {n R m d : ℕ} [NeZero n] [NeZero d]
    [NeZero (n * R)] {S : Type*} [Fintype S] [DecidableEq S]
    (b : ChainLetter (LinkLetter n d) S → (𝟙_ C ⟶ tensorPow Y m)) :
    letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    ∀ W : ChainWords (n * R) (LinkLetter n d) S →L[ℂ]
        RingSpace (𝟙_ (Center C)) (𝟙_ C) (tensorPow Y m) (n * R),
      (∀ w, W (EuclideanSpace.single w 1) = unitWord b (n * R) (w ∘ ZMod.finEquiv (n * R))) →
      siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) (Nat.mul_assoc n R m) ∘L W ∘L
        chainInsert n R (LinkLetter n d) S ∘L linkRingInsert n d = staticCode b := by
  sorry

end Local

/-! ### static-site-hamiltonian -/

/-- `module: static-site-hamiltonian.main` -/
theorem exists_staticSiteHamiltonian (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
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
  sorry

end CategoryTheory.Center
