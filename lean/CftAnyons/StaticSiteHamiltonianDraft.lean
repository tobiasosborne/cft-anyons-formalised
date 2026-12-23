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

/-! # DRAFT, not for main: the statement of `static-site-hamiltonian.main`

It is replaced by the import of that module as soon as it is on `main`. -/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap
open NormedSpace (exp)
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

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
