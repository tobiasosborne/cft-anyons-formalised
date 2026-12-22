/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExteriorComparison
public import CftAnyons.Defs.LocallyNormalFamily
public import CftAnyons.Defs.SectorClauses
public import CftAnyons.Defs.TwistMatching

/-! # Temporary: accepted inputs of `sector-interval-algebras` that are not on `main` yet

Every lemma here is a `sorry`. This file is deleted when the two modules have landed. -/

@[expose] public section

open CategoryTheory MonoidalCategory ExactPairing CftAnyons Filter Topology ContinuousLinearMap
open scoped CategoryTheory.DaggerCategory InnerProductSpace
universe w v u
namespace CategoryTheory.Center
/-- Placeholder of an accepted module that is not on `main` yet. -/
theorem exists_markTransfer {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {ι : Type*} [Finite ι]
    {ζ : ι → Puncture C} {spin : ι → ℝ} (hζ : IsTwistMatching ζ spin) {n R m d r l : ℕ} [NeZero n]
    [NeZero (n * (R * m))] (hR : 0 < R)
    {e : ∀ x : Option (Fin d) × Option ι, markObj (fun c ↦ (ζ c).obj.obj.1) x.2 ⟶ tensorPow Y m}
    (he : IsObjectCopies e) {o : ι} (ho : Nonempty ((ζ o).obj.obj.1 ≅ 𝟙_ C)) (s : ι)
    (hr : 0 < r) (hrn : r < n) (h : l + R * m * r = n * (R * m)) (j : ℤ)
    (O : SpinWords n d →L[ℂ] SpinWords n d)
    (hO : IsBinSupportedOn (spinWordBasis n d) (cyclicArc n r (j : ZMod n) : Set (ZMod n)) O) :
    ∃ D : RingSpace (ζ o).obj.obj (ζ o).dual Y (n * (R * m)) →L[ℂ]
        RingSpace (ζ s).obj.obj (ζ s).dual Y (n * (R * m)),
      ‖D‖ ≤ (n : ℝ) / r * ‖O‖ ∧
      (∀ y ∈ stageArc Y Y' h ((((R * m : ℕ) : ℤ) * (j + r) : ℤ) : ZMod (n * (R * m))),
        stagePunctureProjection (ζ s) Y _ y ∘L D = D ∘L stagePunctureProjection (ζ o) Y _ y) ∧
      adjoint (chargedSiteCode ζ spin (R := R) e s) ∘L D ∘L chargedSiteCode ζ spin (R := R) e o = O := by
  sorry

end CategoryTheory.Center
