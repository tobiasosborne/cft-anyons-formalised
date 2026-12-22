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

Every lemma here is a `sorry`. This file is deleted when the four modules have landed. -/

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

/-- Placeholder of an accepted module that is not on `main` yet. -/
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
  sorry

end CategoryTheory.Center
namespace CftAnyons
/-- Placeholder of an accepted module that is not on `main` yet. -/
theorem ProperArc.exists_exterior_run (I : ProperArc) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∃ (j : ℤ) (r : ℕ) (_ : 0 < r) (hrn : r < n), c * n ≤ r ∧
        (∀ (r' : ℕ) (j' : ZMod n) (hr' : 0 < r') (hrn' : r' < n), cellArc n r' j' hr' hrn' ≤ I.compl →
          cyclicArc n r' j' ⊆ cyclicArc n r (j : ZMod n)) ∧
        ∃ (h : 0 < n - r) (h' : n - r < n), I ≤ cellArc n (n - r) ((j + r : ℤ) : ZMod n) h h' := by
  sorry

/-- Placeholder of an accepted module that is not on `main` yet. -/
theorem StageTower.Observables.Local.exists_eventualSupport_of_representatives {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℂ (E k)] [∀ k, CompleteSpace (E k)] {𝓗 H K G : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {T : StageTower E 𝓗} {O : T.Observables} (L : O.Local) {A : CircleNet H} (hA : A.IsInnerContinuous)
    {ϖ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (hϖ : A.IsLocallyNormalFamily Set.univ ϖ)
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)) (J : K →ₗᵢ[ℂ] G)
    (hrep : ∀ ⦃I₀ I : ProperArc⦄, I₀.CompactlyInside I → ∀ a ∈ A.algebras I₀,
      ∃ (x : ∀ k, O.𝔄 k) (C : ℝ), (∀ᶠ k in atTop, x k ∈ L.arc k I) ∧ (∀ k, ‖x k‖ ≤ C) ∧
        (∀ ξ, Tendsto (fun k ↦ σ k (x k) (J ξ)) atTop (𝓝 (J (ϖ I₀ a ξ)))) ∧
        ∀ ξ, Tendsto (fun k ↦ σ k (star (x k)) (J ξ)) atTop (𝓝 (J (ϖ I₀ (adjoint a) ξ))))
    (I : ProperArc) {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) :
    ∃ Z ∈ L.eventualSupport σ I, Z ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L ϖ I a ∧
      adjoint Z ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L ϖ I (adjoint a) := by
  sorry

/-- Placeholder of an accepted module that is not on `main` yet. -/
theorem StageTower.Observables.Local.exists_commute_eventualSupport_of_bounded {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℂ (E k)] [∀ k, CompleteSpace (E k)] {𝓗 G : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {T : StageTower E 𝓗} {O : T.Observables} (L : O.Local) (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσcarry : ∀ ⦃k l : ℕ⦄ (h : k ≤ l) (x : O.𝔄 k), σ l (O.carry h x) = σ k x) (I : ProperArc)
    (D : ℕ → G →L[ℂ] G) {c : ℝ} (hc : ∀ k, ‖D k‖ ≤ c)
    (hD : ∀ I₀ : ProperArc, I₀.CompactlyInside I → ∀ᶠ k in atTop, ∀ y ∈ L.arc k I₀, Commute (σ k y) (D k)) :
    ∃ X : G →L[ℂ] G, ‖X‖ ≤ c ∧ (∀ Z ∈ L.eventualSupport σ I, Commute Z X) ∧
      ∀ (ξ η : G) (z : ℂ), Tendsto (fun k ↦ inner ℂ η (D k ξ)) atTop (𝓝 z) → inner ℂ η (X ξ) = z := by
  sorry

end CftAnyons
