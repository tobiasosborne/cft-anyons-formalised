/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.FusionCategory
public import CftAnyons.Defs.GeneratingSite
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.LocallyNormalFamily
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.MobiusAction
public import CftAnyons.Defs.MobiusCover
public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.ProperArc
public import CftAnyons.Defs.RamondFrame
public import CftAnyons.Defs.RamondVector
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SectorData
public import CftAnyons.Defs.SectorsRealised
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TwistMatching
public import CftAnyons.Defs.TwoIntervalIndex
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.UnitaryCentre
public import CftAnyons.Defs.UnitaryFusion.GradedHilb
public import CftAnyons.Results.Fermion.EvenAlgebraRules
public import CftAnyons.Results.Fermion.FockRepresentationExists
public import CftAnyons.Results.Fermion.FockRepresentationRules
public import CftAnyons.Results.Fusion.CyclicPunctures
public import CftAnyons.Results.Nets.HeatWeightSpaces
public import CftAnyons.Results.Nets.LocalisedOddSector
public import CftAnyons.Results.Nets.MajoranaMultiplet
public import CftAnyons.Results.Nets.MobiusSectorsRealised
public import CftAnyons.Results.Nets.MultipletCompletelyRational
public import CftAnyons.Results.Nets.MultipletOddSector
public import CftAnyons.Results.Nets.RamondFrameRules
public import CftAnyons.Results.Nets.RamondMultipletInequivalent
public import CftAnyons.Results.Nets.RamondMultipletSector

/-!
# The vacuum, the odd part and the sectors of the periodic modes of n real fermions are limits of one lattice model

Skeleton: the statements of `multiplet-sectors-realised` with `sorry`, on a branch only.
-/

@[expose] public section

open ContinuousLinearMap

universe u v w

namespace CftAnyons

open mobiusCover

end CftAnyons

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons mobiusCover GradedHilb

/-- `multiplet-sectors-realised.realised`. -/
theorem exists_sectorsRealised_multiplet (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ (u : UnitSite (GradedHilb (Multiplicative (ZMod 16))))
      (D' : (Center.isUnitary (GradedHilb (Multiplicative (ZMod 16)))).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (ζ : Option {σ : ℤˣ // σ = 1 ∨ Even (Fintype.card ι)} → Puncture (GradedHilb (Multiplicative (ZMod 16)))),
      u.power = 1 ∧ IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      (ζ none).obj.obj.1 = GradedHilb.point (Multiplicative.ofAdd 8) ∧
      (∀ σ, (ζ (some σ)).obj.obj.1 = GradedHilb.point (Multiplicative.ofAdd ((σ.1 : ℤ) : ZMod 16))) ∧
      IsTwistMatching (fun o : Option (Option {σ : ℤˣ // σ = 1 ∨ Even (Fintype.card ι)}) ↦ o.elim Puncture.unit ζ)
        (fun o ↦ o.elim 0 fun o ↦ o.elim (1 / 2 : ℝ) fun _ ↦ Fintype.card ι / 16) ∧
      ∀ {F H K₁ F₂ : Type w} {K₂ : {σ : ℤˣ // σ = 1 ∨ Even (Fintype.card ι)} → Type w} {h₂ : Type*}
        [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
        [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
        [∀ σ, NormedAddCommGroup (K₂ σ)] [∀ σ, InnerProductSpace ℂ (K₂ σ)] [∀ σ, CompleteSpace (K₂ σ)]
        [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [CompleteSpace h₂]
        {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}, IsFockRep c Ω →
        ∀ {j : H →ₗᵢ[ℂ] F}, IsEvenPart c Ω j → ∀ {j₁ : K₁ →ₗᵢ[ℂ] F},
        LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ →
        ∀ {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h₂}, IsRamondFrame B →
        ∀ {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂}, IsFockRep c₂ Ω₂ →
        ∀ {Q : F₂ →L[ℂ] F₂}, Q Ω₂ = Ω₂ → (∀ f, Q * c₂ f = -(c₂ f * Q)) →
        ∀ {j₂ : ∀ σ, K₂ σ →ₗᵢ[ℂ] F₂}, (∀ σ ξ, ξ ∈ Set.range (j₂ σ) ↔ Q ξ = σ.1 • ξ) →
        ∃ (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H)
          (π₁ : ProperArc → (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)) (V₁ : mobiusCover →* unitary (K₁ →L[ℂ] K₁))
          (X₁ : K₁ →L[ℂ] K₁)
          (π₂ : ∀ σ, ProperArc → (H →L[ℂ] H) → (K₂ σ →L[ℂ] K₂ σ))
          (V₂ : ∀ σ, mobiusCover →* unitary (K₂ σ →L[ℂ] K₂ σ)) (X₂ : ∀ σ, K₂ σ →L[ℂ] K₂ σ),
          let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
          let q : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) → (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) → (H →L[ℂ] H) := fun x x' ↦
            adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap
          (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I)) ∧
          j A.vacuum = Ω ∧
          (A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
            HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual) ∧
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X₀ ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
          (A.IsMobiusSector π₁ V₁ ∧ HasTraceClassHeat V₁ ∧ HasConformalWeight V₁ (1 / 2) ∧
            (∀ a : ℝ, ∀ ξ ∈ coverWeightSpace V₁ a, X₁ ξ = (Real.exp (-a) : ℂ) • ξ) ∧
            ∀ x : ℝ, (V₁ (rot x) : K₁ →L[ℂ] K₁) = stripUnitary X₁ (2 * Real.pi * x)) ∧
          (∀ I : ProperArc, ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ ξ,
              j₁ (π₁ I (q x x') ξ) = c x (c x' (j₁ ξ))) ∧
          (∀ σ, A.IsMobiusSector (π₂ σ) (V₂ σ) ∧ HasTraceClassHeat (V₂ σ) ∧
            HasConformalWeight (V₂ σ) (Fintype.card ι / 16) ∧
            (∀ a : ℝ, ∀ ξ ∈ coverWeightSpace (V₂ σ) a, X₂ σ ξ = (Real.exp (-a) : ℂ) • ξ) ∧
            ∀ x : ℝ, (V₂ σ (rot x) : K₂ σ →L[ℂ] K₂ σ) = stripUnitary (X₂ σ) (2 * Real.pi * x)) ∧
          (∀ (σ) (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
            ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
              (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → ∀ ξ,
                j₂ σ (π₂ σ I (q x x') ξ) = c₂ (B y) (c₂ (B y') (j₂ σ ξ))) ∧
          (∀ T : K₁ →L[ℂ] H, (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₁ I a = a ∘L T) → T = 0) ∧
          (∀ (σ) (T : K₂ σ →L[ℂ] H), (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₂ σ I a = a ∘L T) → T = 0) ∧
          (∀ (σ) (T : K₂ σ →L[ℂ] K₁),
            (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₂ σ I a = π₁ I a ∘L T) → T = 0) ∧
          (∀ (σ τ) (T : K₂ σ →L[ℂ] K₂ τ), σ ≠ τ →
            (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₂ σ I a = π₂ τ I a ∘L T) → T = 0) ∧
          SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀
            (fun o ↦ o.elim (⟨K₁, π₁, fun x ↦ V₁ (rot x), X₁, 1 / 2⟩ : SectorData H)
              fun σ ↦ ⟨K₂ σ, π₂ σ, fun x ↦ V₂ σ (rot x), X₂ σ, Fintype.card ι / 16⟩) ζ := by
  sorry

/-- `multiplet-sectors-realised.example`. -/
theorem exists_sectorsRealised_multiplet_example (n : ℕ) (hn : 1 ≤ n) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H) (S : Option {σ : ℤˣ // σ = 1 ∨ Even n} → SectorData H)
      (V : ∀ o, mobiusCover →* unitary ((S o).K →L[ℂ] (S o).K)) (u : UnitSite (GradedHilb (Multiplicative (ZMod 16))))
      (D' : (Center.isUnitary (GradedHilb (Multiplicative (ZMod 16)))).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (ζ : Option {σ : ℤˣ // σ = 1 ∨ Even n} → Puncture (GradedHilb (Multiplicative (ZMod 16)))),
      let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
      let w : Option {σ : ℤˣ // σ = 1 ∨ Even n} → ℝ := fun o ↦ o.elim (1 / 2) fun _ ↦ n / 16
      (A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
        HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual) ∧
      (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X₀ ξ = (Real.exp (-n) : ℂ) • ξ) ∧
      (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
      (∀ o, A.IsMobiusSector (S o).π (V o) ∧ HasTraceClassHeat (V o) ∧ HasConformalWeight (V o) (w o) ∧
        (S o).spin = w o ∧ (∀ x, (S o).U x = V o (rot x)) ∧
        (∀ a : ℝ, ∀ ξ ∈ coverWeightSpace (V o) a, (S o).X ξ = (Real.exp (-a) : ℂ) • ξ) ∧
        ∀ x : ℝ, ((S o).U x : (S o).K →L[ℂ] (S o).K) = stripUnitary (S o).X (2 * Real.pi * x)) ∧
      (∀ (o) (T : (S o).K →L[ℂ] H), (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L (S o).π I a = a ∘L T) → T = 0) ∧
      (∀ (o o') (T : (S o).K →L[ℂ] (S o').K), o ≠ o' →
        (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L (S o).π I a = (S o').π I a ∘L T) → T = 0) ∧
      u.power = 1 ∧ IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      IsTwistMatching (fun o : Option (Option {σ : ℤˣ // σ = 1 ∨ Even n}) ↦ o.elim Puncture.unit ζ)
        (fun o ↦ o.elim 0 w) ∧
      SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀ S ζ := by
  sorry

end CategoryTheory.Center
