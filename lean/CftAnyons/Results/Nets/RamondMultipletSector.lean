/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FermionicLocalisation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.LocallyNormalFamily
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.MobiusCover
public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Defs.ProperArc
public import CftAnyons.Defs.RamondAction
public import CftAnyons.Defs.RamondFrame
public import CftAnyons.Defs.RamondVector
public import CftAnyons.Results.Fermion.EvenAlgebraRules
public import CftAnyons.Results.Fermion.FockRepresentationRules
public import CftAnyons.Results.Fermion.OddPartRules
public import CftAnyons.Results.Nets.MajoranaMultiplet
public import CftAnyons.Results.Nets.RamondLocalEquivalence
public import CftAnyons.Results.Nets.RamondMobiusRepresentation
public import CftAnyons.Results.Nets.RamondMultipletIrreducible
public import CftAnyons.Results.Nets.RamondMultipletLocalisation
public import CftAnyons.Results.Nets.RamondMultipletRepresentation
public import CftAnyons.Results.Nets.RamondOneParticle
public import CftAnyons.Results.Nets.RamondSector

/-!
# The periodic modes of n real fermions give sectors of conformal weight n/16

Skeleton: the statements of `ramond-multiplet-sector` with `sorry`, on a branch only.
-/

@[expose] public section

open ContinuousLinearMap

universe u v w

namespace CftAnyons

open mobiusCover

/-- `ramond-multiplet-sector.sector`. -/
theorem exists_isMobiusSector_ramondMultiplet (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F H h₂ F₂ K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [CompleteSpace h₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h₂} (hB : IsRamondFrame B)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂) {P : F₂ →L[ℂ] F₂}
    (hP : P Ω₂ = Ω₂) (hPc : ∀ f, P * c₂ f = -(c₂ f * P)) {j₂ : K →ₗᵢ[ℂ] F₂} {σ : ℤˣ}
    (hj₂ : ∀ ξ, ξ ∈ Set.range j₂ ↔ P ξ = σ • ξ)
    {A : LocalMobiusNet H} (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I))
    (hU : ∀ (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) (s : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (r : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2)) (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2), s x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      (∀ x i, r x i = s (x i)) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (V : mobiusCover →* unitary (K →L[ℂ] K)),
      A.IsMobiusSector π V ∧ HasTraceClassHeat V ∧ HasConformalWeight V (Fintype.card ι / 16) ∧
      ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
        ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
          (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → ∀ ξ,
            j₂ (π I (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap) ξ) =
              c₂ (B y) (c₂ (B y') (j₂ ξ)) := by
  sorry

end CftAnyons
