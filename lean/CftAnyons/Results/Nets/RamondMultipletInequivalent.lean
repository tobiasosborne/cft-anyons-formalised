/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.ProperArc
public import CftAnyons.Defs.RamondFrame
public import CftAnyons.Defs.RamondVector
public import CftAnyons.Defs.UltralocalNet
public import CftAnyons.Results.Fermion.FockRepresentationRules
public import CftAnyons.Results.Fermion.OddPartRules
public import CftAnyons.Results.Nets.RamondFrameRules
public import CftAnyons.Results.Nets.RamondMultipletIrreducible
public import CftAnyons.Results.Nets.RamondOneParticle

/-!
# The sectors of the periodic modes are inequivalent to the vacuum, to the odd part and, for an even number of fermions, to each other

Skeleton: the statements of `ramond-multiplet-inequivalent` with `sorry`, on a branch only.
-/

@[expose] public section

open ContinuousLinearMap

universe u v w

namespace CftAnyons

/-- `ramond-multiplet-inequivalent.circle_sign`. -/
theorem IsRamondFrame.eq_zero_of_intertwines_antiperiodic {ι : Type} [Fintype ι] [Nonempty ι]
    {F H h₂ F₂ K K' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [CompleteSpace h₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h₂} (hB : IsRamondFrame B)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j₂ : K →ₗᵢ[ℂ] F₂} {j' : K' →ₗᵢ[ℂ] F} {q : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) → (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) → (H →L[ℂ] H)}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {π' : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')}
    (hπ : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → ∀ ξ,
          j₂ (π I (q x x') ξ) = c₂ (B y) (c₂ (B y') (j₂ ξ)))
    (hπ' : ∀ I : ProperArc, ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ ξ,
      j' (π' I (q x x') ξ) = c x (c x' (j' ξ)))
    {T : K →L[ℂ] K'} (hT : ∀ I : ProperArc, ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I,
      T ∘L π I (q x x') = π' I (q x x') ∘L T) : T = 0 := by
  sorry

/-- `ramond-multiplet-inequivalent.parts`. -/
theorem IsRamondFrame.eq_zero_of_intertwines_parts {ι : Type} [Fintype ι] [Nonempty ι] (hι : Even (Fintype.card ι))
    {H h₂ F₂ K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [CompleteSpace h₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h₂} (hB : IsRamondFrame B)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j₂ : K →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂) {j₃ : K' →ₗᵢ[ℂ] F₂}
    (hj₃ : LinearMap.range j₃.toLinearMap = (LinearMap.range j₂.toLinearMap)ᗮ)
    {q : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) → (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) → (H →L[ℂ] H)}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {π' : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')}
    (hπ : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) →
          (∀ ξ, j₂ (π I (q x x') ξ) = c₂ (B y) (c₂ (B y') (j₂ ξ))) ∧
          ∀ ξ, j₃ (π' I (q x x') ξ) = c₂ (B y) (c₂ (B y') (j₃ ξ)))
    {T : K →L[ℂ] K'} (hT : ∀ I : ProperArc, ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I,
      T ∘L π I (q x x') = π' I (q x x') ∘L T) : T = 0 := by
  sorry

end CftAnyons
