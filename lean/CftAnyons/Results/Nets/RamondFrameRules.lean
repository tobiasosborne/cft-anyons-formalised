/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.RamondFrame
public import CftAnyons.Results.Fermion.FockRepresentationRules
public import CftAnyons.Results.Fermion.ShaleStinespring
public import CftAnyons.Results.Nets.MajoranaMultiplet

/-!
# Frames of several real periodic fermions exist, and two frames give the same pair of parts

Skeleton: the statements of `ramond-frame-rules` with `sorry`, on a branch only.
-/

@[expose] public section

open ContinuousLinearMap

universe u v w

namespace CftAnyons

/-- `ramond-frame-rules.exists`. -/
theorem exists_isRamondFrame (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ (κ : Type) (B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] lp (fun _ : κ ↦ ℂ) 2), IsRamondFrame B := by
  sorry

/-- `ramond-frame-rules.parity`. -/
theorem IsRamondFrame.even_card_iff {ι : Type} [Fintype ι]
    {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h} (hB : IsRamondFrame B) :
    Even (Fintype.card ι) ↔ ∀ v, ∃ y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, (y i 0).im = 0) ∧ B y = v := by
  sorry

/-- `ramond-frame-rules.missing`. -/
theorem IsRamondFrame.exists_missing {ι : Type} [Fintype ι]
    {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h} (hB : IsRamondFrame B) (hι : ¬ Even (Fintype.card ι)) :
    ∃ d : h, ‖d‖ = 1 ∧ (∀ y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, (y i 0).im = 0) → (inner ℂ (B y) d).re = 0) ∧
      ∀ v : h, ∃ (y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) (t : ℝ), (∀ i, (y i 0).im = 0) ∧ v = B y + t • d := by
  sorry

/-- `ramond-frame-rules.independent`. -/
theorem IsRamondFrame.exists_equiv {ι : Type} [Fintype ι]
    {h h' F F' : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup h'] [InnerProductSpace ℂ h'] [CompleteSpace h']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h} (hB : IsRamondFrame B) {B' : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h'} (hB' : IsRamondFrame B')
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c' : h' →ₗ[ℝ] (F' →L[ℂ] F')} {Ω' : F'} (hc' : IsFockRep c' Ω')
    {P : F →L[ℂ] F} (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P))
    {P' : F' →L[ℂ] F'} (hP' : P' Ω' = Ω') (hPc' : ∀ f, P' * c' f = -(c' f * P')) :
    ∃ (U : F ≃ₗᵢ[ℂ] F') (σ : ℤˣ), (¬ Even (Fintype.card ι) → σ = 1) ∧ (∀ y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, (y i 0).im = 0) → ∀ ξ, U (c (B y) ξ) = c' (B' y) (U ξ)) ∧
      ∀ ξ, U (P ξ) = σ • P' (U ξ) := by
  sorry

/-- `ramond-frame-rules.extension`. -/
theorem IsRamondFrame.exists_isometry {ι : Type} [Fintype ι]
    {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    {B : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] h} (hB : IsRamondFrame B) :
    ∃ R : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℂ (Fin (Fintype.card ι / 2)) × h),
      (∀ y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, (y i 0).im = 0) → R y = WithLp.toLp 2 (0, B y)) ∧
      (∀ (κ : Type) (e : HilbertBasis κ ℂ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2)),
        Summable fun k ↦ ‖R (e k) + Complex.I • R (Complex.I • e k)‖ ^ 2) ∧
      ∀ (w : EuclideanSpace ℂ (Fin (Fintype.card ι / 2))) (v : h),
        (∀ y : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2, (∀ i, (y i 0).im = 0) → (inner ℂ (B y) v).re = 0) →
          ∀ i, ∃ t : ℝ, (R.symm (WithLp.toLp 2 (w, v))) i = lp.single 2 0 (t * Complex.I) := by
  sorry

end CftAnyons
