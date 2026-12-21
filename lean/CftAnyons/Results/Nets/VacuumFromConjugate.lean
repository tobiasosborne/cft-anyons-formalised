/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # A vacuum isometry from a sector and its conjugate

Module `vacuum-from-conjugate`. Undoing a transporter after composing the sector and
conjugate intertwiners yields a vacuum intertwiner, which is an isometry when both maps are
isometries.
-/

@[expose] public section

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

open ContinuousLinearMap

/-- Composing the two isometries and undoing the unitary transporter yields an isometry.

`module: vacuum-from-conjugate.isometry` -/
theorem vacuumFromConjugate_isometry (T : K →L[ℂ] K) (hT : T ∈ unitary (K →L[ℂ] K))
    (S : H →L[ℂ] K) (hS : S.adjoint ∘L S = 1) (R : H →L[ℂ] H) (hR : R.adjoint ∘L R = 1) :
    (star T ∘L S ∘L R).adjoint ∘L (star T ∘L S ∘L R) = 1 := by
  have hTT : T ∘L star T = 1 := Unitary.mul_star_self_of_mem hT
  have hTT' (x : K) : T (star T x) = x := congr($hTT x)
  have hS' (x : H) : S.adjoint (S x) = x := congr($hS x)
  have hR' (x : H) : star R (R x) = x := congr($hR x)
  ext x
  change _ = x
  simp only [adjoint_comp, ← star_eq_adjoint, star_star, comp_apply, hTT', hS', hR']

omit [CompleteSpace H] in
/-- Undoing the transporter after composing the sector and conjugate intertwiners yields
a vacuum intertwiner on `𝒜`.

`module: vacuum-from-conjugate.intertwiner` -/
theorem vacuumFromConjugate_intertwiner (𝒜 : Set (H →L[ℂ] H)) (lam : (H →L[ℂ] H) → (K →L[ℂ] K))
    (ρ η : (H →L[ℂ] H) → (H →L[ℂ] H)) (hη : Set.MapsTo η 𝒜 𝒜)
    (T : K →L[ℂ] K) (hT : T ∈ unitary (K →L[ℂ] K))
    (hTlam : ∀ a ∈ 𝒜, T * lam a * star T = lam (η a))
    (S : H →L[ℂ] K) (hSlam : ∀ a ∈ 𝒜, lam a ∘L S = S ∘L ρ a)
    (R : H →L[ℂ] H) (hRρ : ∀ a ∈ 𝒜, ρ (η a) * R = R * a) :
    ∀ a ∈ 𝒜, lam a ∘L (star T ∘L S ∘L R) = (star T ∘L S ∘L R) ∘L a := by
  intro a ha
  have hTT : star T * T = 1 := Unitary.star_mul_self_of_mem hT
  have hmove : lam a * star T = star T * lam (η a) := by
    rw [← hTlam a ha, ← mul_assoc, ← mul_assoc, hTT, one_mul]
  have hmove' : lam a ∘L star T = star T ∘L lam (η a) := hmove
  have hR : ρ (η a) ∘L R = R ∘L a := hRρ a ha
  rw [← comp_assoc, hmove', comp_assoc, ← comp_assoc (lam (η a)),
    hSlam (η a) (hη ha), comp_assoc, hR]
  simp only [comp_assoc]

end CftAnyons
