/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.GeneratingSite
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SectorsRealised
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TwistMatching
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Nets.ConformalNetSectors
import CftAnyons.Results.Nets.ConformalWeight

/-!
# Finitely many Möbius covariant sectors with their conformal weights

Module `mobius-sectors-realised`. The theorem on finite lists of sectors of a conformal net,
`CategoryTheory.Center.uniformInverse_sectors_conformalNet`, for irreducible Möbius covariant
sectors with positive energy. The rotations, the heat and the spin of a sector are no longer
supplied: they come from its representation of the covering group, and the spin is its conformal
weight.

## Main results

* `CategoryTheory.Center.uniformInverse_mobiusSectors`: the list with the vacuum is lattice realised
  at punctures with the twists `exp (2πih)` of the conformal weights.
-/

@[expose] public section

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.mobiusCover

/-- **Finitely many Möbius covariant sectors of a conformal net.** Take a completely rational and
Haag dual local conformal net with trace-class heat and a finite family of its irreducible Möbius
covariant sectors `(π i, V i)` with positive energy, trace-class heat and conformal weights `h i`.
Take simple punctures `ζ i`, pairwise not isomorphic and not the unit, whose twists are
`exp (2πi h i)`. Then the family with the vacuum is lattice realised at these punctures, on the
object of every unit site whose object is a generating site. The heat of the sector `i` is `exp (-L₀)` for
the generator `L₀` of its rotations, and its spin is `h i`. Every sector may live on another space.
The family may be empty and need not be complete.

What it does not say.

* That a representation `V i` with positive energy exists for a given `π i` is a hypothesis, and so
  is the trace-class heat.
* A sector is tied to its puncture only by the twist, which fixes `h i` modulo one. The conformal
  weights are data of the sectors. They are not derived from `𝒞`, and the energies are put into the
  Hamiltonians.
* There is one model for each `ℓ < 1`, and it may depend on `ℓ`. The interval algebras are equal for
  arcs shorter than `ℓ` turns, as far as their elements reduce the image of the net.
* Only the rotations are recovered in the limit, not the covariance under the Möbius group.
* Nothing is said on fusion, on braiding or on an identification of the sectors of the net with
  `Z(𝒞)`.

`module: mobius-sectors-realised.main` -/
theorem CategoryTheory.Center.uniformInverse_mobiusSectors
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) (hu : IsGeneratingSite u.unitaryObj.obj.1) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.IsCompletelyRational → HasTraceClassRotationHeat A.U → A.toCircleNet.IsHaagDual →
        let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
        ∃ X₀ : H →L[ℂ] H,
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X₀ ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X₀ t) ∧
          ∀ {ι : Type*} [Fintype ι] (K : ι → Type w) [∀ i, NormedAddCommGroup (K i)]
            [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
            (π : ∀ i, ProperArc → (H →L[ℂ] H) → (K i →L[ℂ] K i))
            (V : ∀ i, mobiusCover →* unitary (K i →L[ℂ] K i)) (h : ι → ℝ) (ζ : ι → Puncture C),
            (∀ i, A.IsMobiusSector (π i) (V i)) → (∀ i, HasTraceClassHeat (V i)) →
            (∀ i, HasConformalWeight (V i) (h i)) →
            IsTwistMatching (fun o : Option ι ↦ o.elim Puncture.unit ζ) (fun o ↦ o.elim 0 h) →
            ∃ X : ∀ i, K i →L[ℂ] K i,
              (∀ i a, ∀ ξ ∈ coverWeightSpace (V i) a, X i ξ = (Real.exp (-a) : ℂ) • ξ) ∧
              (∀ i x, (V i (rot x) : K i →L[ℂ] K i) = stripUnitary (X i) (2 * Real.pi * x)) ∧
              SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀
                (fun i ↦ { K := K i, π := π i, U := fun x ↦ V i (rot x), X := X i, spin := h i })
                ζ := by
  obtain ⟨D', P, hP, hc, hmain⟩ := uniformInverse_sectors_conformalNet.{v, u, w} u hu
  refine ⟨D', P, hP, hc, ?_⟩
  intro H _ _ _ A h1 h2 h3 h4 h5 Rot
  obtain ⟨X₀, a, b, c⟩ := hmain A h1 h2 h3 h4 h5
  refine ⟨X₀, a, b, ?_⟩
  intro ι _ K _ _ _ π V h ζ hV ht hh hm
  choose X hX _ using fun i ↦ (hV i).exists_heat (ht i) (hh i)
  exact ⟨X, fun i ↦ (hX i).1, fun i ↦ (hX i).2.2,
    c (fun i ↦ { K := K i, π := π i, U := fun x ↦ V i (rot x), X := X i, spin := h i }) ζ
      (fun i ↦ (hX i).2.1) (fun i ↦ (hX i).2.2) hm⟩
