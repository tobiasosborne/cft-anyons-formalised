/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.GeneratingSite
public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.SectorsRealised
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.UnitaryFusion.GradedHilb
import CftAnyons.Results.Fermion.FockRepresentationExists
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fusion.ChargedLetters
import CftAnyons.Results.Fusion.GradedMinusOnePuncture
import CftAnyons.Results.Fusion.MinusOneMatching
import CftAnyons.Results.Fusion.UniformInverseSectors
import CftAnyons.Results.Nets.MajoranaCompletelyRational
import CftAnyons.Results.Nets.MajoranaOddSector

/-!
# The vacuum and the odd part of the real free fermion on one lattice model

The even part of the real free fermion is a completely rational net, and the odd part is a sector of
it with spin `1 / 2`. We apply the theorem on finite lists of sectors to this net and this sector.
The category is that of the graded Hilbert spaces of the group `{1, -1}`, and the puncture of the
odd part is the line of degree `-1` with inverse twist `-1`.
-/

public section

universe w

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons ContinuousLinearMap

/-- **The free fermion with its odd part.** On the graded Hilbert spaces of the group `{1, -1}`
there are a generating unit site of power one and a puncture `z` on the line of degree `-1`, with
inverse twist `-1`, such that the following holds for every Fock representation with even part `j`
and odd part `j₁`. The net of the even algebras is completely rational, the odd part is an
irreducible covariant sector of it with spin `1 / 2`, and for every bound `ℓ < 1` on the length of
the arcs there is one lattice model whose scaling limit is the vacuum at the unit puncture together
with the odd part at `z`. The representation `π` is the action of the even elements on the odd
part, and its heat `X` has the energies `∑ (n + 1/2)` over the finite sets with an odd number of
elements. Both heats generate the rotations in the same normalisation. No bounded operator other
than zero intertwines the odd part with the vacuum.

What it does not say.

* Nothing on fusion and braiding, in particular not that the odd part times itself is the vacuum.
  The field `c f`, which exchanges the two parts, is not said to be a limit of lattice operators.
* The list is not complete: from the literature, which is not used here, the net has a further
  sector of spin `1 / 16`, and no simple puncture of this category has its twist. So this is no
  realisation of the centre of the category by the sectors of the net.
* The puncture `z` is a label that is matched by the twist alone. The last clause holds at the same
  `z` for the vacuum with its energies shifted by `1 / 2`; only the other clauses say that the
  sector is the odd part. At the two other simple punctures only the lower bound of the
  Hamiltonians is said.
* The energies of the two representations are put into the Hamiltonians as programs and are not
  derived from the category. One term contains the whole matrix of the truncated energies, and the
  couplings grow with the number of blocks. No relation to a known spin chain, in particular to the
  Ising chain, is claimed.
* What `uniformInverse_sectors_chiral` does not say is not said here either.

`module: majorana-sectors-realised.realised` -/
theorem exists_sectorsRealised_majorana :
    ∃ (u : UnitSite (GradedHilb ℤˣ)) (D' : (Center.isUnitary (GradedHilb ℤˣ)).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (z : Puncture (GradedHilb ℤˣ)),
      u.power = 1 ∧ IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      z.obj.obj.1 = GradedHilb.point (-1) ∧ inverseTwist z.obj.obj z.dual = -𝟙 z.obj.obj.1 ∧
      ∀ {F H K : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}, IsFockRep c Ω →
        ∀ {j : H →ₗᵢ[ℂ] F}, IsEvenPart c Ω j → ∀ {j₁ : K →ₗᵢ[ℂ] F},
        LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ →
        ∃ (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
          (U : ℝ → unitary (K →L[ℂ] K)) (X : K →L[ℂ] K)
          (b : HilbertBasis {S : Finset ℕ // ¬ Even S.card} ℂ K),
          let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
          (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
          j A.vacuum = Ω ∧ IsCompletelyRationalVacuumNet A.toCircleNet Rot X₀ ∧
          (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
          (∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
            ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x,
              j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap)
                x) = c f (c g (j₁ x))) ∧
          (∀ S, X (b S) = (Real.exp (-∑ n ∈ S.1, ((n : ℝ) + 1 / 2)) : ℂ) • b S) ∧
          (∀ x : ℝ, (U x : K →L[ℂ] K) = stripUnitary X (2 * Real.pi * x)) ∧
          A.toCircleNet.IsCovariantSector Rot π U X (1 / 2) ∧
          (∀ T : K →L[ℂ] H, (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π I a = a ∘L T) → T = 0) ∧
          SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀
            (fun _ : Unit ↦ ⟨K, π, U, X, 1 / 2⟩) (fun _ ↦ z) := by
  obtain ⟨u, h1, hu⟩ := exists_generating_unitSite (C := GradedHilb ℤˣ)
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse_sectors_chiral u hu
  obtain ⟨z, hz1, hz, hz0, ht⟩ := exists_puncture_inverseTwist_eq_neg
  refine ⟨u, D', P, hP, z, h1, hu, hD, hz1, ht, ?_⟩
  intro F H K _ _ _ _ _ _ _ _ _ c Ω hc j hj j₁ hj₁
  obtain ⟨A, X₀, hA, hΩ, hrot, hrat, h'⟩ := exists_isCompletelyRationalVacuumNet_majorana hc hj
  have hstrip (t : ℝ) : (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X₀ t := by
    first | exact h' t | exact h'.1 t
  obtain ⟨π, U, X, b, hs, hU, hb, hπ⟩ := exists_isCovariantSector_majoranaOdd hc hj hj₁
    (A := A.toCircleNet) hA (R := fun x ↦ A.U (mobiusRot (2 * Real.pi * x)))
    fun x r W hr ↦ hrot (2 * Real.pi * x) r W (by simpa using hr)
  refine ⟨A, X₀, π, U, X, b, hA, hΩ, hrat, fun x ↦ hstrip _, hπ, hb, hU, hs, fun T hT ↦
    eq_zero_of_intertwines_majoranaOdd hc hj hj₁ hπ fun I a ha ↦ hT I a (hA I ▸ ha), ?_⟩
  refine h A X₀ hrat _ _ (fun _ ↦ hs) ?_ ?_
  · rintro (_ | _) x
    exacts [hstrip _, hU x]
  · convert isTwistMatching_unit_of_inverseTwist_eq_neg hz hz0 ht using 1
    funext o
    obtain _ | _ := o <;> rfl

/-- The same without any hypothesis: a completely rational net with a sector of spin `1 / 2` that
has no intertwiner to the vacuum, and for every bound `ℓ < 1` on the length of the arcs a lattice
model whose scaling limit is the vacuum together with this sector.
`module: majorana-sectors-realised.example` -/
theorem exists_sectorsRealised_example :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H) (S : SectorData H)
      (u : UnitSite (GradedHilb ℤˣ)) (D' : (Center.isUnitary (GradedHilb ℤˣ)).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (z : Puncture (GradedHilb ℤˣ)),
      let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
      IsCompletelyRationalVacuumNet A.toCircleNet Rot X₀ ∧
      (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
      S.IsSectorOf A.toCircleNet Rot ∧ S.spin = 1 / 2 ∧
      (∀ x : ℝ, (S.U x : S.K →L[ℂ] S.K) = stripUnitary S.X (2 * Real.pi * x)) ∧
      (∀ T : S.K →L[ℂ] H, (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L S.π I a = a ∘L T) → T = 0) ∧
      IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀
        (fun _ : Unit ↦ S) (fun _ ↦ z) := by
  obtain ⟨F, _, _, _, c, Ω, hc⟩ := exists_isFockRep (lp (fun _ : ℕ ↦ ℂ) 2)
  obtain ⟨H, _, _, _, j, hj⟩ := hc.exists_isEvenPart
  let E : Submodule ℂ F := (LinearMap.range j.toLinearMap)ᗮ
  have hE : LinearMap.range E.subtypeₗᵢ.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ :=
    E.range_subtype
  obtain ⟨u, D', P, hP, z, -, hu, hD, -, -, h⟩ := exists_sectorsRealised_majorana.{0}
  obtain ⟨A, X₀, π, U, X, -, -, -, hr, hR, -, -, hU, hs, hT, hS⟩ := h hc hj hE
  exact ⟨H, _, _, ‹_›, A, X₀, ⟨E, π, U, X, 1 / 2⟩, u, D', P, hP, z, hr, hR, hs, rfl, hU, hT, hu,
    hD, hS⟩

end CategoryTheory.Center
