/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.MobiusSector
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.Results.Nets.LocalisedOddSector
import CftAnyons.Results.Nets.MajoranaHeat
import CftAnyons.Results.Nets.MajoranaMultiplet
import CftAnyons.Results.Nets.SpinorMobius

/-!
# The odd part of the real free fermion has conformal weight one half

Let `(c, Ω)` be a Fock representation of `ℓ²(ℕ)`, the one-particle space of the real fermion on the
circle, `j : H → F` an even part and `j₁ : K → F` an isometry onto the odd part. The second
quantisation of the spinor representation of `SL(2, ℝ)` restricts to the odd part. Pulled back to
the universal covering group of the Möbius group it makes the odd part a Möbius covariant sector of
the net of the even algebras, with trace-class heat and conformal weight `1 / 2`.

## Main results

* `CftAnyons.exists_isMobiusSector_majoranaOdd`: the sector, its heat and its weight.

## Implementation notes

This is the case of one fermion of the sector of a fermionic standard localisation. The one-particle
energies are `n + 1 / 2` for the natural numbers `n`.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

/-- The odd part of the real free fermion is a Möbius covariant sector of conformal weight `1 / 2`.
Let `(c, Ω)` be a Fock representation of `ℓ²(ℕ)`, `j` an even part and `j₁` an isometry of `K` onto
the odd part. Let `A` be a local Möbius-covariant net whose algebras are the even algebras of the
arcs. Suppose that the operator of a Möbius map `m` in its representation is the restriction of
every `W` that fixes the vacuum and intertwines the field with a one-particle operator `r` that maps
exactly the vectors localised in `S` to vectors localised in `m S`, for all `S`. Then there are maps
`π` of the operators on `H` to those on `K`, one for every proper arc, and a representation `V` of
the universal covering group of the Möbius group on `K`, such that `(π, V)` is an irreducible Möbius
covariant sector of `A` with positive energy, `V` has trace-class heat, and the least weight of `V`
is `1 / 2`. On the generators the representation is the restriction of the products of two fields.
Nothing is said here on inequivalence to the vacuum: that is
`CftAnyons.eq_zero_of_intertwines_majoranaOdd`, `module: majorana-odd-sector.intertwiner`.
`module: majorana-odd-weight.odd` -/
theorem exists_isMobiusSector_majoranaOdd {F H K : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    (hU : ∀ (m : PSL) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        r x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (V : mobiusCover →* unitary (K →L[ℂ] K)),
      A.IsMobiusSector π V ∧ HasTraceClassHeat V ∧ HasConformalWeight V (1 / 2) ∧
      ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
        ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x,
          j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
            c f (c g (j₁ x)) := by
  obtain ⟨u, hneg, hcont, hsupp, hrot⟩ := exists_spinor_mobius
  obtain ⟨π, T, -, h₁, h₂, h₃, -, h₄⟩ :=
    isFermionicLocalisation_majoranaSpace.exists_isMobiusSector_odd u hneg hcont hsupp (ell2Basis ℕ)
      (E := fun n ↦ (n : ℝ) + 1 / 2) (fun n ↦ by positivity)
      (fun θ g hg n ↦ by simpa [ell2Basis_apply] using hrot θ g hg n)
      (fun t ht ↦ summable_exp_neg_sum_half_integer ht) (k₀ := 0) (fun n ↦ by simp)
      hc hj hj₁ hA (fun g W ↦ hU g (u g) W (hsupp g))
  exact ⟨π, T, h₁, h₂, by simpa using h₃, h₄⟩

end CftAnyons
