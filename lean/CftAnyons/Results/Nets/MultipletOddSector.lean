/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.MobiusSector
import CftAnyons.ForMathlib.PiLpCopies
import CftAnyons.Results.Nets.LocalisedOddSector
import CftAnyons.Results.Nets.MajoranaMultiplet
import CftAnyons.Results.Nets.MultipletCompletelyRational
import CftAnyons.Results.Nets.SpinorMobius

/-!
# The odd part of finitely many real free fermions has conformal weight one half

Let `ι` be a finite nonempty set and `(c, Ω)` a Fock representation of the direct sum of the
one-particle spaces of one real fermion for every element of `ι`. Even and odd refer to the total
parity of all fermions. The odd part is a Möbius covariant sector of the net of the even algebras,
with trace-class heat and conformal weight `1 / 2`.

## Main results

* `CftAnyons.exists_isMobiusSector_multipletOdd`: the sector, its heat and its weight.

## Implementation notes

The hypothesis on the representation of the net asks for one operator `s` on every copy. For two or
more fermions a rotation that mixes the copies preserves every localised space and has another
implementer, so the hypothesis for all operators that move the localised spaces like `m` would hold
for no net.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

/-- The odd part of the fermions indexed by a finite nonempty set `ι` is a Möbius covariant sector
of conformal weight `1 / 2`. Let `(c, Ω)` be a Fock representation of the sum of the one-particle
spaces, `j` an even part and `j₁` an isometry of `K` onto the odd part. Let `A` be a local
Möbius-covariant net whose algebras are the even algebras of the arcs. Suppose that the operator of
a Möbius map `m` in its representation is the restriction of every `W` that fixes the vacuum and
intertwines the field with an operator `r` that acts on every copy by one operator `s`, where `s`
maps exactly the vectors localised in `S` to vectors localised in `m S`, for all `S`. Then there are
maps `π` of the operators on `H` to those on `K`, one for every proper arc, and a representation `V`
of the universal covering group of the Möbius group on `K`, such that `(π, V)` is an irreducible
Möbius covariant sector of `A` with positive energy, `V` has trace-class heat, and the least weight
of `V` is `1 / 2`. On the generators the representation is the restriction of the products of two
fields. Nothing is said here on other sectors. `module: multiplet-odd-sector.odd` -/
theorem exists_isMobiusSector_multipletOdd (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F H K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I))
    (hU : ∀ (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
      (s : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (r : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        s x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      (∀ x i, r x i = s (x i)) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (V : mobiusCover →* unitary (K →L[ℂ] K)),
      A.IsMobiusSector π V ∧ HasTraceClassHeat V ∧ HasConformalWeight V (1 / 2) ∧
      ∀ I : ProperArc, ∀ f ∈ majoranaMultipletSpace ι I, ∀ g ∈ majoranaMultipletSpace ι I, ∀ x,
        j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
          c f (c g (j₁ x)) := by
  obtain ⟨v, hneg, hcont, hsupp, hrot⟩ := exists_spinor_mobius
  obtain ⟨e, he⟩ := exists_hilbertBasis_multiplet ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨π, T, -, h₁, h₂, h₃, -, h₄⟩ :=
    (isFermionicLocalisation_majoranaMultipletSpace ι).exists_isMobiusSector_odd
      (v.unitaryPiLp ι)
      (ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ congr($hneg (x i)))
      (fun x ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hcont (x i)))
      (fun g S x ↦ forall_congr' fun i ↦ hsupp g S (x i)) e
      (E := fun k ↦ (k.1 : ℝ) + 1 / 2) (fun k ↦ by positivity)
      (fun θ g hg k ↦ by
        rw [he k.1 k.2]
        refine PiLp.ext fun i ↦ ?_
        rw [MonoidHom.unitaryPiLp_apply]
        by_cases hi : i = k.2
        · subst hi; simpa using hrot θ g hg k.1
        · simp [hi])
      (fun t ht ↦ summable_exp_neg_sum_half_integer_multiplet ι ht) (k₀ := (0, i₀))
      (fun k ↦ by simp) hc hj hj₁ hA
      (fun g W hW hWc ↦ hU g (v g) _ W (hsupp g) (fun _ _ ↦ rfl) hW hWc)
  exact ⟨π, T, h₁, h₂, by simpa using h₃, h₄⟩

end CftAnyons
