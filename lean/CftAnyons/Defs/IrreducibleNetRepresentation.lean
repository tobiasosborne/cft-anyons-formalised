/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CovariantSector

/-!
# Irreducible locally normal representations of a net on the circle

This is the class of representations over which a list of sectors is complete. A representation is
one normal unital star homomorphism for every proper arc of the circle, and nested arcs agree.
Covariance, positivity of an energy, separability of the space and unitary equivalence with the
vacuum on an arc are not part of the notion.
-/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons.CircleNet

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An irreducible representation of the net `A`: a locally normal family on all proper arcs, on a
nonzero Hilbert space `K`, such that only the scalars commute with all represented observables.
`db: irreducible-net-representation` -/
structure IsIrreducibleRep (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) :
    Prop where
  /-- The space is not zero. `db: irreducible-net-representation` -/
  nontrivial : Nontrivial K
  /-- A compatible family of normal representations, one for every proper arc.
  `db: irreducible-net-representation` -/
  family : A.IsLocallyNormalFamily univ π
  /-- Operators that commute with all represented observables are scalars.
  `db: irreducible-net-representation` -/
  irreducible : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1

/-- The vacuum representation of an irreducible net. `db: irreducible-net-representation` -/
theorem IsIrreducible.isIrreducibleRep {A : CircleNet H} (hA : A.IsIrreducible) :
    A.IsIrreducibleRep fun _ a ↦ a where
  nontrivial := ⟨A.vacuum, 0, fun h ↦ by simpa [h] using A.vacuum_norm⟩
  family := A.isLocallyNormalFamily_id univ
  irreducible T hT := by
    obtain ⟨z, hz⟩ := hA (a := T) (mem_centralizer_iff.2 fun a ha ↦ by
      obtain ⟨I, hI⟩ := mem_iUnion.1 ha
      exact (hT I a hI).symm)
    exact ⟨z, hz.symm⟩

/-- An irreducible covariant sector is an irreducible representation, if one forgets its rotations
and its heat. `db: irreducible-net-representation` -/
theorem IsCovariantSector.isIrreducibleRep {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)} {X : K →L[ℂ] K}
    {spin : ℝ} (h : A.IsCovariantSector R π U X spin) : A.IsIrreducibleRep π :=
  ⟨h.nontrivial, h.family, h.irreducible⟩

end CftAnyons.CircleNet
