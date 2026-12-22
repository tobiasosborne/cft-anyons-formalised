/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
import CftAnyons.Results.Fermion.EvenDuality
import CftAnyons.Results.Nets.MajoranaOneParticle

/-!
# Haag duality of the even part of the real free fermion
-/

@[expose] public section

open Set OnePoint

namespace CftAnyons

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- The space of a proper arc is a standard subspace. -/
private theorem exists_standardSubspace_arc (I : ProperArc) :
    ∃ K : StandardSubspace (lp (fun _ : ℕ ↦ ℂ) 2),
      K.toClosedSubmodule = majoranaSpace (I : Set (OnePoint ℝ)) :=
  exists_standardSubspace_majoranaSpace (I.isOpen.interior_eq.symm ▸ I.isConnected.nonempty)
    I.property.2.2

/-- **Haag duality** of the even part of the real free fermion.
`module: majorana-duality.haag` -/
theorem isHaagDual_of_algebras_eq (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    A.IsHaagDual := by
  intro I
  obtain ⟨K, hK⟩ := exists_standardSubspace_arc I
  have h := evenAlgebra_commutant hc hj K
  rw [hK, majoranaSpace_arc_orthogonal] at h
  rw [hA, hA]
  exact h.symm

end CftAnyons
