/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.SplitProperty
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.StandardSubspaceNonzero
import CftAnyons.Results.Nets.LocalisedEvenIndex
import CftAnyons.Results.Nets.MajoranaMultiplet
import CftAnyons.Results.Nets.SplitRotation

/-!
# The even part of the real free fermion has the split property

The localised one-particle vectors of the real fermion form a fermionic standard localisation. For
an arc `J` compactly inside an arc `I` there is a real rotation that separates the vectors of `J`
from those of the complementary arc of `I`. So the split property of the even algebras of such a
localisation applies.

## Main results

- `CftAnyons.hasSplitProperty_of_evenAlgebra_majoranaSpace`: the split property.
-/

@[expose] public section

namespace CftAnyons

universe u

/-- **The split property of the even part of the real free fermion**: a circle net whose arc
algebras are the even algebras of the localised one-particle vectors has the split property.
`module: majorana-split.split` -/
theorem hasSplitProperty_of_evenAlgebra_majoranaSpace
    {F H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    A.HasSplitProperty := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := (ell2Basis ℕ).nontrivial
  exact isFermionicLocalisation_majoranaSpace.hasSplitProperty (ell2Basis ℕ) (fun I J hJI ↦
    let ⟨R, hRI, hRJ, hR⟩ := exists_split_rotation hJI
    ⟨R, hRI, hRJ, hR ℕ (ell2Basis ℕ)⟩) hc hj hA

end CftAnyons
