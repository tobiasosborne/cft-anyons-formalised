/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalMobiusNet
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-! # Duality for Möbius covariant families of standard subspaces -/

@[expose] public section

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **One-particle Haag duality.** Let `K` be an isotone and local family of standard subspaces on
the proper arcs, covariant under a strongly continuous representation of the Möbius group with
positive rotation energy. Then the subspace of the complementary arc is the symplectic complement.
`module: standard-net-duality.main` -/
theorem standardSubspace_compl_eq_symplComp {U : PSL →* unitary (H →L[ℂ] H)}
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    {K : ProperArc → StandardSubspace H}
    (hmono : ∀ I J : ProperArc, I ≤ J → (K I).toClosedSubmodule ≤ (K J).toClosedSubmodule)
    (hcov : ∀ (g : PSL) (I : ProperArc), ∀ x ∈ (K I).toClosedSubmodule,
      (U g : H →L[ℂ] H) x ∈ (K (g • I)).toClosedSubmodule)
    (hloc : ∀ I : ProperArc, (K I.compl).toClosedSubmodule ≤ (K I).symplComp.toClosedSubmodule)
    (I : ProperArc) : K I.compl = (K I).symplComp := by
  sorry

end CftAnyons
