/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocalMobiusNet

/-!
# Diffeomorphism covariant nets

Diffeomorphism covariance of a local Möbius-covariant net, Weiner, arXiv:math-ph/0507066v1,
Definition 2.1. A net with this property and `LocalMobiusNet.HasUniqueVacuum` is a local conformal
net in the sense of Kawahigashi and Longo, arXiv:math-ph/0201015v3, Section 2.1, axioms A to G.
-/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A local Möbius-covariant net is diffeomorphism covariant if its Möbius representation extends to
a projective representation `U` of the orientation-preserving diffeomorphisms of the circle that is
continuous along smooth families, implements the diffeomorphisms on the net, and commutes with the
algebra of an arc whose points `g` fixes. An element of `circleDiffeoGroup` is determined by its
action, so in the last clause there is at most one `g` for each `m`.
`db: diffeomorphism-covariant-net` -/
def LocalMobiusNet.IsDiffeomorphismCovariant (A : LocalMobiusNet H) : Prop :=
  ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
    LocalImplementers A.toCircleNet circleDiffeoGroup U ∧ IsProjectivelyContinuous U ∧
    (∀ (g : circleDiffeoGroup) (I : ProperArc), (∀ p ∈ (I : Set (OnePoint ℝ)), g.val p = p) →
      (U g : H →L[ℂ] H) ∈ (A.algebras I).commutant) ∧
    ∀ m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ, ∃ g : circleDiffeoGroup,
      (∀ p, g.val p = m • p) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (U g : H →L[ℂ] H) = z • (A.U m : H →L[ℂ] H)

end CftAnyons
