/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RationalVacuumNet
public import CftAnyons.Defs.TwoIntervalIndex

/-!
# Completely rational local Möbius-covariant nets

Complete rationality in the sense of Kawahigashi, Longo and Müger, arXiv:math/9903104v2,
Definition 8, with the index of one pair of arcs: strong additivity, the split property and finite
two-interval index. Uniqueness of the vacuum is not part of it. Haag duality on the circle is not
part of it either, because every local Möbius-covariant net has it: `LocalMobiusNet.isHaagDual`.
`IsCompletelyRationalVacuumNet` is a different notion, the list of hypotheses of L94 on a net with
rotations and a heat.
-/

@[expose] public section

open Set

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Some pair of bounded arcs with disjoint closures has finite index: the algebra of the two arcs
has finite index in their dual algebra. The dual algebra is that of the line, with bounded arcs
only. The trivial net is an example, `trivialMobiusNet_isCompletelyRational`.
`db: circle-net-one-pair-finite-index` -/
def CircleNet.HasFiniteIndexPair (A : CircleNet H) : Prop :=
  ∃ I₁ I₂ : ProperArc, I₁.IsBounded ∧ I₂.IsBounded ∧
    Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))) ∧
      HasFiniteIndex (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂)

/-- Finite index for all pairs of arcs gives it for one pair.
`db: circle-net-one-pair-finite-index` -/
theorem CircleNet.HasFiniteTwoIntervalIndex.hasFiniteIndexPair {A : CircleNet H}
    (h : A.HasFiniteTwoIntervalIndex) : A.HasFiniteIndexPair := by
  have h₁ := ProperArc.isBounded_ofIoo 0 1 one_pos
  have h₂ := ProperArc.isBounded_ofIoo 2 3 (by norm_num)
  have hd : Disjoint (closure (ProperArc.ofIoo 0 1 one_pos : Set (OnePoint ℝ)))
      (closure (ProperArc.ofIoo 2 3 (by norm_num) : Set (OnePoint ℝ))) := by
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, ProperArc.closure_image_coe_Ioo one_pos,
      ProperArc.closure_image_coe_Ioo (by norm_num), disjoint_image_iff OnePoint.coe_injective]
    exact Set.disjoint_left.2 fun x hx hy ↦ by linarith [hx.2, hy.1]
  exact ⟨_, _, h₁, h₂, hd, h _ _ h₁ h₂ hd⟩

/-- Complete rationality of a local Möbius-covariant net as Kawahigashi, Longo and Müger define it,
with the index of one pair of arcs. The trivial net is an example,
`trivialMobiusNet_isCompletelyRational`. `db: completely-rational-mobius-net` -/
structure LocalMobiusNet.IsCompletelyRational (A : LocalMobiusNet H) : Prop where
  /-- The net on the circle is strongly additive. -/
  additive : A.toCircleNet.IsStronglyAdditive
  /-- The net on the circle has the split property. -/
  split : A.toCircleNet.HasSplitProperty
  /-- Some pair of bounded arcs with disjoint closures has finite index. -/
  index : A.toCircleNet.HasFiniteIndexPair

/-- The trivial net is completely rational. `db: completely-rational-mobius-net` -/
theorem trivialMobiusNet_isCompletelyRational : trivialMobiusNet.IsCompletelyRational where
  additive := trivialCircleNet_isRationalVacuumNet.additive
  split := trivialCircleNet_isRationalVacuumNet.split
  index := trivialCircleNet_hasFiniteTwoIntervalIndex.hasFiniteIndexPair

end CftAnyons
