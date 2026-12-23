/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The one-particle space of two branches of the real fermion

Two copies of `ℓ²(ℕ)` hold the one-particle vectors of two real antiperiodic functions on the
circle. The first copy carries the complex conjugate vectors, so the rotations with positive energy
move the points of the circle in opposite directions on the two copies.
-/

@[expose] public section

namespace CftAnyons

/-- The one-particle space of two branches: the orthogonal sum of two copies of `ℓ²(ℕ)`.
`db: two-branch-one-particle` -/
abbrev TwoBranchL2 := WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)

/-- The one-particle vectors of two branches that are localised in the set `S` of points of the
circle: the conjugate of the first component and the second component are one-particle vectors
localised in `S`. `db: two-branch-space` -/
noncomputable def twoBranchSpace (S : Set (OnePoint ℝ)) : ClosedSubmodule ℝ TwoBranchL2 where
  carrier := {p | star p.fst ∈ majoranaSpace S ∧ p.snd ∈ majoranaSpace S}
  add_mem' hp hq := ⟨by
    rw [WithLp.add_fst, star_add]
    exact add_mem hp.1 hq.1, add_mem hp.2 hq.2⟩
  zero_mem' := ⟨by rw [WithLp.zero_fst, star_zero]; exact zero_mem _, zero_mem _⟩
  smul_mem' a p hp := ⟨by
    rw [WithLp.smul_fst, star_smul, star_trivial]
    exact (majoranaSpace S).smul_mem a hp.1, (majoranaSpace S).smul_mem a hp.2⟩
  isClosed' := by
    refine .inter ((majoranaSpace S).isClosed.preimage ?_) ((majoranaSpace S).isClosed.preimage ?_)
    · exact continuous_star.comp (WithLp.prod_continuous_ofLp 2 _ _).fst
    · exact (WithLp.prod_continuous_ofLp 2 _ _).snd

/-- Membership in the localised one-particle vectors of two branches. `db: two-branch-space` -/
theorem mem_twoBranchSpace {S : Set (OnePoint ℝ)} {p : TwoBranchL2} :
    p ∈ twoBranchSpace S ↔ star p.fst ∈ majoranaSpace S ∧ p.snd ∈ majoranaSpace S :=
  Iff.rfl

end CftAnyons
