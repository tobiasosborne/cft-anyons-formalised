/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MinimalProjection
public import Mathlib.Algebra.Star.Orthogonal

/-! # Projections of bounded rank in an operator algebra -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A sum of at most `r` pairwise orthogonal minimal projections. `db: rank-bounded-projection` -/
def HasRankLE (B : StarSubalgebra ℂ (H →L[ℂ] H)) (r : ℕ) (p : H →L[ℂ] H) : Prop :=
  ∃ k ≤ r, ∃ e : Fin k → (H →L[ℂ] H),
    (∀ i, IsMinimalProjection B (e i)) ∧ Pairwise (fun i j ↦ e i * e j = 0) ∧ p = ∑ i, e i

/-- A projection of bounded rank belongs to its stage algebra.
`db: rank-bounded-projection` -/
theorem HasRankLE.mem {B : StarSubalgebra ℂ (H →L[ℂ] H)} {r : ℕ} {p : H →L[ℂ] H}
    (hp : HasRankLE B r p) : p ∈ B := by
  obtain ⟨k, _, e, he, _, rfl⟩ := hp
  exact sum_mem fun i _ ↦ (he i).1

/-- A finite orthogonal sum of minimal projections is a projection.
`db: rank-bounded-projection` -/
theorem HasRankLE.isStarProjection {B : StarSubalgebra ℂ (H →L[ℂ] H)} {r : ℕ} {p : H →L[ℂ] H}
    (hp : HasRankLE B r p) : IsStarProjection p := by
  obtain ⟨k, _, e, he, ho, rfl⟩ := hp
  refine IsStarProjection.sum (fun i _ ↦ (he i).2.1) (fun i _ j _ hij ↦ ?_)
  exact ((he j).2.1.isSelfAdjoint.isStarOrtho_iff').mpr ⟨ho hij, ho hij.symm⟩

/-- The empty sum witnesses the rank bound for the zero projection.
`db: rank-bounded-projection` -/
theorem HasRankLE.zero (B : StarSubalgebra ℂ (H →L[ℂ] H)) (r : ℕ) : HasRankLE B r 0 :=
  ⟨0, Nat.zero_le _, Fin.elim0, (fun i ↦ i.elim0), fun {i} ↦ i.elim0, by simp⟩

end CftAnyons
