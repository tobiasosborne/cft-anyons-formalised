/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Group.Center
public import Mathlib.Algebra.Group.Equiv.Defs

/-! # Centralizers and multiplicative equivalences -/

@[expose] public section

namespace Set

/-- A multiplicative equivalence sends the centralizer of a set onto the centralizer of its
image. -/
theorem image_centralizer {M N : Type*} [Mul M] [Mul N] (e : M ≃* N) (S : Set M) :
    e '' centralizer S = centralizer (e '' S) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  constructor
  · rintro ⟨z, hz, he⟩
    obtain rfl := e.injective he
    rintro _ ⟨a, ha, rfl⟩
    simpa only [map_mul] using congrArg e (hz a ha)
  · intro hx
    refine ⟨x, ?_, rfl⟩
    intro a ha
    apply e.injective
    simpa only [map_mul] using hx (e a) (mem_image_of_mem e ha)

/-- A set inside the bicommutant of `T` has its bicommutant there.
Auxiliary to `module: exponential-algebra-rules.mono`. -/
theorem centralizer_centralizer_subset {M : Type*} [Mul M] {S T : Set M}
    (h : S ⊆ centralizer (centralizer T)) :
    centralizer (centralizer S) ⊆ centralizer (centralizer T) := by
  simpa only [centralizer_centralizer_centralizer] using
    centralizer_subset (centralizer_subset h)

end Set
