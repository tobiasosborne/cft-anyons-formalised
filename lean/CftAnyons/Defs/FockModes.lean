/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation

/-!
# The modes of a real fermion field

The half-integer modes of a real-linear field along a sequence of one-particle vectors, numbered by
the integers, and the subspace of the vectors that all modes of high energy map to zero.
-/

@[expose] public section

namespace CftAnyons

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The modes of a real-linear field `c` along the vectors `e 0, e 1, …`. For `n ≥ 0` the mode `n`
is the annihilation part of `c` at `e n` and the mode `-n - 1` is the creation part at `e n`. If
`e n` has the energy `n + 1 / 2`, then the mode `k` lowers the energy by `k + 1 / 2`.
`db: field-mode` -/
noncomputable def fieldMode (c : h →ₗ[ℝ] (F →L[ℂ] F)) (e : ℕ → h) : ℤ → (F →L[ℂ] F)
  | Int.ofNat n => fieldAnnihilation c (e n)
  | Int.negSucc n => fieldCreation c (e n)

/-- The mode of a natural number is an annihilation operator. `db: field-mode` -/
@[simp] theorem fieldMode_natCast (c : h →ₗ[ℝ] (F →L[ℂ] F)) (e : ℕ → h) (n : ℕ) :
    fieldMode c e n = fieldAnnihilation c (e n) := rfl

/-- The mode of a negative number is a creation operator. `db: field-mode` -/
@[simp] theorem fieldMode_negSucc (c : h →ₗ[ℝ] (F →L[ℂ] F)) (e : ℕ → h) (n : ℕ) :
    fieldMode c e (Int.negSucc n) = fieldCreation c (e n) := rfl

/-- The subspace of the vectors `v` with `ψ k v = 0` for all large `k`. For the modes of a Fock
representation along a Hilbert basis these are the vectors of finite energy.
`db: finite-mode-space` -/
def finiteModeSpace (ψ : ℤ → F →L[ℂ] F) : Submodule ℂ F where
  carrier := {v | ∃ N : ℤ, ∀ k : ℤ, N ≤ k → ψ k v = 0}
  zero_mem' := ⟨0, fun k _ ↦ map_zero (ψ k)⟩
  add_mem' := by
    rintro v w ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun k hk ↦ by
      rw [map_add, hN k (le_of_max_le_left hk), hM k (le_of_max_le_right hk), add_zero]⟩
  smul_mem' := by
    rintro z v ⟨N, hN⟩
    exact ⟨N, fun k hk ↦ by rw [map_smul, hN k hk, smul_zero]⟩

/-- The defining property of the subspace. `db: finite-mode-space` -/
theorem mem_finiteModeSpace {ψ : ℤ → F →L[ℂ] F} {v : F} :
    v ∈ finiteModeSpace ψ ↔ ∃ N : ℤ, ∀ k : ℤ, N ≤ k → ψ k v = 0 := Iff.rfl

end CftAnyons
