/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Group.Int.Even
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel

/-!
# The modes of one real fermion and their quadratic operators

Modes of one real fermion are linear maps `ψ k`, `k : ℤ`, of a complex vector space `V`. The mode
`ψ k` lowers the energy by `k + ε / 2` with a fixed integer `ε`. An odd `ε` gives half-integer
energies, an even `ε` integer energies. The modes satisfy the canonical anticommutation relations,
and on every vector all modes of high energy vanish. So the quadratic operators below are finite
sums on every vector, and no topology is needed.

## Main definitions

* `CftAnyons.IsFermionModes`: the anticommutation relations and local finiteness.
* `CftAnyons.IsFermionModes.virasoro`: the operators `L n`.
-/

@[expose] public section

namespace CftAnyons

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ε : ℤ} {ψ : ℤ → Module.End ℂ V}

/-- The linear maps `ψ k` are the modes of one real fermion with energies `k + ε / 2`: they satisfy
the canonical anticommutation relations, and every vector is mapped to zero by `ψ k` for all large
`k`. `db: fermion-modes` -/
structure IsFermionModes (ε : ℤ) (ψ : ℤ → Module.End ℂ V) : Prop where
  /-- The anticommutator of two modes is one if their energies add up to zero, and zero
  otherwise. -/
  anticomm : ∀ j k : ℤ, ψ j * ψ k + ψ k * ψ j = if j + k + ε = 0 then 1 else 0
  /-- Every vector is mapped to zero by the modes of high energy. -/
  eventually_zero : ∀ v : V, ∃ N : ℤ, ∀ k : ℤ, N ≤ k → ψ k v = 0

namespace IsFermionModes

/-- The sum that defines `L n` is finite on every vector. `db: fermion-virasoro-operators` -/
theorem finite_support (hψ : IsFermionModes ε ψ) (n : ℤ) (v : V) :
    (Function.support fun k : ℤ ↦ if n < 2 * k + ε then
      (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k v) else 0).Finite := by
  obtain ⟨N, hN⟩ := hψ.eventually_zero v
  refine (Set.finite_Icc (min N (-(|n| + |ε|))) N).subset fun k hk ↦ ?_
  rw [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
  have h₁ : k < N := by
    by_contra h
    exact hk.2 (by rw [hN k (not_lt.mp h), map_zero, smul_zero])
  have h₃ := neg_abs_le n
  have h₄ := le_abs_self ε
  have h₅ := abs_nonneg n
  have h₆ := abs_nonneg ε
  exact ⟨(min_le_right _ _).trans (by omega), h₁.le⟩

/-- The operators `L n` of the modes of one real fermion. On a vector `L n` is the finite sum of
`(2 k + ε - n) / 2 • ψ (n - ε - k) ψ k` over the `k` with `2 k + ε > n`, that is, over the pairs of
modes whose energies add up to `n`, with the larger energy on the right. For even `ε` the constant
`1 / 16` is added to `L 0`. The relation `⁅L 1, L (-1)⁆ = 2 • L 0` fixes this constant.
`db: fermion-virasoro-operators` -/
noncomputable def virasoro (hψ : IsFermionModes ε ψ) (n : ℤ) : Module.End ℂ V where
  toFun v := (∑ᶠ k : ℤ, if n < 2 * k + ε then
      (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k v) else 0) +
    (if n = 0 ∧ Even ε then (16 : ℂ)⁻¹ else 0) • v
  map_add' v w := by
    have h (k : ℤ) : (if n < 2 * k + ε then
        (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k (v + w)) else 0) =
        (if n < 2 * k + ε then (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k v) else 0) +
        if n < 2 * k + ε then (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k w) else 0 := by
      split_ifs <;> simp
    rw [finsum_congr h, finsum_add_distrib (hψ.finite_support n v) (hψ.finite_support n w),
      smul_add]
    abel
  map_smul' z v := by
    have h (k : ℤ) : (if n < 2 * k + ε then
        (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k (z • v)) else 0) =
        z • if n < 2 * k + ε then
          (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k v) else 0 := by
      split_ifs
      · rw [map_smul, map_smul, smul_comm]
      · rw [smul_zero]
    rw [finsum_congr h, ← smul_finsum' z (hψ.finite_support n v), RingHom.id_apply, smul_add,
      smul_comm z (if n = 0 ∧ Even ε then (16 : ℂ)⁻¹ else 0) v]

/-- The operator `L n` on a vector. `db: fermion-virasoro-operators` -/
theorem virasoro_apply (hψ : IsFermionModes ε ψ) (n : ℤ) (v : V) :
    hψ.virasoro n v = (∑ᶠ k : ℤ, if n < 2 * k + ε then
        (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k v) else 0) +
      (if n = 0 ∧ Even ε then (16 : ℂ)⁻¹ else 0) • v := rfl

end IsFermionModes

end CftAnyons
