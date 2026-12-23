/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermionModes
public import CftAnyons.Defs.Virasoro
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Virasoro relations of the quadratic operators of one real fermion

The operators `L n` of the modes of one real fermion satisfy the Virasoro relations with the central
element `1 / 2`, for half-integer and for integer modes. The commutator with a mode is a multiple of
one mode. If the mode `k` is adjoint to the mode of opposite energy, then `L n` is adjoint to
`L (-n)`. The sums of the operators of `N` families of modes that anticommute with each other
satisfy the relations with the central element `N / 2`.

This is a statement on linear maps of a vector space. Nothing is said on a net of algebras.
-/

@[expose] public section

namespace CftAnyons.IsFermionModes

attribute [local instance] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ε : ℤ} {ψ : ℤ → Module.End ℂ V}

/-- The commutator of `L m` with the mode `k`, of energy `k + ε / 2`, is
`-(m / 2 + k + ε / 2)` times the mode `k + m`. `module: fermion-virasoro.mode` -/
theorem lie_virasoro_mode (hψ : IsFermionModes ε ψ) (m k : ℤ) :
    ⁅hψ.virasoro m, ψ k⁆ = -((m : ℂ) / 2 + (k + ε / 2)) • ψ (k + m) := by
  sorry

/-- The operators `L n` of one real fermion satisfy the Virasoro relations with the central element
`1 / 2`. `module: fermion-virasoro.relations` -/
theorem isVirasoro (hψ : IsFermionModes ε ψ) :
    IsVirasoro ℂ hψ.virasoro ((2 : ℂ)⁻¹ • (1 : Module.End ℂ V)) := by
  sorry

/-- If all modes of positive energy map `Ω` to zero, then `L n` maps `Ω` to zero for `n ≥ 1`, and
`Ω` is an eigenvector of `L 0`, with the eigenvalue `0` for half-integer and `1 / 16` for integer
energies. For half-integer energies `L (-1)` maps `Ω` to zero too.
`module: fermion-virasoro.vacuum` -/
theorem virasoro_vacuum (hψ : IsFermionModes ε ψ) {Ω : V}
    (hΩ : ∀ k : ℤ, 0 < 2 * k + ε → ψ k Ω = 0) :
    (∀ n : ℤ, 1 ≤ n → hψ.virasoro n Ω = 0) ∧
      hψ.virasoro 0 Ω = (if Even ε then (16 : ℂ)⁻¹ else 0) • Ω ∧
      (Odd ε → hψ.virasoro (-1) Ω = 0) := by
  have key (n : ℤ) (h : ∀ k : ℤ, n < 2 * k + ε → 0 < 2 * k + ε) :
      (∑ᶠ k : ℤ, if n < 2 * k + ε then
        (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k Ω) else 0) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
    split_ifs with hk
    · rw [hΩ k (h k hk), map_zero, smul_zero]
    · rfl
  refine ⟨fun n hn ↦ ?_, ?_, fun ho ↦ ?_⟩
  · rw [hψ.virasoro_apply, key n fun k hk ↦ by omega]
    simp [show n ≠ 0 by omega]
  · rw [hψ.virasoro_apply, key 0 fun k hk ↦ hk]
    simp
  · obtain ⟨m, rfl⟩ := ho
    rw [hψ.virasoro_apply, key (-1) fun k hk ↦ by omega]
    simp

/-- The sums of the operators `L n` of `N` real fermions, whose modes anticommute with each other,
satisfy the Virasoro relations with the central element `N / 2`. `module: fermion-virasoro.sum` -/
theorem isVirasoro_sum {ι : Type*} [Fintype ι] {ε : ι → ℤ} {ψ : ι → ℤ → Module.End ℂ V}
    (hψ : ∀ i, IsFermionModes (ε i) (ψ i))
    (hanti : ∀ i i', i ≠ i' → ∀ j k, ψ i j * ψ i' k + ψ i' k * ψ i j = 0) :
    IsVirasoro ℂ (fun n ↦ ∑ i, (hψ i).virasoro n)
      (((Fintype.card ι : ℂ) / 2) • (1 : Module.End ℂ V)) := by
  sorry

/-- If the mode `k` and the mode of the opposite energy are adjoint to each other, then so are `L n`
and `L (-n)`. `module: fermion-virasoro.adjoint` -/
theorem inner_virasoro_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ψ : ℤ → Module.End ℂ V} (hψ : IsFermionModes ε ψ)
    (h : ∀ k v w, inner ℂ (ψ k v) w = inner ℂ v (ψ (-k - ε) w)) (n : ℤ) (v w : V) :
    inner ℂ (hψ.virasoro n v) w = inner ℂ v (hψ.virasoro (-n) w) := by
  have h₁ : inner ℂ (∑ᶠ k : ℤ, if n < 2 * k + ε then
      (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k v) else 0) w =
      ∑ᶠ k : ℤ, inner ℂ (if n < 2 * k + ε then
        (((2 * k + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - k) (ψ k v) else 0) w :=
    ((innerₛₗ ℂ).flip w).toAddMonoidHom.map_finsum (hψ.finite_support n v)
  have h₂ : inner ℂ v (∑ᶠ k : ℤ, if -n < 2 * k + ε then
      (((2 * k + ε - -n : ℤ) : ℂ) / 2) • ψ (-n - ε - k) (ψ k w) else 0) =
      ∑ᶠ k : ℤ, inner ℂ v (if -n < 2 * k + ε then
        (((2 * k + ε - -n : ℤ) : ℂ) / 2) • ψ (-n - ε - k) (ψ k w) else 0) :=
    (innerₛₗ ℂ v).toAddMonoidHom.map_finsum (hψ.finite_support (-n) w)
  rw [hψ.virasoro_apply, hψ.virasoro_apply, inner_add_left, inner_add_right, h₁, h₂]
  congr 1
  · rw [← finsum_comp_equiv (Equiv.addRight n)]
    have key (k : ℤ) : inner ℂ (if n < 2 * (k + n) + ε then
          (((2 * (k + n) + ε - n : ℤ) : ℂ) / 2) • ψ (n - ε - (k + n)) (ψ (k + n) v) else 0) w =
        inner ℂ v (if -n < 2 * k + ε then
          (((2 * k + ε - -n : ℤ) : ℂ) / 2) • ψ (-n - ε - k) (ψ k w) else 0) := by
      by_cases hk : -n < 2 * k + ε
      · rw [ite_eq_left (by omega), ite_eq_left hk, inner_smul_left, inner_smul_right, h, h,
          show -(n - ε - (k + n)) - ε = k by ring, show -(k + n) - ε = -n - ε - k by ring,
          show (2 * (k + n) + ε - n : ℤ) = 2 * k + ε - -n by ring, map_div₀, map_intCast,
          show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
      · rw [ite_eq_right (by omega), ite_eq_right hk, inner_zero_left, inner_zero_right]
    exact finsum_congr key
  · by_cases hn : n = 0 ∧ Even ε
    · rw [ite_eq_left hn, ite_eq_left (by simpa using hn), inner_smul_left, inner_smul_right,
        map_inv₀, show (starRingEnd ℂ) 16 = 16 from map_ofNat _ 16]
    · rw [ite_eq_right hn, ite_eq_right (by simpa using hn), zero_smul, zero_smul, inner_zero_left,
        inner_zero_right]

end CftAnyons.IsFermionModes
