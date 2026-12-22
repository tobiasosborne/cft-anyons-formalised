/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NormalMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Inclusions of von Neumann algebras of finite index

Finite index of an inclusion `N ⊆ M` in the sense of the Pimsner-Popa inequality: a conditional
expectation `E` of `M` onto `N` dominates a positive multiple of the identity. This is the
definition of Kawahigashi, Longo and Müger. No value of an index is defined.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `E` is a normal conditional expectation of the von Neumann algebra `M` onto the subalgebra `N`:
on `M` it is linear, positive, normal and `N`-bimodular, it has values in `N` and it fixes `N`. Its
values off `M` carry no meaning. That it preserves adjoints follows from positivity and linearity
and is a field for convenience. `db: normal-expectation` -/
structure IsNormalExpectation (N M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) :
    Prop where
  /-- `N` is a subalgebra of `M`. -/
  le : N ≤ M
  /-- The values lie in `N`. -/
  mem : ∀ x ∈ M, E x ∈ N
  /-- `E` is additive on `M`. -/
  map_add : ∀ x ∈ M, ∀ y ∈ M, E (x + y) = E x + E y
  /-- `E` is complex linear on `M`. -/
  map_smul : ∀ z : ℂ, ∀ x ∈ M, E (z • x) = z • E x
  /-- `E` preserves adjoints on `M`. -/
  map_star : ∀ x ∈ M, E (star x) = star (E x)
  /-- `E` is positive on `M`. -/
  nonneg : ∀ x ∈ M, 0 ≤ x → 0 ≤ E x
  /-- `E` fixes `N`. -/
  of_mem : ∀ b ∈ N, E b = b
  /-- `E` is a map of `N`-bimodules. -/
  bimodule : ∀ b ∈ N, ∀ x ∈ M, ∀ c ∈ N, E (b * x * c) = b * E x * c
  /-- `E` is normal on `M`. -/
  normal : IsNormalOn (M : Set (H →L[ℂ] H)) E

/-- The inclusion `N ⊆ M` has finite index: some normal conditional expectation `E` of `M` onto `N`
satisfies the Pimsner-Popa inequality `c x ≤ E x` for all `x ≥ 0` in `M`, with a constant `c > 0`.
`db: finite-index` -/
def HasFiniteIndex (N M : VonNeumannAlgebra H) : Prop :=
  ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalExpectation N M E ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M, 0 ≤ x → c • x ≤ E x

/-- `m` is a one-element basis of `M` over `N` for the expectation `E`: it is normalised, and every
`x` in `M` is recovered from its coefficient `E(m* x)`. `db: one-element-basis` -/
structure IsExpectationBasis (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (m : H →L[ℂ] H) : Prop where
  /-- The basis element lies in `M`. -/
  mem : m ∈ M
  /-- The basis element is normalised. -/
  unit : E (star m * m) = 1
  /-- Every element of `M` is a multiple of the basis element, with its coefficient in `N`. -/
  expand : ∀ x ∈ M, m * E (star m * x) = x

/-- The identity is a normal conditional expectation of `M` onto itself.
`db: normal-expectation` -/
theorem isNormalExpectation_id (M : VonNeumannAlgebra H) : IsNormalExpectation M M id where
  le := le_rfl
  mem _ h := h
  map_add _ _ _ _ := rfl
  map_smul _ _ _ := rfl
  map_star _ _ := rfl
  nonneg _ _ h := h
  of_mem _ _ := rfl
  bimodule _ _ _ _ _ _ := rfl
  normal := .id _

/-- The equality inclusion has finite index. `db: finite-index` -/
theorem HasFiniteIndex.refl (M : VonNeumannAlgebra H) : HasFiniteIndex M M :=
  ⟨id, isNormalExpectation_id M, 1, one_pos, fun x _ _ ↦ by simp⟩

/-- The unit is a one-element basis of the equality inclusion. `db: one-element-basis` -/
theorem isExpectationBasis_one (M : VonNeumannAlgebra H) : IsExpectationBasis M id 1 where
  mem := one_mem M
  unit := by simp
  expand x _ := by simp

/-- The scalars have infinite index in a von Neumann algebra with infinitely many orthogonal
nonzero projections. So finite index is a restriction. `db: finite-index` -/
theorem not_hasFiniteIndex_of_forall_scalar {N M : VonNeumannAlgebra H}
    (hN : ∀ b ∈ N, ∃ z : ℂ, b = z • 1) (p : ℕ → H →L[ℂ] H) (hp : ∀ n, p n ∈ M)
    (hproj : ∀ n, IsStarProjection (p n)) (h₀ : ∀ n, p n ≠ 0)
    (horth : ∀ m n, m ≠ n → p m * p n = 0) : ¬HasFiniteIndex N M := by
  rintro ⟨E, hE, c, hc, hb⟩
  choose z hz using fun n ↦ hN _ (hE.mem _ (hp n))
  -- the value of `E` on each projection is at least `c`
  have hcz (n : ℕ) : c ≤ (z n).re := by
    obtain ⟨ξ, hξ⟩ := DFunLike.ne_iff.1 (h₀ n)
    have hη : p n (p n ξ) = p n ξ := congr($((hproj n).isIdempotentElem.eq) ξ)
    have h := (le_def.1 (hb _ (hp n) (hproj n).nonneg)).re_inner_nonneg_left (p n ξ)
    have hpos : 0 < ‖p n ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
    have h' : c * ‖p n ξ‖ ^ 2 ≤ (z n).re * ‖p n ξ‖ ^ 2 := by
      rw [hz n] at h
      simpa [hη, inner_sub_left, inner_smul_left, RCLike.real_smul_eq_coe_smul (K := ℂ) c,
        ← Complex.ofReal_pow, -Complex.coe_smul] using h
    exact le_of_mul_le_mul_right h' hpos
  have hsum (k : ℕ) : IsStarProjection (∑ n ∈ Finset.range k, p n) ∧
      ∀ m, k ≤ m → (∑ n ∈ Finset.range k, p n) * p m = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      refine ⟨ih.1.add (hproj k) (ih.2 k le_rfl), fun m hm ↦ ?_⟩
      rw [add_mul, ih.2 m (by omega), horth k m (by omega), add_zero]
  have hmem (k : ℕ) : ∑ n ∈ Finset.range k, p n ∈ M := sum_mem fun n _ ↦ hp n
  have hE_sum (k : ℕ) : E (∑ n ∈ Finset.range k, p n) = (∑ n ∈ Finset.range k, z n) • 1 := by
    induction k with
    | zero => simpa using hE.of_mem 0 (zero_mem N)
    | succ k ih =>
      rw [Finset.sum_range_succ, hE.map_add _ (hmem k) _ (hp k), ih, hz k, Finset.sum_range_succ,
        add_smul]
  have hbound (k : ℕ) : k * c ≤ 1 := by
    obtain ⟨ξ, hξ⟩ := DFunLike.ne_iff.1 (h₀ 0)
    have hpos : 0 < ‖ξ‖ ^ 2 := by
      have : ξ ≠ 0 := fun h ↦ hξ (by simp [h])
      have := norm_pos_iff.2 this
      positivity
    have hE1 : E (1 - ∑ n ∈ Finset.range k, p n) = (1 - ∑ n ∈ Finset.range k, z n) • 1 := by
      have h := hE.map_add _ (sub_mem (one_mem M) (hmem k)) _ (hmem k)
      rw [sub_add_cancel, hE.of_mem 1 (one_mem N), hE_sum] at h
      rw [sub_smul, one_smul]
      exact eq_sub_of_add_eq h.symm
    have h := (nonneg_iff_isPositive.1 (hE.nonneg _ (sub_mem (one_mem M) (hmem k))
      (hsum k).1.one_sub.nonneg)).re_inner_nonneg_left ξ
    rw [hE1] at h
    have h' : (∑ n ∈ Finset.range k, (z n).re) * ‖ξ‖ ^ 2 ≤ 1 * ‖ξ‖ ^ 2 := by
      simpa [inner_smul_left, ← Complex.ofReal_pow, sub_mul] using h
    calc k * c = ∑ n ∈ Finset.range k, c := by simp
      _ ≤ ∑ n ∈ Finset.range k, (z n).re := Finset.sum_le_sum fun n _ ↦ hcz n
      _ ≤ 1 := le_of_mul_le_mul_right h' hpos
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  exact ((div_lt_iff₀ hc).1 hk).not_ge (hbound k)

end CftAnyons
