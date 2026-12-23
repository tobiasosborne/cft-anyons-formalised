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

/-- The coefficient of `ψ (n - ε - k) * ψ k` in `L n`. -/
private noncomputable def weight (ε n k : ℤ) : ℂ := ((max (2 * k + ε - n) 0 : ℤ) : ℂ) / 2

private theorem weight_eq_zero {ε n k : ℤ} (h : 2 * k + ε ≤ n) : weight ε n k = 0 := by
  rw [weight, max_eq_right (by omega), Int.cast_zero, zero_div]

private theorem weight_smul_eq (ε n k : ℤ) (x : V) :
    weight ε n k • x = if n < 2 * k + ε then (((2 * k + ε - n : ℤ) : ℂ) / 2) • x else 0 := by
  split_ifs with h
  · rw [weight, max_eq_left (by omega)]
  · rw [weight_eq_zero (not_lt.mp h), zero_smul]

private theorem virasoro_apply_weight (hψ : IsFermionModes ε ψ) (n : ℤ) (v : V) :
    hψ.virasoro n v = (∑ᶠ k : ℤ, weight ε n k • (ψ (n - ε - k) * ψ k) v) +
      (if n = 0 ∧ Even ε then (16 : ℂ)⁻¹ else 0) • v := by
  simp only [weight_smul_eq, mul_apply_eq_comp]
  exact hψ.virasoro_apply n v

/-- A family with coefficients that vanish for small and vectors that vanish for large indices is
finite. -/
private theorem finite_support_smul {g : ℤ → ℂ} {f : ℤ → V} (M N : ℤ)
    (hg : ∀ k, k ≤ M → g k = 0) (hf : ∀ k, N ≤ k → f k = 0) :
    (Function.support fun k ↦ g k • f k).Finite := by
  refine (Set.finite_Icc M N).subset fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  constructor
  · by_contra h
    exact hk (by rw [hg k (by omega), zero_smul])
  · by_contra h
    exact hk (by rw [hf k (by omega), smul_zero])

private theorem finite_support_weight (hψ : IsFermionModes ε ψ) (n : ℤ) (v : V) :
    (Function.support fun k ↦ weight ε n k • (ψ (n - ε - k) * ψ k) v).Finite := by
  obtain ⟨N, hN⟩ := hψ.eventually_zero v
  refine finite_support_smul (min (n - ε) 0 - |n - ε|) N (fun k hk ↦ weight_eq_zero ?_)
    fun k hk ↦ by rw [mul_apply_eq_comp, hN k hk, map_zero]
  have := neg_abs_le (n - ε)
  have := abs_nonneg (n - ε)
  omega

/-- The commutator with `L n` may be taken term by term. -/
private theorem lie_virasoro_apply (hψ : IsFermionModes ε ψ) (T : Module.End ℂ V) (n : ℤ)
    (v : V) : ⁅T, hψ.virasoro n⁆ v =
      ∑ᶠ k : ℤ, weight ε n k • ⁅T, ψ (n - ε - k) * ψ k⁆ v := by
  have h₁ : (Function.support fun k ↦ T (weight ε n k • (ψ (n - ε - k) * ψ k) v)).Finite :=
    (hψ.finite_support_weight n v).subset fun k hk h ↦ hk (by simp only [h, map_zero])
  have h₂ : T (∑ᶠ k : ℤ, weight ε n k • (ψ (n - ε - k) * ψ k) v) =
      ∑ᶠ k : ℤ, T (weight ε n k • (ψ (n - ε - k) * ψ k) v) :=
    T.toAddMonoidHom.map_finsum (hψ.finite_support_weight n v)
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    hψ.virasoro_apply_weight, hψ.virasoro_apply_weight, map_add, map_smul, add_sub_add_right_eq_sub,
    h₂, ← finsum_sub_distrib h₁ (hψ.finite_support_weight n (T v))]
  refine finsum_congr fun k ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply, map_smul, smul_sub]
  rfl

private theorem lie_mode_mul (hψ : IsFermionModes ε ψ) (m k j : ℤ) :
    ⁅ψ k, ψ (m - ε - j) * ψ j⁆ =
      (if j = m + k then ψ j else 0) - if j = -ε - k then ψ (m - ε - j) else 0 := by
  have h₁ := hψ.anticomm (m - ε - j) k
  have h₂ := hψ.anticomm j k
  have h₃ : ⁅ψ k, ψ (m - ε - j) * ψ j⁆ = (ψ (m - ε - j) * ψ k + ψ k * ψ (m - ε - j)) * ψ j -
      ψ (m - ε - j) * (ψ j * ψ k + ψ k * ψ j) := by
    rw [Ring.lie_def]
    noncomm_ring
  rw [h₃, h₁, h₂]
  congr 1
  · by_cases h : j = m + k
    · rw [ite_eq_left h, ite_eq_left (by omega), one_mul]
    · rw [ite_eq_right h, ite_eq_right (by omega), zero_mul]
  · by_cases h : j = -ε - k
    · rw [ite_eq_left h, ite_eq_left (by omega), mul_one]
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

private theorem weight_sub_weight (ε m k : ℤ) :
    weight ε m (m + k) - weight ε m (-ε - k) = (m : ℂ) / 2 + (k + ε / 2) := by
  have h : max (2 * (m + k) + ε - m) 0 - max (2 * (-ε - k) + ε - m) 0 = 2 * k + ε + m := by omega
  rw [weight, weight, ← sub_div, ← Int.cast_sub, h]
  push_cast
  ring

/-- The commutator of `L m` with the mode `k`, of energy `k + ε / 2`, is
`-(m / 2 + k + ε / 2)` times the mode `k + m`. `module: fermion-virasoro.mode` -/
theorem lie_virasoro_mode (hψ : IsFermionModes ε ψ) (m k : ℤ) :
    ⁅hψ.virasoro m, ψ k⁆ = -((m : ℂ) / 2 + (k + ε / 2)) • ψ (k + m) := by
  refine LinearMap.ext fun v ↦ ?_
  have h₁ (j : ℤ) : weight ε m j • ⁅ψ k, ψ (m - ε - j) * ψ j⁆ v =
      (if j = m + k then weight ε m (m + k) • ψ (k + m) v else 0) -
        if j = -ε - k then weight ε m (-ε - k) • ψ (k + m) v else 0 := by
    rw [hψ.lie_mode_mul, LinearMap.sub_apply, smul_sub]
    congr 1
    · split_ifs with h
      · rw [h, add_comm m k]
      · simp
    · split_ifs with h
      · rw [h, show m - ε - (-ε - k) = k + m by ring]
      · simp
  have h₂ (a : ℤ) (x : V) : (Function.support fun j ↦ if j = a then x else 0).Finite :=
    (Set.finite_singleton a).subset fun j hj ↦ by
      by_contra h
      exact hj (ite_eq_right h)
  rw [← lie_skew, LinearMap.neg_apply, hψ.lie_virasoro_apply, finsum_congr h₁,
    finsum_sub_distrib (h₂ _ _) (h₂ _ _), finsum_eq_single _ (m + k) fun j hj ↦ ite_eq_right hj,
    finsum_eq_single _ (-ε - k) fun j hj ↦ ite_eq_right hj, ite_eq_left rfl, ite_eq_left rfl,
    ← sub_smul, weight_sub_weight, LinearMap.smul_apply, neg_smul]

/-- `L 0` counts the energy of `L n`. -/
private theorem lie_virasoro_zero (hψ : IsFermionModes ε ψ) (n : ℤ) :
    ⁅hψ.virasoro 0, hψ.virasoro n⁆ = -(n : ℂ) • hψ.virasoro n := by
  refine LinearMap.ext fun v ↦ ?_
  have h (k : ℤ) : weight ε n k • ⁅hψ.virasoro 0, ψ (n - ε - k) * ψ k⁆ v =
      -(n : ℂ) • weight ε n k • (ψ (n - ε - k) * ψ k) v := by
    have h₁ : ⁅hψ.virasoro 0, ψ (n - ε - k) * ψ k⁆ = -(n : ℂ) • (ψ (n - ε - k) * ψ k) := by
      have h₂ : ⁅hψ.virasoro 0, ψ (n - ε - k) * ψ k⁆ = ⁅hψ.virasoro 0, ψ (n - ε - k)⁆ * ψ k +
          ψ (n - ε - k) * ⁅hψ.virasoro 0, ψ k⁆ := by
        simp only [Ring.lie_def]
        noncomm_ring
      rw [h₂, hψ.lie_virasoro_mode, hψ.lie_virasoro_mode, add_zero, add_zero, smul_mul_assoc,
        mul_smul_comm, ← add_smul]
      congr 1
      push_cast
      ring
    rw [h₁, LinearMap.smul_apply, smul_comm]
  rw [hψ.lie_virasoro_apply, finsum_congr h, ← smul_finsum, LinearMap.smul_apply,
    hψ.virasoro_apply_weight, smul_add]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

/-- The defect of the Virasoro relation commutes with all modes. -/
private theorem lie_defect_mode (hψ : IsFermionModes ε ψ) (m n k : ℤ) :
    ⁅⁅hψ.virasoro m, hψ.virasoro n⁆ - ((m : ℂ) - n) • hψ.virasoro (m + n), ψ k⁆ = 0 := by
  rw [sub_lie, smul_lie, lie_lie, hψ.lie_virasoro_mode, hψ.lie_virasoro_mode,
    hψ.lie_virasoro_mode, lie_smul, lie_smul, hψ.lie_virasoro_mode, hψ.lie_virasoro_mode,
    show k + n + m = k + (m + n) by ring, show k + m + n = k + (m + n) by ring, smul_smul,
    smul_smul, smul_smul, ← sub_smul, ← sub_smul]
  convert zero_smul ℂ (ψ (k + (m + n))) using 2
  push_cast
  ring

/-- An operator that commutes with all modes commutes with all `L n`. -/
private theorem lie_virasoro_eq_zero (hψ : IsFermionModes ε ψ) {T : Module.End ℂ V}
    (hT : ∀ k, ⁅T, ψ k⁆ = 0) (n : ℤ) : ⁅T, hψ.virasoro n⁆ = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  have h (a b : ℤ) : ⁅T, ψ a * ψ b⁆ = 0 := by
    have h₁ : ⁅T, ψ a * ψ b⁆ = ⁅T, ψ a⁆ * ψ b + ψ a * ⁅T, ψ b⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    rw [h₁, hT, hT, zero_mul, mul_zero, add_zero]
  rw [hψ.lie_virasoro_apply, LinearMap.zero_apply]
  exact finsum_eq_zero_of_forall_eq_zero fun k ↦ by rw [h, LinearMap.zero_apply, smul_zero]

private theorem lie_virasoro_of_add_ne_zero (hψ : IsFermionModes ε ψ) {m n : ℤ}
    (hmn : m + n ≠ 0) :
    ⁅hψ.virasoro m, hψ.virasoro n⁆ = ((m : ℂ) - n) • hψ.virasoro (m + n) := by
  rw [← sub_eq_zero]
  set C := ⁅hψ.virasoro m, hψ.virasoro n⁆ - ((m : ℂ) - n) • hψ.virasoro (m + n) with hC
  have h₁ : ⁅hψ.virasoro 0, C⁆ = 0 := by
    rw [← lie_skew, hψ.lie_virasoro_eq_zero (hψ.lie_defect_mode m n), neg_zero]
  have h₂ : ⁅hψ.virasoro 0, C⁆ = -((m + n : ℤ) : ℂ) • C := by
    rw [hC, lie_sub, lie_smul, leibniz_lie, hψ.lie_virasoro_zero, hψ.lie_virasoro_zero,
      hψ.lie_virasoro_zero, smul_lie, lie_smul]
    push_cast
    module
  rw [h₂] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hmn))

/-- The coefficient in the commutator of `L m` with `L (-m)`: a quarter of the square of the
positive part. -/
private noncomputable def square (t : ℤ) : ℂ := ((max t 0 : ℤ) : ℂ) ^ 2 / 4

private theorem square_of_nonpos {t : ℤ} (h : t ≤ 0) : square t = 0 := by
  simp [square, max_eq_right h]

private theorem square_of_nonneg {t : ℤ} (h : 0 ≤ t) : square t = (t : ℂ) ^ 2 / 4 := by
  rw [square, max_eq_left h]

private theorem weight_neg_smul_lie (hψ : IsFermionModes ε ψ) (m k : ℤ) (v : V) :
    weight ε (-m) k • ⁅hψ.virasoro m, ψ (-m - ε - k) * ψ k⁆ v =
      square (2 * k + ε + m) • (ψ (-ε - k) * ψ k) v -
        square (2 * k + ε + m) • (ψ (-ε - (k + m)) * ψ (k + m)) v := by
  have h₁ : ⁅hψ.virasoro m, ψ (-m - ε - k) * ψ k⁆ = (((2 * k + ε + m : ℤ) : ℂ) / 2) •
      (ψ (-ε - k) * ψ k - ψ (-ε - (k + m)) * ψ (k + m)) := by
    have h₂ : ⁅hψ.virasoro m, ψ (-m - ε - k) * ψ k⁆ = ⁅hψ.virasoro m, ψ (-m - ε - k)⁆ * ψ k +
        ψ (-m - ε - k) * ⁅hψ.virasoro m, ψ k⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    rw [h₂, hψ.lie_virasoro_mode, hψ.lie_virasoro_mode, show -m - ε - k + m = -ε - k by ring,
      show -m - ε - k = -ε - (k + m) by ring, smul_mul_assoc, mul_smul_comm]
    push_cast
    module
  rw [h₁, LinearMap.smul_apply, LinearMap.sub_apply, smul_smul, ← smul_sub]
  congr 1
  rcases le_total (2 * k + ε + m) 0 with h | h
  · rw [square_of_nonpos h, weight_eq_zero (by omega), zero_mul]
  · rw [square_of_nonneg h, weight, sub_neg_eq_add, max_eq_left h]
    ring

private theorem finite_support_square (hψ : IsFermionModes ε ψ) (a : ℤ) (v : V) :
    (Function.support fun k ↦ square (2 * k + ε + a) • (ψ (-ε - k) * ψ k) v).Finite := by
  obtain ⟨N, hN⟩ := hψ.eventually_zero v
  refine finite_support_smul (-|ε + a|) N (fun k hk ↦ square_of_nonpos ?_)
    fun k hk ↦ by rw [mul_apply_eq_comp, hN k hk, map_zero]
  have := le_abs_self (ε + a)
  have := abs_nonneg (ε + a)
  omega

private theorem lie_virasoro_neg_apply (hψ : IsFermionModes ε ψ) (m : ℤ) (v : V) :
    ⁅hψ.virasoro m, hψ.virasoro (-m)⁆ v =
      ∑ᶠ k : ℤ, (square (2 * k + ε + m) - square (2 * k + ε + -m)) • (ψ (-ε - k) * ψ k) v := by
  let e : ℤ ≃ ℤ := Equiv.addRight m
  let f (k : ℤ) : V := square (2 * k + ε + -m) • (ψ (-ε - k) * ψ k) v
  have hf : (Function.support f).Finite := hψ.finite_support_square (-m) v
  have h₁ (k : ℤ) : square (2 * k + ε + m) • (ψ (-ε - (k + m)) * ψ (k + m)) v = f (e k) := by
    change _ = square (2 * (k + m) + ε + -m) • (ψ (-ε - (k + m)) * ψ (k + m)) v
    rw [show 2 * (k + m) + ε + -m = 2 * k + ε + m by ring]
  have h₂ : (Function.support fun k ↦ f (e k)).Finite := hf.preimage e.injective.injOn
  have h₃ (k : ℤ) : (square (2 * k + ε + m) - square (2 * k + ε + -m)) • (ψ (-ε - k) * ψ k) v =
      square (2 * k + ε + m) • (ψ (-ε - k) * ψ k) v - f k := sub_smul _ _ _
  rw [hψ.lie_virasoro_apply, finsum_congr fun k ↦ (hψ.weight_neg_smul_lie m k v).trans
    (congrArg _ (h₁ k)), finsum_sub_distrib (hψ.finite_support_square m v) h₂,
    finsum_comp_equiv e, finsum_congr h₃, finsum_sub_distrib (hψ.finite_support_square m v) hf]

private theorem square_sub_square {m : ℤ} (hm : 0 ≤ m) (p : ℤ) :
    square (p + m) - square (p + -m) - m * ((max p 0 : ℤ) : ℂ) = square (m - |p|) := by
  rcases le_total 0 p with hp | hp
  · rw [abs_of_nonneg hp, max_eq_left hp, square_of_nonneg (by omega : 0 ≤ p + m)]
    rcases le_total p m with h | h
    · rw [square_of_nonpos (by omega : p + -m ≤ 0), square_of_nonneg (by omega : 0 ≤ m - p)]
      push_cast
      ring
    · rw [square_of_nonneg (by omega : 0 ≤ p + -m), square_of_nonpos (by omega : m - p ≤ 0)]
      push_cast
      ring
  · rw [abs_of_nonpos hp, max_eq_right hp, square_of_nonpos (by omega : p + -m ≤ 0),
      sub_neg_eq_add, add_comm m p]
    simp

/-- The commutator of `L m` with `L (-m)` differs from `2 m L 0` by a finite sum over the modes
with `|2 k + ε| < m`, and by the constant in `L 0`. -/
private theorem lie_virasoro_neg_sub (hψ : IsFermionModes ε ψ) {m : ℤ} (hm : 0 ≤ m) (v : V) :
    ⁅hψ.virasoro m, hψ.virasoro (-m)⁆ v - (2 * m : ℂ) • hψ.virasoro 0 v =
      (∑ᶠ k : ℤ, square (m - |2 * k + ε|) • (ψ (-ε - k) * ψ k) v) -
        (2 * m * if Even ε then (16 : ℂ)⁻¹ else 0) • v := by
  have h₁ := hψ.finite_support_weight 0 v
  have h₂ : (Function.support fun k ↦
      (2 * m : ℂ) • weight ε 0 k • (ψ (0 - ε - k) * ψ k) v).Finite :=
    h₁.subset fun k hk h ↦ hk (by simp only [h, smul_zero])
  have h₃ : (Function.support fun k ↦
      (square (2 * k + ε + m) - square (2 * k + ε + -m)) • (ψ (-ε - k) * ψ k) v).Finite := by
    simp only [sub_smul]
    exact ((hψ.finite_support_square m v).union (hψ.finite_support_square (-m) v)).subset
      (Function.support_sub _ _)
  have h₄ (k : ℤ) : (square (2 * k + ε + m) - square (2 * k + ε + -m)) • (ψ (-ε - k) * ψ k) v -
      (2 * m : ℂ) • weight ε 0 k • (ψ (0 - ε - k) * ψ k) v =
      square (m - |2 * k + ε|) • (ψ (-ε - k) * ψ k) v := by
    rw [zero_sub, smul_smul, ← sub_smul, ← square_sub_square hm, weight, sub_zero]
    congr 1
    ring
  rw [hψ.lie_virasoro_neg_apply, hψ.virasoro_apply_weight, smul_add, smul_finsum, ← sub_sub,
    ← finsum_sub_distrib h₃ h₂, finsum_congr h₄, smul_smul]
  simp

private theorem sum_square_add_two {r : ℤ} (hr : 1 ≤ r) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 2), square (((M + 2 : ℕ) : ℤ) - (2 * j + r)) =
      ∑ j ∈ Finset.range M, square ((M : ℤ) - (2 * j + r)) + square (M + 2 - r) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ,
    square_of_nonpos (by push_cast; omega), add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ congrArg square ?_
    push_cast
    ring
  · congr 1
    push_cast
    ring

private theorem sum_square_odd (M : ℕ) :
    ∑ j ∈ Finset.range M, square ((M : ℤ) - (2 * j + 1)) = ((M : ℂ) ^ 3 - M) / 24 := by
  induction M using Nat.twoStepInduction with
  | zero => simp
  | one => simp [square]
  | more M ih _ =>
    rw [sum_square_add_two le_rfl, ih, square_of_nonneg (by omega)]
    push_cast
    ring

private theorem sum_square_even (M : ℕ) :
    ∑ j ∈ Finset.range M, square ((M : ℤ) - (2 * j + 2)) =
      (M : ℂ) * (M - 1) * (M - 2) / 24 := by
  induction M using Nat.twoStepInduction with
  | zero => simp
  | one => simp [square]
  | more M ih _ =>
    rw [sum_square_add_two one_le_two, ih, square_of_nonneg (by omega)]
    push_cast
    ring

private theorem sum_Ico_neg {A : Type*} [AddCommMonoid A] (f : ℤ → A) (M : ℕ) :
    ∑ j ∈ Finset.Ico (-M : ℤ) M, f j = ∑ j ∈ Finset.range M, (f j + f (-j - 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h : Finset.Ico (-(M + 1 : ℕ) : ℤ) (M + 1 : ℕ) =
        insert (M : ℤ) (insert (-M - 1 : ℤ) (Finset.Ico (-M : ℤ) M)) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ih, Finset.sum_range_succ,
      ← add_assoc, add_comm]

private theorem mode_mul_add (hψ : IsFermionModes ε ψ) {j k : ℤ} (h : j + k + ε = 0) (z : ℂ)
    (v : V) : z • (ψ j * ψ k) v + z • (ψ k * ψ j) v = z • v := by
  rw [← smul_add, ← LinearMap.add_apply, hψ.anticomm, ite_eq_left h, one_apply_eq_self]

private theorem finsum_square_odd {q : ℤ} (hψ : IsFermionModes (2 * q + 1) ψ) (M : ℕ) (v : V) :
    ∑ᶠ k : ℤ, square (M - |2 * k + (2 * q + 1)|) • (ψ (-(2 * q + 1) - k) * ψ k) v =
      (((M : ℂ) ^ 3 - M) / 24) • v := by
  rw [← finsum_comp_equiv (Equiv.subRight q),
    finsum_eq_sum_of_support_subset (s := Finset.Ico (-M : ℤ) M) _ fun k hk ↦ ?_, sum_Ico_neg,
    ← sum_square_odd, Finset.sum_smul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.subRight_apply]
    rw [show 2 * ((j : ℤ) - q) + (2 * q + 1) = 2 * j + 1 by ring,
      show 2 * (-(j : ℤ) - 1 - q) + (2 * q + 1) = -(2 * j + 1) by ring, abs_neg,
      abs_of_nonneg (by omega),
      show -(2 * q + 1) - ((j : ℤ) - q) = -j - 1 - q by ring,
      show -(2 * q + 1) - (-(j : ℤ) - 1 - q) = j - q by ring]
    exact hψ.mode_mul_add (by ring) _ v
  · by_contra h
    refine hk ?_
    simp only [Equiv.subRight_apply]
    rw [Finset.coe_Ico, Set.mem_Ico] at h
    rw [show 2 * (k - q) + (2 * q + 1) = 2 * k + 1 by ring, square_of_nonpos, zero_smul]
    rcases abs_cases (2 * k + 1) with h' | h' <;> omega

private theorem finsum_square_even {q : ℤ} (hψ : IsFermionModes (2 * q) ψ) (M : ℕ) (v : V) :
    ∑ᶠ k : ℤ, square (M - |2 * k + 2 * q|) • (ψ (-(2 * q) - k) * ψ k) v =
      (((M : ℂ) ^ 3 - M) / 24 + 2 * M * (16 : ℂ)⁻¹) • v := by
  have h₀ : (ψ (-q) * ψ (-q)) v = (2 : ℂ)⁻¹ • v := by
    have h := hψ.mode_mul_add (j := -q) (k := -q) (by ring) (2 : ℂ)⁻¹ v
    rw [← h, ← add_smul]
    norm_num
  let f (j : ℤ) : V := square (M - |2 * j|) • (ψ (-q - j) * ψ (j - q)) v
  have hf (j : ℤ) : square (M - |2 * Equiv.subRight q j + 2 * q|) •
      (ψ (-(2 * q) - Equiv.subRight q j) * ψ (Equiv.subRight q j)) v = f j := by
    rw [Equiv.subRight_apply, show 2 * (j - q) + 2 * q = 2 * j by ring,
      show -(2 * q) - (j - q) = -q - j by ring]
  have hs : Function.support f ⊆ (insert (M : ℤ) (Finset.Ico (-M : ℤ) M) : Finset ℤ) := by
    intro k hk
    by_contra h
    refine hk ?_
    simp only [Finset.coe_insert, Finset.coe_Ico, Set.mem_insert_iff, Set.mem_Ico] at h
    change square (M - |2 * k|) • _ = _
    rw [square_of_nonpos, zero_smul]
    rcases abs_cases (2 * k) with h' | h' <;> omega
  have h₁ (j : ℕ) : f ((j + 1 : ℕ) : ℤ) + f (-j - 1) = square (M - (2 * j + 2)) • v := by
    change square (M - |2 * ((j + 1 : ℕ) : ℤ)|) • _ + square (M - |2 * (-(j : ℤ) - 1)|) • _ = _
    rw [show 2 * ((j + 1 : ℕ) : ℤ) = 2 * j + 2 by push_cast; ring,
      show 2 * (-(j : ℤ) - 1) = -(2 * j + 2) by ring, abs_neg, abs_of_nonneg (by omega),
      show -q - ((j + 1 : ℕ) : ℤ) = -j - 1 - q by push_cast; ring,
      show -q - (-(j : ℤ) - 1) = ((j + 1 : ℕ) : ℤ) - q by push_cast; ring]
    exact hψ.mode_mul_add (by push_cast; ring) _ v
  have h₂ : f 0 = ((M : ℂ) ^ 2 / 8) • v := by
    change square (M - |2 * 0|) • (ψ (-q - 0) * ψ (0 - q)) v = _
    rw [sub_zero, zero_sub, h₀, mul_zero, abs_zero, sub_zero, square_of_nonneg (by omega),
      smul_smul, Int.cast_natCast]
    congr 1
    ring
  have h₃ : ∑ j ∈ Finset.range M, f j + f M =
      ∑ j ∈ Finset.range M, f ((j + 1 : ℕ) : ℤ) + f 0 := by
    rw [← Finset.sum_range_succ (fun j : ℕ ↦ f j), Finset.sum_range_succ' (fun j : ℕ ↦ f j),
      Nat.cast_zero]
  rw [← finsum_comp_equiv (Equiv.subRight q), finsum_congr hf,
    finsum_eq_sum_of_support_subset f hs, Finset.sum_insert (by simp), sum_Ico_neg,
    Finset.sum_add_distrib, ← add_assoc, add_comm (f M), h₃, add_right_comm,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ h₁ j, ← Finset.sum_smul,
    sum_square_even, h₂, ← add_smul]
  congr 1
  ring

/-- The Virasoro relation of `L m` and `L (-m)` for `m ≥ 0`. -/
private theorem lie_virasoro_neg (hψ : IsFermionModes ε ψ) (M : ℕ) :
    ⁅hψ.virasoro M, hψ.virasoro (-M)⁆ =
      (2 * M : ℂ) • hψ.virasoro 0 + (((M : ℂ) ^ 3 - M) / 24) • (1 : Module.End ℂ V) := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self,
    ← sub_eq_iff_eq_add']
  have h := hψ.lie_virasoro_neg_sub (Int.natCast_nonneg M) v
  rw [Int.cast_natCast] at h
  rw [h]
  obtain ⟨q, hq | hq⟩ := Int.even_or_odd' ε
  · subst hq
    rw [hψ.finsum_square_even, ite_eq_left (even_two_mul q), ← sub_smul, add_sub_cancel_right]
  · subst hq
    rw [hψ.finsum_square_odd, ite_eq_right (Int.not_even_two_mul_add_one q), mul_zero, zero_smul,
      sub_zero]

/-- The operators `L n` of one real fermion satisfy the Virasoro relations with the central element
`1 / 2`. `module: fermion-virasoro.relations` -/
theorem isVirasoro (hψ : IsFermionModes ε ψ) :
    IsVirasoro ℂ hψ.virasoro ((2 : ℂ)⁻¹ • (1 : Module.End ℂ V)) := by
  intro m n
  by_cases hmn : m + n = 0
  · obtain rfl : n = -m := by omega
    rw [ite_eq_left hmn, hmn]
    obtain ⟨M, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [hψ.lie_virasoro_neg]
      push_cast
      module
    · rw [← lie_skew, neg_neg, hψ.lie_virasoro_neg]
      push_cast
      module
  · rw [hψ.lie_virasoro_of_add_ne_zero hmn, ite_eq_right hmn, mul_zero, zero_smul, add_zero]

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

/-- The operators of two families of modes that anticommute with each other commute. -/
private theorem lie_virasoro_virasoro_eq_zero {ε' : ℤ} {ψ' : ℤ → Module.End ℂ V}
    (hψ : IsFermionModes ε ψ) (hψ' : IsFermionModes ε' ψ')
    (h : ∀ j k, ψ j * ψ' k + ψ' k * ψ j = 0) (m n : ℤ) :
    ⁅hψ.virasoro m, hψ'.virasoro n⁆ = 0 := by
  have h₁ (k a : ℤ) : ψ k * ψ' a = -(ψ' a * ψ k) := eq_neg_of_add_eq_zero_left (h k a)
  have h₂ (k : ℤ) : ⁅ψ k, hψ'.virasoro n⁆ = 0 := by
    refine LinearMap.ext fun v ↦ ?_
    rw [hψ'.lie_virasoro_apply, LinearMap.zero_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
    rw [Ring.lie_def, ← mul_assoc, h₁, neg_mul, mul_assoc, h₁, mul_neg, neg_neg, ← mul_assoc,
      sub_self, LinearMap.zero_apply, smul_zero]
  rw [← lie_skew, hψ.lie_virasoro_eq_zero (fun k ↦ by rw [← lie_skew, h₂, neg_zero]), neg_zero]

/-- The sums of the operators `L n` of `N` real fermions, whose modes anticommute with each other,
satisfy the Virasoro relations with the central element `N / 2`. `module: fermion-virasoro.sum` -/
theorem isVirasoro_sum {ι : Type*} [Fintype ι] {ε : ι → ℤ} {ψ : ι → ℤ → Module.End ℂ V}
    (hψ : ∀ i, IsFermionModes (ε i) (ψ i))
    (hanti : ∀ i i', i ≠ i' → ∀ j k, ψ i j * ψ i' k + ψ i' k * ψ i j = 0) :
    IsVirasoro ℂ (fun n ↦ ∑ i, (hψ i).virasoro n)
      (((Fintype.card ι : ℂ) / 2) • (1 : Module.End ℂ V)) := by
  intro m n
  have h (i : ι) : ⁅(hψ i).virasoro m, ∑ i', (hψ i').virasoro n⁆ =
      ⁅(hψ i).virasoro m, (hψ i).virasoro n⁆ := by
    rw [lie_sum]
    exact Finset.sum_eq_single i (fun i' _ hi ↦
      (hψ i).lie_virasoro_virasoro_eq_zero (hψ i') (hanti i i' hi.symm) m n)
      fun hi ↦ (hi (Finset.mem_univ i)).elim
  change ⁅∑ i, (hψ i).virasoro m, ∑ i, (hψ i).virasoro n⁆ = _
  rw [sum_lie, Finset.sum_congr rfl fun i _ ↦ (h i).trans ((hψ i).isVirasoro m n),
    Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, smul_smul]
  congr 2
  ring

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
