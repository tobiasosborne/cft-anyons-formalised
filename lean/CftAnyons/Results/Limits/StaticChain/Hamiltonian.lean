/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StaticChain
public import CftAnyons.ForMathlib.SiteOperator
import CftAnyons.Results.Limits.StaticChain.Sites
import CftAnyons.Results.Limits.StaticChain.Terms

/-!
# The chain Hamiltonian in terms of operators on one letter

The chain Hamiltonian is, up to a scale, the hopping of the excitations, plus the coupling to the
spins, the squares of the coupled matrices, and the cost of the letters that are not allowed.
-/

public section

open Matrix

namespace CftAnyons

variable {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] {n R m : ℕ}
  [NeZero n] [NeZero (n * R)] {P Q : S → Matrix X X ℂ}
  {A A' : ZMod n → ℕ → S → ChainWords (n * R) X S →L[ℂ] ChainWords (n * R) X S}
  {p q : ZMod n → S → ChainWords (n * R) X S →L[ℂ] ChainWords (n * R) X S}

omit [NeZero n] [NeZero (n * R)] in
private theorem groupSite_add_one (k : ZMod n) (i : ℕ) :
    ((k.val * R + i : ℕ) : ZMod (n * R)) + 1 = ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) := by
  push_cast; ring

omit [NeZero (n * R)] in
private theorem groupSite_ne (k l : ZMod n) {i j : ℕ} (hi : i < R) (hj : j < R) (hij : i ≠ j) :
    ((k.val * R + i : ℕ) : ZMod (n * R)) ≠ ((l.val * R + j : ℕ) : ZMod (n * R)) :=
  fun h ↦ hij (groupSite_injective hi hj h).2

omit [Fintype X] [Fintype S] in
private theorem single_neg_one (a b : ChainLetter X S) :
    single a b (-1 : ℂ) = -single a b 1 := by
  rw [← neg_one_smul ℂ (single a b (1 : ℂ)), smul_single, smul_eq_mul, mul_one]

omit [NeZero n] in
private theorem site_zero (hR : R = m + 2) (τ : ℝ)
    (hp : ∀ k α, p k α = siteOp ((k.val * R + 0 : ℕ) : ZMod (n * R)) (fromBlocks (P α) 0 0 0))
    (hq : ∀ k α, q k α =
      siteOp (((k + 1).val * R + 0 : ℕ) : ZMod (n * R)) (fromBlocks (Q α) 0 0 0)) (k : ZMod n) :
    chainAt 1 (chainSite R P Q τ 0) ((k.val * R + 0 : ℕ) : ZMod (n * R)) =
      ((τ : ℂ) ^ 2 * ((m + 1) / 2)) • ∑ α, (p k α * p k α + q (k - 1) α * q (k - 1) α) := by
  have h : ((τ ^ 2 * ((R : ℝ) - 1) / 2 : ℝ) : ℂ) = (τ : ℂ) ^ 2 * ((m + 1) / 2) := by
    rw [hR]; push_cast; ring
  rw [chainAt_one, chainSite_zero, h]
  simp only [map_smul, map_sum, map_add, map_mul, hp, hq, sub_add_cancel]

omit [NeZero n] in
private theorem site_succ (τ : ℝ)
    (hA : ∀ k i α, A k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr none) (.inr (some α)) 1))
    (hA' : ∀ k i α, A' k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr (some α)) (.inr none) 1)) (k : ZMod n) (i : ℕ) :
    chainAt 1 (chainSite R P Q τ (i + 1)) ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) =
      ∑ α, 2 • (A' k i α * A k i α) := by
  rw [chainAt_one, chainSite_succ]
  simp only [map_sum, map_nsmul, map_mul, hA, hA']

private theorem bond_zero (hR : R = m + 2) (τ : ℝ)
    (hA : ∀ k i α, A k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr none) (.inr (some α)) 1))
    (hA' : ∀ k i α, A' k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr (some α)) (.inr none) 1))
    (hp : ∀ k α, p k α = siteOp ((k.val * R + 0 : ℕ) : ZMod (n * R)) (fromBlocks (P α) 0 0 0))
    (k : ZMod n) :
    chainAt 2 (chainBond R P Q τ 0) ((k.val * R + 0 : ℕ) : ZMod (n * R)) =
      ((τ : ℂ) * (√(R / 2) : ℝ)) • ∑ α, p k α * (A k 0 α + A' k 0 α) := by
  rw [chainAt_two _ _ _ (chainBond_zero P Q τ R (by omega)) (groupSite_add_one k 0)
    (groupSite_ne k k (by omega) (by omega) (by omega)), Finset.smul_sum]
  simp only [map_smul, map_add, hp, hA, hA', smul_mul_assoc, Complex.ofReal_mul]

private theorem bond_last (hR : R = m + 2) (τ : ℝ)
    (hA : ∀ k i α, A k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr none) (.inr (some α)) 1))
    (hA' : ∀ k i α, A' k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr (some α)) (.inr none) 1))
    (hq : ∀ k α, q k α =
      siteOp (((k + 1).val * R + 0 : ℕ) : ZMod (n * R)) (fromBlocks (Q α) 0 0 0)) (k : ZMod n) :
    chainAt 2 (chainBond R P Q τ (m + 1)) ((k.val * R + (m + 1) : ℕ) : ZMod (n * R)) =
      -((τ : ℂ) * (√(R / 2) : ℝ)) • ∑ α, (A k m α + A' k m α) * q k α := by
  have h1 (p q) := chainBond_last P Q τ (m + 1) (Nat.succ_ne_zero m) p q
  have h2 : ((k.val * R + (m + 1) : ℕ) : ZMod (n * R)) + 1 =
      (((k + 1).val * R + 0 : ℕ) : ZMod (n * R)) := by
    rw [groupSite_add_one, ← groupSite_succ_group k]
    congr 2
    exact hR.symm
  rw [show m + 1 + 1 = R from hR.symm] at h1
  rw [chainAt_two _ _ _ h1 h2 (groupSite_ne k (k + 1) (by omega) (by omega) (by omega)),
    Finset.smul_sum]
  simp only [map_smul, map_add, hq, hA, hA', mul_smul_comm, Complex.ofReal_mul]

private theorem bond_mid (τ : ℝ)
    (hA : ∀ k i α, A k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr none) (.inr (some α)) 1))
    (hA' : ∀ k i α, A' k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr (some α)) (.inr none) 1)) (k : ZMod n) {i : ℕ} (hi : i + 2 < R) :
    chainAt 2 (chainBond R P Q τ (i + 1)) ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) =
      -∑ α, (A' k i α * A k (i + 1) α + A' k (i + 1) α * A k i α) := by
  have hne := groupSite_ne (R := R) k k (i := i + 1) (j := i + 1 + 1) (by omega) hi (by omega)
  rw [chainAt_two _ _ _ (chainBond_mid P Q τ R i (by omega)) (groupSite_add_one k (i + 1)) hne,
    Fintype.sum_sum_type, Finset.sum_add_distrib, neg_add]
  simp only [Sum.elim_inl, Sum.elim_inr, single_neg_one, map_neg, neg_mul,
    Finset.sum_neg_distrib, hA, hA']
  congr 2
  exact Finset.sum_congr rfl fun α _ ↦ (commute_siteOp hne _ _).eq

private theorem sum_terms (hR : R = m + 2) (τ : ℝ)
    (hA : ∀ k i α, A k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr none) (.inr (some α)) 1))
    (hA' : ∀ k i α, A' k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr (some α)) (.inr none) 1))
    (hp : ∀ k α, p k α = siteOp ((k.val * R + 0 : ℕ) : ZMod (n * R)) (fromBlocks (P α) 0 0 0))
    (hq : ∀ k α, q k α =
      siteOp (((k + 1).val * R + 0 : ℕ) : ZMod (n * R)) (fromBlocks (Q α) 0 0 0)) :
    ∑ j : Fin (n * R), (chainAt 1 (chainSite R P Q τ (j.val % R)) (j.val : ZMod (n * R)) +
      chainAt 2 (chainBond R P Q τ (j.val % R)) (j.val : ZMod (n * R))) =
      (∑ k, ∑ α, (∑ i ∈ Finset.range (m + 1), 2 • (A' k i α * A k i α) -
          ∑ i ∈ Finset.range m, (A' k i α * A k (i + 1) α + A' k (i + 1) α * A k i α))) +
        (τ : ℂ) • (((√(R / 2) : ℝ) : ℂ) •
          ∑ k, ∑ α, (p k α * (A k 0 α + A' k 0 α) - (A k m α + A' k m α) * q k α)) +
        (τ : ℂ) ^ 2 • ((((m : ℂ) + 1) / 2) • ∑ k, ∑ α, (p k α * p k α + q k α * q k α)) := by
  have hr : Finset.range R = Finset.range (m + 1 + 1) := by rw [hR]
  have h1 (k : ZMod n) : ∑ i ∈ Finset.range R,
      (chainAt 1 (chainSite R P Q τ ((k.val * R + i) % R)) ((k.val * R + i : ℕ) : ZMod (n * R)) +
      chainAt 2 (chainBond R P Q τ ((k.val * R + i) % R)) ((k.val * R + i : ℕ) : ZMod (n * R))) =
      ∑ i ∈ Finset.range (m + 1), ∑ α, 2 • (A' k i α * A k i α) +
      ((τ : ℂ) ^ 2 * ((m + 1) / 2)) • ∑ α, (p k α * p k α + q (k - 1) α * q (k - 1) α) +
      (∑ i ∈ Finset.range m, -∑ α, (A' k i α * A k (i + 1) α + A' k (i + 1) α * A k i α) +
        ((τ : ℂ) * (√(R / 2) : ℝ)) • ∑ α, p k α * (A k 0 α + A' k 0 α) +
        -((τ : ℂ) * (√(R / 2) : ℝ)) • ∑ α, (A k m α + A' k m α) * q k α) := by
    have h (i : ℕ) (hi : i ∈ Finset.range R) : (k.val * R + i) % R = i := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [h i hi], Finset.sum_add_distrib]
    congr 1
    · rw [hr, Finset.sum_range_succ', site_zero hR τ hp hq]
      simp only [site_succ τ hA hA']
    · rw [hr, Finset.sum_range_succ, Finset.sum_range_succ', bond_zero hR τ hA hA' hp,
        bond_last hR τ hA hA' hq, Finset.sum_congr rfl fun i hi ↦ bond_mid τ hA hA' k (i := i)
          (by have := Finset.mem_range.1 hi; omega)]
  have h2 : ∑ k : ZMod n, ∑ α, q (k - 1) α * q (k - 1) α = ∑ k, ∑ α, q k α * q k α :=
    (Equiv.subRight (1 : ZMod n)).sum_comp fun k ↦ ∑ α, q k α * q k α
  rw [sum_groupSite fun j ↦ chainAt 1 (chainSite R P Q τ (j % R)) (j : ZMod (n * R)) +
    chainAt 2 (chainBond R P Q τ (j % R)) (j : ZMod (n * R)), Finset.sum_congr rfl fun k _ ↦ h1 k]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.smul_sum, h2, Finset.sum_comm (s := Finset.range _)]
  module

/-- The chain Hamiltonian for `R = m + 2` sites per group. Here `A k i α` and `A' k i α` annihilate
and create the excitation `α` at the register `i + 1` of the group `k`, and `p k α`, `q k α` are the
coupled matrices on the spins of the groups `k` and `k + 1`.
Auxiliary to `module: static-chain.main`. -/
theorem chainHamiltonian_eq (hR : R = m + 2)
    (hA : ∀ k i α, A k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr none) (.inr (some α)) 1))
    (hA' : ∀ k i α, A' k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      (single (.inr (some α)) (.inr none) 1))
    (hp : ∀ k α, p k α = siteOp ((k.val * R + 0 : ℕ) : ZMod (n * R)) (fromBlocks (P α) 0 0 0))
    (hq : ∀ k α, q k α =
      siteOp (((k + 1).val * R + 0 : ℕ) : ZMod (n * R)) (fromBlocks (Q α) 0 0 0)) {τ : ℝ}
    (hτ : τ = ((R : ℝ) ^ 16)⁻¹) :
    chainHamiltonian n R P Q = ((R : ℝ) ^ 32 : ℂ) •
      ((∑ k, ∑ α, (∑ i ∈ Finset.range (m + 1), 2 • (A' k i α * A k i α) -
          ∑ i ∈ Finset.range m, (A' k i α * A k (i + 1) α + A' k (i + 1) α * A k i α))) +
        (τ : ℂ) • (((√(R / 2) : ℝ) : ℂ) •
          ∑ k, ∑ α, (p k α * (A k 0 α + A' k 0 α) - (A k m α + A' k m α) * q k α)) +
        (τ : ℂ) ^ 2 • ((((m : ℂ) + 1) / 2) • ∑ k, ∑ α, (p k α * p k α + q k α * q k α)) +
        ((R : ℝ) ^ 4 : ℂ) • monomialOp id fun x ↦ ((Finset.univ.filter
          fun j : ZMod (n * R) ↦ ¬(x j).allowed (j.val % R)).card : ℂ)) := by
  have hR4 : ((R : ℝ) ^ 36 : ℂ) = ((R : ℝ) ^ 32 : ℂ) * ((R : ℝ) ^ 4 : ℂ) := by ring
  rw [← sum_terms hR τ hA hA' hp hq, smul_add, smul_smul, ← hR4, hτ]
  rfl

end CftAnyons
