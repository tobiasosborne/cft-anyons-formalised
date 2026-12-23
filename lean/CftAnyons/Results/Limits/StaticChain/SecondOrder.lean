/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.DirichletPath
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The second order of a chain between two spins

One excitation hops on a path with `m + 1` vertices by the Dirichlet Laplacian. It is created by `p`
at the first vertex and by `-q` at the last one. The inverse of the Laplacian is affine at the ends,
so the second order of the coupling is the product of the two spin operators and two squares.
-/

public section

open ContinuousLinearMap

namespace CftAnyons

variable {K S H E : Type*} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The second order of the coupling of spins to a path of `m + 1` registers. Here `A k i α` and
`A' k i α` annihilate and create an excitation `α` at the vertex `i` of the path `k`, `J` inserts the
empty registers, and `P`, `Q` are the spin operators at the two ends of the paths.
Auxiliary to `module: static-chain.main`. -/
theorem exists_secondOrder (m : ℕ) (A A' : K → ℕ → S → E →L[ℂ] E) (p q : K → S → E →L[ℂ] E)
    (P Q : K → S → H →L[ℂ] H) (J : H →L[ℂ] E) {c : ℂ} (hc : c * c = (m + 2) / 2)
    (hJ : ∀ ψ, adjoint J (J ψ) = ψ)
    (hp : ∀ k α ψ, p k α (J ψ) = J (P k α ψ)) (hq : ∀ k α ψ, q k α (J ψ) = J (Q k α ψ))
    (hp' : ∀ k α y, adjoint J (p k α y) = P k α (adjoint J y))
    (hA : ∀ k i α ψ, i ≤ m → A k i α (J ψ) = 0)
    (hA' : ∀ k i α y, i ≤ m → adjoint J (A' k i α y) = 0)
    (hAA : ∀ k i α l j β ψ, i ≤ m → j ≤ m →
      A k i α (A' l j β (J ψ)) = if k = l ∧ i = j ∧ α = β then J ψ else 0)
    (hpA : ∀ k α y, p k α (A' k 0 α y) = A' k 0 α (p k α y))
    (hqA : ∀ k α y, A k m α (q k α y) = q k α (A k m α y))
    (hPQ : ∀ k α ψ, P k α (Q k α ψ) = Q k α (P k α ψ)) :
    let T : E →L[ℂ] E := ∑ k, ∑ α, (∑ i ∈ Finset.range (m + 1), 2 • (A' k i α * A k i α) -
      ∑ i ∈ Finset.range m, (A' k i α * A k (i + 1) α + A' k (i + 1) α * A k i α))
    let V : E →L[ℂ] E := c • ∑ k, ∑ α, (p k α * (A k 0 α + A' k 0 α) -
      (A k m α + A' k m α) * q k α)
    let W : E →L[ℂ] E := (((m : ℂ) + 1) / 2) • ∑ k, ∑ α, (p k α * p k α + q k α * q k α)
    adjoint J ∘L V ∘L J = 0 ∧ ∃ G : H →L[ℂ] E, T ∘L G = V ∘L J ∧ adjoint J ∘L G = 0 ∧
      adjoint J ∘L (W ∘L J - V ∘L G) = ∑ k, ∑ α, P k α * Q k α ∧
      ∀ C : E →L[ℂ] E, (∀ k i α ψ, i ≤ m → C (A' k i α (J ψ)) = 0) → C ∘L G = 0 := by
  intro T V W
  have hm : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  let g : K → S → ℕ → H →L[ℂ] H := fun k α j ↦
    c • ((1 - (j : ℂ) / (m + 2)) • P k α - ((j : ℂ) / (m + 2)) • Q k α)
  have hg (k α i) : 2 • g k α (i + 1) = g k α i + g k α (i + 2) := by
    simp only [g]; push_cast; module
  have hg0 (k α) : g k α 0 = c • P k α := by simp [g]
  have hg2 (k α) : g k α (m + 2) = -(c • Q k α) := by
    simp only [g]; push_cast; rw [div_self hm]; module
  let G : H →L[ℂ] E := ∑ k, ∑ α, ∑ i ∈ Finset.range (m + 1), A' k i α ∘L J ∘L g k α (i + 1)
  have hG (ψ) : G ψ = ∑ k, ∑ α, ∑ i ∈ Finset.range (m + 1), A' k i α (J (g k α (i + 1) ψ)) := by
    simp [G, sum_apply]
  have hAG (k i α ψ) (hi : i ≤ m) : A k i α (G ψ) = J (g k α (i + 1) ψ) := by
    simp only [hG, map_sum]
    rw [Finset.sum_eq_single k, Finset.sum_eq_single α, Finset.sum_eq_single i]
    · rw [hAA _ _ _ _ _ _ _ hi hi, ite_eq_left ⟨rfl, rfl, rfl⟩]
    · intro j hj hji
      rw [hAA _ _ _ _ _ _ _ hi (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
        ite_eq_right fun h ↦ hji h.2.1.symm]
    · exact fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi)) h
    · intro β _ hβ
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hAA _ _ _ _ _ _ _ hi (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
        ite_eq_right fun h ↦ hβ h.2.2.symm]
    · simp
    · intro l _ hl
      refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hAA _ _ _ _ _ _ _ hi (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
        ite_eq_right fun h ↦ hl h.1.symm]
    · simp
  have hVJ (ψ) : V (J ψ) = ∑ k, ∑ α, (A' k 0 α (J (g k α 0 ψ)) +
      A' k m α (J (g k α (m + 2) ψ))) := by
    simp only [V, smul_apply, sum_apply, Finset.smul_sum,
      sub_apply, mul_apply_eq_comp, add_apply,
      hq, hA _ _ _ _ (Nat.zero_le m), hA _ _ _ _ le_rfl, zero_add, hpA, hp, hg0, hg2,
      neg_apply, map_smul, map_neg, sub_apply]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ by module
  refine ⟨?_, G, ?_, ?_, ?_, ?_⟩
  · ext1 ψ
    simp [hVJ, map_sum, hA' _ _ _ _ (Nat.zero_le m), hA' _ _ _ _ le_rfl]
  · ext1 ψ
    simp only [comp_apply, hVJ]
    simp only [T, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_dirichlet_of_harmonic (fun i j ↦ A' k i α (J (g k α j ψ))) m]
    · simp only [sub_apply, sum_apply,
        smul_apply, mul_apply_eq_comp,
        add_apply]
      congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by
          rw [hAG _ _ _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          have hi := Finset.mem_range.1 hi
          rw [hAG _ _ _ _ hi, hAG _ _ _ _ hi.le]
    · intro i
      rw [← map_add, ← map_add, ← add_apply, ← hg]
      simp
  · ext1 ψ
    simp only [comp_apply, hG, map_sum, zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun i hi ↦
      hA' _ _ _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  · ext1 ψ
    simp only [comp_apply, sub_apply, map_sub, V, W,
      smul_apply, sum_apply, map_smul, map_sum,
      mul_apply_eq_comp, add_apply, map_add, hp, hq, hp', hJ, hqA,
      hAG _ _ _ _ (Nat.zero_le m), hAG _ _ _ _ le_rfl, hA' _ _ _ _ (Nat.zero_le m),
      hA' _ _ _ _ le_rfl, add_zero, map_zero, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [g, smul_apply, sub_apply, map_smul, map_sub,
      hPQ, smul_sub, smul_smul]
    push_cast
    simp only [zero_add]
    have h1 : c * (c * (1 - 1 / ((m : ℂ) + 2))) = (m + 1) / 2 := by
      rw [← mul_assoc, hc]; field_simp; ring
    have h2 : c * (c * (1 / ((m : ℂ) + 2))) = 1 / 2 := by
      rw [← mul_assoc, hc]; field_simp
    have h3 : c * (c * (1 - (m + 1) / ((m : ℂ) + 2))) = 1 / 2 := by
      rw [← mul_assoc, hc]; field_simp; ring
    have h4 : c * (c * ((m + 1) / ((m : ℂ) + 2))) = (m + 1) / 2 := by
      rw [← mul_assoc, hc]; field_simp
    simp only [h1, h2, h3, h4]
    module
  · intro C hC
    ext1 ψ
    simp only [comp_apply, hG, map_sum, zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun i hi ↦
      hC _ _ _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

end CftAnyons
