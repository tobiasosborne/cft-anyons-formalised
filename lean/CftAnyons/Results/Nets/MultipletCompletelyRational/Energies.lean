/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import CftAnyons.ForMathlib.HilbertBasisEigenspace
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The energies of several real fermions

The modes of the real fermions indexed by a finite set `ι` are the pairs `(n, i)` with the energy
`n + 1 / 2`. The energies of the fermions are the sums over the finite sets of modes.

## Main results

* `CftAnyons.summable_exp_neg_sum_half_integer_multiplet`: the partition function is finite.
* `CftAnyons.finrank_eigenspace_energy_one`: the space of energy one of the even part has the
  dimension `n (n - 1) / 2` for `n` fermions.
-/

@[expose] public section

namespace CftAnyons

/-- The partition function of finitely many real fermions is finite: the energies are the sums of
`n + 1 / 2` over the finite sets of modes `(n, i)`. `module: multiplet-completely-rational.sum` -/
theorem summable_exp_neg_sum_half_integer_multiplet (ι : Type*) [Finite ι] {t : ℝ} (ht : 0 < t) :
    Summable fun S : Finset (ℕ × ι) ↦ Real.exp (-(t * ∑ k ∈ S, ((k.1 : ℝ) + 1 / 2))) := by
  have hq : Summable fun n : ℕ ↦ Real.exp (-(t * ((n : ℝ) + 1 / 2))) := by
    refine ((Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ht)).mul_left
      (Real.exp (-(t / 2)))).congr fun n ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  have hq' : Summable fun k : ℕ × ι ↦ Real.exp (-(t * ((k.1 : ℝ) + 1 / 2))) := by
    simpa using hq.mul_of_nonneg (Summable.of_finite (f := fun _ : ι ↦ (1 : ℝ)))
      (fun _ ↦ (Real.exp_pos _).le) fun _ ↦ zero_le_one
  refine (summable_finsetProd_of_summable_nonneg (fun k ↦ (Real.exp_pos _).le) hq').congr
    fun S ↦ ?_
  rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]

/-- A set of modes of even size has energy one if and only if it consists of two modes of energy
one half. -/
private theorem sum_half_integer_eq_one_iff {ι : Type*} {S : Finset (ℕ × ι)} (hS : Even S.card) :
    ∑ k ∈ S, ((k.1 : ℝ) + 1 / 2) = 1 ↔ S.card = 2 ∧ ∀ k ∈ S, k.1 = 0 := by
  have h : ∑ k ∈ S, ((k.1 : ℝ) + 1 / 2) = 1 ↔ 2 * ∑ k ∈ S, k.1 + S.card = 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_inj (R := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  rw [h, ← Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by lia⟩
  have h₀ : S.card ≠ 0 := fun h₀ ↦ by simp [Finset.card_eq_zero.mp h₀] at h
  obtain ⟨m, hm⟩ := hS
  lia

/-- The space of energy one has the finite dimension `n (n - 1) / 2`. So for different `n ≥ 1` the
nets with their rotations and heats are not unitarily equivalent.
`module: multiplet-completely-rational.energy_one` -/
theorem finrank_eigenspace_energy_one (ι : Type*) [Fintype ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {X : H →L[ℂ] H}
    (b : HilbertBasis {S : Finset (ℕ × ι) // Even S.card} ℂ H)
    (hb : ∀ S : {S : Finset (ℕ × ι) // Even S.card},
      X (b S) = (Real.exp (-∑ k ∈ S.1, ((k.1 : ℝ) + 1 / 2)) : ℂ) • b S) :
    FiniteDimensional ℂ (Module.End.eigenspace (X : H →ₗ[ℂ] H) (Real.exp (-1) : ℂ)) ∧
      Module.finrank ℂ (Module.End.eigenspace (X : H →ₗ[ℂ] H) (Real.exp (-1) : ℂ)) =
        (Fintype.card ι).choose 2 := by
  classical
  -- The sets of energy one are the images of the sets of two fermions.
  let f : ι ↪ ℕ × ι := .sectR 0 ι
  let T : Finset (Finset (ℕ × ι)) :=
    (Finset.powersetCard 2 Finset.univ).map (Finset.mapEmbedding f).toEmbedding
  have hT (S : Finset (ℕ × ι)) : S ∈ T ↔ S.card = 2 ∧ ∀ k ∈ S, k.1 = 0 := by
    simp only [T, Finset.mem_map, Finset.mem_powersetCard_univ]
    constructor
    · rintro ⟨P, hP, rfl⟩
      simp [f, hP]
    · rintro ⟨hS, h⟩
      have h' : (S.image Prod.snd).map f = S := by
        ext ⟨n, i⟩
        simp only [f, Finset.mem_map, Finset.mem_image, Function.Embedding.sectR_apply]
        constructor
        · rintro ⟨_, ⟨⟨m, j⟩, hj, rfl⟩, hi⟩
          obtain rfl : m = 0 := h _ hj
          exact hi ▸ hj
        · intro hi
          obtain rfl : n = 0 := h _ hi
          exact ⟨i, ⟨_, hi, rfl⟩, rfl⟩
      exact ⟨S.image Prod.snd, by rw [← Finset.card_map f, h', hS], h'⟩
  have hs (S : {S : Finset (ℕ × ι) // Even S.card}) :
      S ∈ T.subtype (fun S : Finset (ℕ × ι) ↦ Even S.card) ↔
        (Real.exp (-∑ k ∈ S.1, ((k.1 : ℝ) + 1 / 2)) : ℂ) = (Real.exp (-1) : ℂ) := by
    rw [Finset.mem_subtype, hT, ← sum_half_integer_eq_one_iff S.2]
    rw [Complex.ofReal_inj, Real.exp_eq_exp, neg_inj]
  refine ⟨?_, ?_⟩
  · rw [b.eigenspace_eq_span hb hs]
    exact .span_of_finite ℂ (Set.finite_range _)
  rw [b.finrank_eigenspace hb hs, Finset.card_subtype,
    Finset.filter_true_of_mem fun S hS ↦ ((hT S).mp hS).1 ▸ even_two, Finset.card_map,
    Finset.card_powersetCard, Finset.card_univ]

end CftAnyons
