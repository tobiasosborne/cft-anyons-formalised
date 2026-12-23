/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusSector
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.Defs.CoverWeightBasis
import CftAnyons.Results.Nets.MajoranaHeat

/-!
# The weights of the periodic sector

In a Hilbert basis of periodic vectors the rotations of the covering group are diagonal. The
energies are `∑ n ∈ S, n + 1 / 16`, where `S` runs through the finite sets of modes with an even
number of elements. The least one belongs to the empty set.
-/

@[expose] public section

open ContinuousLinearMap Submodule

namespace CftAnyons

open mobiusCover

/-- Representations of the covering group whose rotations have the energies `∑ n ∈ S, n + 1 / 16` in
a Hilbert basis, for the finite sets `S` with an even number of elements, have trace-class heat and
the conformal weight `1 / 16`. Auxiliary to `module: ramond-sector.sector`. -/
theorem heat_and_conformalWeight_of_ramond_energies {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {V : mobiusCover →* unitary (K →L[ℂ] K)}
    {b : HilbertBasis {S : Finset ℕ // Even S.card} ℂ K}
    (hV : ∀ (x : ℝ) (S : {S : Finset ℕ // Even S.card}), (V (rot x) : K →L[ℂ] K) (b S) =
      Complex.exp (2 * Real.pi * ((∑ n ∈ S.1, n : ℕ) + 1 / 16) * x * Complex.I) • b S) :
    HasTraceClassHeat V ∧ HasConformalWeight V (1 / 16) := by
  let E (S : {S : Finset ℕ // Even S.card}) : ℝ := (∑ n ∈ S.1, n : ℕ) + 1 / 16
  have hE (x : ℝ) (S) : (V (rot x) : K →L[ℂ] K) (b S) =
      Complex.exp (2 * Real.pi * E S * x * Complex.I) • b S := by
    rw [hV]
    congr 3
    simp only [E]
    push_cast
    rfl
  refine ⟨hasTraceClassHeat_of_hilbertBasis hE fun t ht ↦ ?_,
    (coverWeightSpace_ne_bot_iff hE).mpr ⟨⟨∅, by simp⟩, by simp [E]⟩, fun a ha ↦ ?_⟩
  · -- the energies dominate two thirds of the energies `∑ n ∈ S, (n + 1 / 2)`, up to a constant
    have hs := ((summable_exp_neg_sum_half_integer (t := 2 * t / 3) (by positivity)).comp_injective
      (Subtype.val_injective (p := fun S : Finset ℕ ↦ Even S.card))).mul_left (Real.exp (t / 3))
    refine hs.of_nonneg_of_le (fun S ↦ (Real.exp_pos _).le) fun S ↦ ?_
    rw [Function.comp_apply, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h₁ : ∑ n ∈ S.1, ((n : ℝ) - 2 / 3 * (n + 1 / 2)) ≥ ∑ n ∈ S.1, if n = 0 then -1 / 3 else 0 :=
      Finset.sum_le_sum fun n _ ↦ by
        split_ifs with hn
        · simp [hn]
          norm_num
        · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          linarith
    have h₂ : (∑ n ∈ S.1, if n = 0 then (-1 / 3 : ℝ) else 0) ≥ -1 / 3 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h₁
    simp only [E, Nat.cast_sum]
    nlinarith
  · obtain ⟨S, rfl⟩ := (coverWeightSpace_ne_bot_iff hE).mp ha
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

end CftAnyons
