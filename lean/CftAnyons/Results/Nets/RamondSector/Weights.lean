/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusSector
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.Results.Nets.MajoranaHeat

/-!
# The weights of the periodic sector

If the rotations of the covering group are diagonal in a Hilbert basis `b` with the energies `E`,
then the weight space of `a` is spanned by the vectors `b i` with `E i = a`. For the periodic
vectors the energies are `∑ n ∈ S, n + 1 / 16`, where `S` runs through the finite sets of modes with
an even number of elements. The least one belongs to the empty set.
-/

@[expose] public section

open ContinuousLinearMap Submodule

namespace CftAnyons

open mobiusCover

section weights

variable {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {V : mobiusCover →* unitary (K →L[ℂ] K)} {b : HilbertBasis ι ℂ K} {E : ι → ℝ}

/-- A vector of weight `a` is orthogonal to the eigenvectors of the rotations with another
energy. -/
private theorem inner_eq_zero_of_mem_coverWeightSpace
    (hV : ∀ x i, (V (rot x) : K →L[ℂ] K) (b i) =
      Complex.exp (2 * Real.pi * E i * x * Complex.I) • b i)
    {a : ℝ} {ξ : K} (hξ : ξ ∈ coverWeightSpace V a) {i : ι} (hi : E i ≠ a) :
    inner ℂ (b i) ξ = 0 := by
  have hne : (a : ℂ) - E i ≠ 0 := by
    rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact sub_ne_zero.mpr hi.symm
  have h := inner_map_map_of_mem_unitary (V (rot (1 / (2 * (a - E i))))).2 (b i) ξ
  rw [hV, hξ, inner_smul_left, inner_smul_right, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add,
    show (starRingEnd ℂ) (2 * Real.pi * E i * ((1 / (2 * (a - E i)) : ℝ) : ℂ) * Complex.I) +
      2 * Real.pi * a * ((1 / (2 * (a - E i)) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        push_cast
        field_simp
        ring, Complex.exp_pi_mul_I, neg_one_mul] at h
  exact self_eq_neg.mp h.symm

/-- The weight space of `a` is spanned by the eigenvectors of energy `a`, if these are finitely
many. -/
private theorem coverWeightSpace_eq_span
    (hV : ∀ x i, (V (rot x) : K →L[ℂ] K) (b i) =
      Complex.exp (2 * Real.pi * E i * x * Complex.I) • b i)
    (a : ℝ) [Finite {i // E i = a}] :
    coverWeightSpace V a = span ℂ (Set.range fun i : {i // E i = a} ↦ b i) := by
  refine le_antisymm (fun ξ hξ ↦ ?_) (span_le.mpr ?_)
  · have hs : {i | E i = a}.Finite := Set.toFinite _
    have h : HasSum (fun i ↦ b.repr ξ i • b i) (∑ i ∈ hs.toFinset, b.repr ξ i • b i) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ by
        rw [b.repr_apply_apply, inner_eq_zero_of_mem_coverWeightSpace hV hξ
          (by simpa using hi), zero_smul]
    rw [(b.hasSum_repr ξ).unique h]
    exact sum_mem fun i hi ↦ smul_mem _ _ (subset_span ⟨⟨i, by simpa using hi⟩, rfl⟩)
  · rintro _ ⟨⟨i, rfl⟩, rfl⟩
    exact fun x ↦ hV x i

/-- If the partition function is finite at one parameter, then every energy has finite
multiplicity. -/
private theorem finite_fiber {t : ℝ} (hs : Summable fun i ↦ Real.exp (-(t * E i))) (a : ℝ) :
    Finite {i // E i = a} := by
  by_contra h
  rw [not_finite_iff_infinite] at h
  have h' : Summable fun _ : {i // E i = a} ↦ Real.exp (-(t * a)) :=
    (hs.comp_injective Subtype.val_injective).congr fun i ↦ by rw [Function.comp_apply, i.2]
  exact (Real.exp_pos _).ne' (tendsto_nhds_unique tendsto_const_nhds h'.tendsto_cofinite_zero)

/-- Rotations that are diagonal with a finite partition function have trace-class heat. -/
private theorem hasTraceClassHeat_of_hilbertBasis
    (hV : ∀ x i, (V (rot x) : K →L[ℂ] K) (b i) =
      Complex.exp (2 * Real.pi * E i * x * Complex.I) • b i)
    (hs : ∀ t : ℝ, 0 < t → Summable fun i ↦ Real.exp (-(t * E i))) : HasTraceClassHeat V := by
  have hfin := finite_fiber (hs 1 one_pos)
  refine ⟨fun a ↦ ?_, fun t ht ↦ ?_⟩
  · rw [coverWeightSpace_eq_span hV]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  · refine ((Equiv.sigmaFiberEquiv E).summable_iff.mpr (hs t ht)).sigma.congr fun a ↦ ?_
    have hli : LinearIndependent ℂ fun i : {i // E i = a} ↦ b i :=
      b.orthonormal.linearIndependent.comp _ Subtype.val_injective
    rw [coverWeightSpace_eq_span hV, Module.finrank_eq_nat_card_basis (Module.Basis.span hli),
      ← nsmul_eq_mul, ← tsum_const]
    exact tsum_congr fun i ↦ by
      change Real.exp (-(t * E i)) = _
      rw [i.2]

/-- A weight space is not zero if and only if the weight is an energy. -/
private theorem coverWeightSpace_ne_bot_iff
    (hV : ∀ x i, (V (rot x) : K →L[ℂ] K) (b i) =
      Complex.exp (2 * Real.pi * E i * x * Complex.I) • b i)
    {a : ℝ} : coverWeightSpace V a ≠ ⊥ ↔ ∃ i, E i = a := by
  refine ⟨fun h ↦ by_contra fun hi ↦ h (eq_bot_iff.mpr fun ξ hξ ↦
    b.eq_zero_of_inner_eq_zero fun i ↦
      inner_eq_zero_of_mem_coverWeightSpace hV hξ fun h' ↦ hi ⟨i, h'⟩), ?_⟩
  rintro ⟨i, rfl⟩ h
  have hi : b i ∈ coverWeightSpace V (E i) := fun x ↦ hV x i
  exact b.orthonormal.ne_zero i ((mem_bot ℂ).mp (h ▸ hi))

end weights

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
