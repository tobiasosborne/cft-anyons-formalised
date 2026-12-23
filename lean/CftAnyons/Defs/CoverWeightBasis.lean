/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusSector
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.HilbertBasisSum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The weight spaces of rotations that are diagonal in a Hilbert basis

Let the rotations of a representation of the covering group of the Möbius group be diagonal in a
Hilbert basis. The weight space of `a` is spanned by the basis vectors of energy `a`. If the
partition function of the energies is finite, then only finitely many energies are `a`.
-/

@[expose] public section

open ContinuousLinearMap Submodule

namespace CftAnyons

open mobiusCover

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

/-- Rotations that are diagonal with a finite partition function have trace-class heat.
`db: cover-trace-class-heat` -/
theorem hasTraceClassHeat_of_hilbertBasis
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

/-- A weight space is not zero if and only if the weight is an energy.
`db: cover-weight-space` -/
theorem coverWeightSpace_ne_bot_iff
    (hV : ∀ x i, (V (rot x) : K →L[ℂ] K) (b i) =
      Complex.exp (2 * Real.pi * E i * x * Complex.I) • b i)
    {a : ℝ} : coverWeightSpace V a ≠ ⊥ ↔ ∃ i, E i = a := by
  refine ⟨fun h ↦ by_contra fun hi ↦ h (eq_bot_iff.mpr fun ξ hξ ↦
    b.eq_zero_of_inner_eq_zero fun i ↦
      inner_eq_zero_of_mem_coverWeightSpace hV hξ fun h' ↦ hi ⟨i, h'⟩), ?_⟩
  rintro ⟨i, rfl⟩ h
  have hi : b i ∈ coverWeightSpace V (E i) := fun x ↦ hV x i
  exact b.orthonormal.ne_zero i ((mem_bot ℂ).mp (h ▸ hi))

end CftAnyons
