/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.StripUnitary
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Order.Prod.Lex.Basic
import CftAnyons.ForMathlib.HilbertBasisDiagonal
import CftAnyons.Results.Limits.SmearedProbe
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The heat of a rotation group with a diagonal basis

Module `majorana-heat`. Let the unitaries `R t` be diagonal in a Hilbert basis `b` with the phases
`exp (i t E i)`, where the energies `E i` are nonnegative, vanish at one index `o` only, and have
finite partition functions `∑ i, exp (-t E i)`. Then the operator `X` with the eigenvalues
`exp (-E i)` is a heat for the vector `b o` and the rotations `x ↦ R (2 π x)`, and the unitaries
`R t` are the strip unitaries of `X`. In terms of the generator `D` with `D (b i) = E i • b i` this
says `R t = exp (i t D)` and `X = exp (-D)`.

The energies of the free fermion are the sums of `n + 1 / 2` over the finite sets of modes `n`, and
their partition function is finite.

## Main results

* `CftAnyons.exists_heat_of_hilbertBasis`: the heat and its strip unitaries.
* `CftAnyons.summable_exp_neg_sum_half_integer`: the partition function of the fermion energies.
-/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

/-- Unitaries that are diagonal in a Hilbert basis, with nonnegative energies that vanish at exactly
one index and have a finite partition function at every positive time, have a heat `X` with the
eigenvalues `exp (-E i)`, and they are the strip unitaries of `X`. The rotations of the heat have
period one turn, hence the factor `2 π`. `module: majorana-heat.diagonal` -/
theorem exists_heat_of_hilbertBasis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (o : ι) (E : ι → ℝ) (hE : ∀ i, 0 ≤ E i)
    (ho : ∀ i, E i = 0 ↔ i = o) (hs : ∀ t : ℝ, 0 < t → Summable fun i ↦ Real.exp (-(t * E i)))
    (R : ℝ → unitary (H →L[ℂ] H))
    (hR : ∀ t i, (R t : H →L[ℂ] H) (b i) = Complex.exp (t * E i * Complex.I) • b i) :
    ∃ X : H →L[ℂ] H, (∀ i, X (b i) = (Real.exp (-E i) : ℂ) • b i) ∧
      NetDynamics (b o) (fun x ↦ R (2 * Real.pi * x)) X ∧
      ∀ t, (R t : H →L[ℂ] H) = stripUnitary X t := by
  have hle (i : ι) : Real.exp (-E i) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hE i))
  obtain ⟨X, hX⟩ := b.exists_apply_eq_smul (a := fun i ↦ (Real.exp (-E i) : ℂ)) zero_le_one
    fun i ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using hle i
  have hcoord := b.inner_apply_of_apply_eq_smul hX
  have h0 : 0 ≤ X := b.nonneg_of_apply_eq_smul (fun i ↦ (Real.exp_pos _).le) hX
  have h1 : X ≤ 1 := b.le_one_of_apply_eq_smul hle hX
  have hinj : Function.Injective X := by
    refine (injective_iff_map_eq_zero X).mpr fun ξ hξ ↦ b.repr.map_eq_zero_iff.mp ?_
    ext i
    have h := hcoord i ξ
    rw [hξ, inner_zero_right, eq_comm, mul_eq_zero] at h
    simpa [b.repr_apply_apply] using
      h.resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  refine ⟨X, hX, ⟨b.orthonormal.1 o, h0, h1, hinj, ?_, fun ξ hξ ↦ ?_, fun t ht ↦ ?_,
    fun x ↦ b.ext_clm fun i ↦ ?_⟩, fun t ↦ b.ext_clm fun i ↦ ?_⟩
  · rw [hX, (ho o).mpr rfl, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
  · refine ⟨⟪b o, ξ⟫_ℂ, (b.hasSum_repr ξ).unique ?_⟩
    rw [← b.repr_apply_apply]
    refine hasSum_single o fun i hi ↦ ?_
    rw [b.repr_apply_apply]
    have h := hcoord i ξ
    rw [hξ, eq_comm, mul_left_eq_self₀, Complex.ofReal_eq_one, Real.exp_eq_one_iff,
      neg_eq_zero, ho] at h
    rw [h.resolve_left hi, zero_smul]
  · have hXt (i : ι) : (X ^ t) (b i) = ((Real.exp (-(t * E i)) : ℝ) : ℂ) • b i := by
      rw [ContinuousLinearMap.rpow_apply_of_apply_eq_smul_of_nonneg h0 ht.le (hX i),
        ← Real.exp_mul, neg_mul, mul_comm (E i)]
    refine ne_top_of_le_ne_top (b := ∑' i, ‖((Real.exp (-(t * E i)) : ℝ) : ℂ)‖ₑ) ?_ <|
      iSup_le fun n ↦ iSup_le fun e ↦ iSup_le fun f ↦ iSup_le fun he ↦ iSup_le fun hf ↦
        b.sum_eNorm_inner_apply_le hXt he hf
    simp_rw [← ofReal_norm, Complex.norm_real]
    exact (hs t ht).norm.tsum_ofReal_ne_top
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hX, hR, map_smul,
      map_smul, hX, hR, smul_comm]
  · rw [hR, stripUnitary_apply_of_apply_eq_smul X h0 h1 hinj _ (Real.exp_pos _) _ (hX i),
      Real.log_exp, Complex.ofReal_neg, mul_neg, neg_neg]

/-- The partition function of the free fermion is finite: the energies are the sums of `n + 1 / 2`
over the finite sets of modes. `module: majorana-heat.sum` -/
theorem summable_exp_neg_sum_half_integer {t : ℝ} (ht : 0 < t) :
    Summable fun S : Finset ℕ ↦ Real.exp (-(t * ∑ n ∈ S, ((n : ℝ) + 1 / 2))) := by
  have hq : Summable fun n : ℕ ↦ Real.exp (-(t * ((n : ℝ) + 1 / 2))) := by
    refine ((Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ht)).mul_left
      (Real.exp (-(t / 2)))).congr fun n ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  refine (summable_finsetProd_of_summable_nonneg (fun n ↦ (Real.exp_pos _).le) hq).congr
    fun S ↦ ?_
  rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]

/-- The partition function of the two branches is finite. -/
theorem summable_exp_neg_twoBranchEnergy {t : ℝ} (ht : 0 < t) :
    Summable fun S : Finset (Fin 2 ×ₗ ℕ) ↦
      Real.exp (-(t * ∑ p ∈ S, (((ofLex p).2 : ℝ) + 1 / 2))) := by
  have h₁ : Summable fun n : ℕ ↦ Real.exp (-(t * ((n : ℝ) + 1 / 2))) := by
    simpa [Function.comp_def] using
      (summable_exp_neg_sum_half_integer ht).comp_injective Finset.singleton_injective
  have h₂ : Summable fun p : Fin 2 ×ₗ ℕ ↦ Real.exp (-(t * (((ofLex p).2 : ℝ) + 1 / 2))) := by
    have h := (Summable.of_finite (f := fun _ : Fin 2 ↦ (1 : ℝ))).mul_of_nonneg h₁
      (fun _ ↦ zero_le_one) fun _ ↦ (Real.exp_pos _).le
    simpa [Function.comp_def] using h.comp_injective (ofLex (α := Fin 2 × ℕ)).injective
  refine (summable_finsetProd_of_summable_nonneg (fun p ↦ (Real.exp_pos _).le) h₂).congr fun S ↦ ?_
  rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]

end CftAnyons
