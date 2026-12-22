/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.NetDynamics
import CftAnyons.ForMathlib.CountableIsometries
import CftAnyons.ForMathlib.HilbertBasisDiagonal
import CftAnyons.ForMathlib.PeriodicUnitaryEigenbasis
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Every rotation covariant net on a separable space has a heat

Module `rotation-heat`. The mere existence of a heat restricts no rotation covariant net on a
separable space. The heat built here is chosen by hand: it is diagonal in a basis of common
eigenvectors of the rotations, with arbitrary summable weights. It has nothing to do with a
Hamiltonian of the net, and the result is no evidence for the final theorem of the project.

## Main results

* `CftAnyons.exists_netDynamics`: the heat.
-/

@[expose] public section

open TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace CftAnyons

/-- Countably many weights: one at `o`, strictly between zero and one elsewhere, and with a finite
sum of `t`-th powers for every `t > 0`. -/
private theorem exists_weights {ι : Type*} [Countable ι] (o : ι) :
    ∃ w : ι → ℝ, w o = 1 ∧ (∀ i, 0 < w i) ∧ (∀ i, w i ≤ 1) ∧ (∀ i, w i = 1 → i = o) ∧
      ∀ t : ℝ, 0 < t → Summable fun i ↦ w i ^ t := by
  classical
  obtain ⟨ν, hν⟩ := Countable.exists_injective_nat ι
  let v : ι → ℝ := fun i ↦ Real.exp (-(ν i + 1))
  have hv (i : ι) : v i < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  refine ⟨Function.update v o 1, by simp, fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases h : i = o <;> simp [h, v, Real.exp_pos]
  · by_cases h : i = o <;> simp [h, (hv i).le]
  · by_contra h
    exact (hv i).ne (by simpa [h] using hi)
  · have hgeo : Summable fun n : ℕ ↦ Real.exp (-t) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have hs : Summable fun i ↦ v i ^ t := by
      refine ((hgeo.comp_injective hν).mul_left (Real.exp (-t))).congr fun i ↦ ?_
      simp only [Function.comp_apply, v]
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_mul]
      ring_nf
    refine (hs.update o 1).congr fun i ↦ ?_
    by_cases h : i = o
    · subst h; simp
    · simp [h]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every net on the circle with a rotation group, on a separable Hilbert space, has a heat for its
vacuum and its rotations. So the mere existence of a heat restricts no rotation covariant net on a
separable space. The heat constructed here has nothing to do with a Hamiltonian of the net: it uses
the rotations and the vacuum only, not the local algebras, and its weights are arbitrary. The result
is no evidence for the final theorem of the project. `module: rotation-heat.exists` -/
theorem exists_netDynamics [SeparableSpace H] {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (hR : A.IsRotationCovariant R) : ∃ X : H →L[ℂ] H, NetDynamics A.vacuum R X := by
  obtain ⟨ι, b, o, m, ho, hm⟩ := exists_hilbertBasis_of_periodic_unitary hR.map_add hR.map_one
    hR.continuous A.vacuum_norm hR.vacuum
  have := b.orthonormal.countable
  obtain ⟨w, hwo, hpos, hle, hone, hsum⟩ := exists_weights o
  obtain ⟨X, hX⟩ := b.exists_apply_eq_smul (a := fun i ↦ (w i : ℂ)) zero_le_one fun i ↦ by
    simpa [abs_of_pos (hpos i)] using hle i
  have hcoord := b.inner_apply_of_apply_eq_smul hX
  have h0 : 0 ≤ X := b.nonneg_of_apply_eq_smul (fun i ↦ (hpos i).le) hX
  refine ⟨X, A.vacuum_norm, h0, b.le_one_of_apply_eq_smul hle hX, ?_, ?_, fun ξ hξ ↦ ?_,
    fun t ht ↦ ?_, fun x ↦ b.ext_clm fun i ↦ ?_⟩
  · refine (injective_iff_map_eq_zero X).mpr fun ξ hξ ↦ b.repr.map_eq_zero_iff.mp ?_
    ext i
    have h := hcoord i ξ
    rw [hξ, inner_zero_right, eq_comm, mul_eq_zero] at h
    simpa [b.repr_apply_apply] using h.resolve_left (by exact_mod_cast (hpos i).ne')
  · rw [← ho, hX, hwo, Complex.ofReal_one, one_smul]
  · refine ⟨⟪b o, ξ⟫_ℂ, (b.hasSum_repr ξ).unique ?_⟩
    rw [← ho, ← b.repr_apply_apply]
    refine hasSum_single o fun i hi ↦ ?_
    rw [b.repr_apply_apply]
    have h := hcoord i ξ
    rw [hξ, eq_comm, mul_left_eq_self₀] at h
    rw [h.resolve_left fun h1 ↦ hi (hone i (by exact_mod_cast h1)), zero_smul]
  · have hXt (i : ι) : (X ^ t) (b i) = ((w i ^ t : ℝ) : ℂ) • b i :=
      ContinuousLinearMap.rpow_apply_of_apply_eq_smul_of_nonneg h0 ht.le (hX i)
    refine ne_top_of_le_ne_top (b := ∑' i, ‖((w i ^ t : ℝ) : ℂ)‖ₑ) ?_ <|
      iSup_le fun n ↦ iSup_le fun e ↦ iSup_le fun f ↦ iSup_le fun he ↦ iSup_le fun hf ↦
        b.sum_eNorm_inner_apply_le hXt he hf
    simp_rw [← ofReal_norm, Complex.norm_real]
    exact (hsum t ht).norm.tsum_ofReal_ne_top
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hX, hm, map_smul,
      map_smul, hX, hm, smul_comm]

end CftAnyons
