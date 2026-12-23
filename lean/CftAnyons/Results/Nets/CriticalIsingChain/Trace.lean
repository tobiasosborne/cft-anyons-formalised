/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Trace
import CftAnyons.Results.Nets.MajoranaRingHeat.DiagonalLimit
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Convergence of the traces of diagonal heats

Part of the module `critical-ising-chain`, and the companion of
`CftAnyons.exists_heatLimit_of_diagonal`: under the same bounds on the energies the traces of the
heats converge to the partition function of the limit.
-/

public section

open Filter Topology

namespace CftAnyons

/-- Let the generators `R r` be diagonal with the energies `E' r` on nested finite sets of labels
that exhaust `κ`. If the energies converge to `E`, are at least a fixed multiple of `E`, and the
partition functions of `E` are finite, then the traces of the heats converge. -/
theorem tendsto_trace_of_diagonal {κ : Type*} {E : κ → ℝ}
    (hs : ∀ t : ℝ, 0 < t → Summable fun k ↦ Real.exp (-(t * E k)))
    {K : ℕ → Type*} [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
    [∀ r, CompleteSpace (K r)] {ι : ℕ → Type*} [∀ r, Finite (ι r)]
    (a : ∀ r, HilbertBasis (ι r) ℂ (K r)) {f : ∀ r, ι r → κ}
    (hf : ∀ r, Function.Injective (f r)) (hfκ : ∀ k, ∀ᶠ r in atTop, k ∈ Set.range (f r))
    {R : ∀ r, K r →L[ℂ] K r} {E' : ℕ → κ → ℝ}
    (hR : ∀ r i, R r (a r i) = (E' r (f r i) : ℂ) • a r i)
    {θ : ℝ} (hθ : 0 < θ) (hE' : ∀ r i, θ * E (f r i) ≤ E' r (f r i))
    (hlim : ∀ k, Tendsto (fun r ↦ E' r k) atTop (𝓝 (E k))) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r ↦ LinearMap.trace ℂ _ (NormedSpace.exp ((-t : ℂ) • R r)).toLinearMap) atTop
      (𝓝 ((∑' k, Real.exp (-(t * E k)) : ℝ) : ℂ)) := by
  classical
  have (r : ℕ) := Fintype.ofFinite (ι r)
  let w (r : ℕ) (k : κ) : ℝ := if k ∈ Set.range (f r) then Real.exp (-(t * E' r k)) else 0
  have htr (r : ℕ) : LinearMap.trace ℂ _ (NormedSpace.exp ((-t : ℂ) • R r)).toLinearMap =
      ((∑' k, w r k : ℝ) : ℂ) := by
    have hw : ∑' k, w r k = ∑ i, Real.exp (-(t * E' r (f r i))) := by
      rw [← tsum_fintype (L := .unconditional _),
        ← (hf r).tsum_eq (f := w r) fun k hk ↦ by
          by_contra h
          exact hk (ite_eq_right h)]
      exact tsum_congr fun i ↦ ite_eq_left ⟨i, rfl⟩
    rw [LinearMap.trace_eq_sum_inner _ (a r).toOrthonormalBasis, hw, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [HilbertBasis.coe_toOrthonormalBasis, ContinuousLinearMap.coe_coe,
      exp_neg_smul_apply (hR r i) t, inner_smul_right, inner_self_eq_norm_sq_to_K,
      (a r).orthonormal.1 i]
    simp
  simp_rw [htr]
  refine (Complex.continuous_ofReal.tendsto _).comp (tendsto_tsum_of_dominated_convergence
    (bound := fun k ↦ Real.exp (-(t * θ * E k))) (hs _ (by positivity)) (fun k ↦ ?_)
    (Eventually.of_forall fun r k ↦ ?_))
  · refine Tendsto.congr' ?_ ((Real.continuous_exp.tendsto _).comp ((hlim k).const_mul t).neg)
    filter_upwards [hfκ k] with r hr
    exact (ite_eq_left hr).symm
  · by_cases hk : k ∈ Set.range (f r)
    · obtain ⟨i, rfl⟩ := hk
      rw [show w r (f r i) = _ from ite_eq_left ⟨i, rfl⟩, Real.norm_eq_abs, Real.abs_exp, mul_assoc]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hE' r i) ht.le))
    · rw [show w r k = 0 from ite_eq_right hk, norm_zero]
      exact (Real.exp_pos _).le

end CftAnyons
