/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Bounded holomorphic functions on a strip with real boundary values

Such a function is constant.
-/

public section

open Complex Set Filter Asymptotics

namespace Complex

variable {a b : ℝ} {F : ℂ → ℂ} {C : ℝ}

/-- The imaginary part of a bounded holomorphic function on a horizontal strip is nonpositive if it
is nonpositive on the two boundary lines. -/
theorem im_nonpos_of_diffContOnCl_strip (hab : a < b) (hF : DiffContOnCl ℂ F (im ⁻¹' Ioo a b))
    (hC : ∀ z ∈ im ⁻¹' Icc a b, ‖F z‖ ≤ C) (ha : ∀ z, im z = a → (F z).im ≤ 0)
    (hb : ∀ z, im z = b → (F z).im ≤ 0) {z : ℂ} (hz : z ∈ im ⁻¹' Icc a b) : (F z).im ≤ 0 := by
  have hn (w : ℂ) : ‖exp (-I * F w)‖ = Real.exp (F w).im := by simp [norm_exp]
  have key : ‖exp (-I * F z)‖ ≤ 1 := by
    refine PhragmenLindelof.horizontal_strip (f := fun w ↦ exp (-I * F w))
      (differentiable_exp.comp_diffContOnCl (hF.const_smul (-I)))
      ⟨0, div_pos Real.pi_pos (sub_pos.mpr hab), 0, ?_⟩ (fun w hw ↦ ?_) (fun w hw ↦ ?_) hz.1 hz.2
    · refine IsBigO.of_bound (Real.exp C) ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
      rw [hn]
      simpa using (im_le_norm _).trans (hC w (Ioo_subset_Icc_self hw))
    · exact (hn w).trans_le (Real.exp_le_one_iff.mpr (ha w hw))
    · exact (hn w).trans_le (Real.exp_le_one_iff.mpr (hb w hw))
  rwa [hn, Real.exp_le_one_iff] at key

/-- A bounded holomorphic function on a horizontal strip with real values on the two boundary lines
is constant on the closed strip. -/
theorem exists_eq_const_of_diffContOnCl_strip (hab : a < b)
    (hF : DiffContOnCl ℂ F (im ⁻¹' Ioo a b)) (hC : ∀ z ∈ im ⁻¹' Icc a b, ‖F z‖ ≤ C)
    (ha : ∀ z, im z = a → (F z).im = 0) (hb : ∀ z, im z = b → (F z).im = 0) :
    ∃ c, ∀ z ∈ im ⁻¹' Icc a b, F z = c := by
  have him (z : ℂ) (hz : z ∈ im ⁻¹' Icc a b) : (F z).im = 0 := by
    refine le_antisymm (im_nonpos_of_diffContOnCl_strip hab hF hC (fun w hw ↦ (ha w hw).le)
      (fun w hw ↦ (hb w hw).le) hz) ?_
    simpa using im_nonpos_of_diffContOnCl_strip hab hF.neg (by simpa using hC)
      (fun w hw ↦ by simp [ha w hw]) (fun w hw ↦ by simp [hb w hw]) hz
  have hopen : IsOpen (im ⁻¹' Ioo a b) := isOpen_Ioo.preimage continuous_im
  have hconn : IsConnected (im ⁻¹' Ioo a b) :=
    ⟨(nonempty_Ioo.mpr hab).preimage im_surjective,
      ((convex_Ioo a b).linear_preimage imLm).isPreconnected⟩
  obtain ⟨c, hc⟩ := (hF.1.analyticOnNhd hopen).eq_const_of_im_eq_const (c₀ := 0)
    (fun z hz ↦ by simpa using him z (Ioo_subset_Icc_self hz)) hopen hconn
  have hcl : closure (im ⁻¹' Ioo a b) = im ⁻¹' Icc a b := by
    rw [closure_preimage_im, closure_Ioo hab.ne]
  exact ⟨c, fun z hz ↦ (show EqOn F (fun _ ↦ c) _ from hc).of_subset_closure hF.2
    continuousOn_const subset_closure subset_rfl (hcl ▸ hz)⟩

end Complex
