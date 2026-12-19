/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SmoothDomain
public import CftAnyons.Defs.StageComparison
public import CftAnyons.Defs.StripGenerator
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # Strip systems with uniform commutator bounds -/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

attribute [local instance] LieRing.ofAssociativeRing

namespace CftAnyons

variable {ι : Type*}

/-- Stage strips and their strong limits, with non-escape on a dense set at label zero and uniform
commutator bounds through order `R` on the smooth domain of the reference generator.
The positivity and injectivity fields put the stage generators in the valid regime of
`stripGenerator`. Positivity and `h > 0` in the non-escape field also rule out the real-power
calculus's junk operator `0` from failed side conditions. `db: strip-system` -/
structure StripSystem (l : Filter ι) (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] (𝓗 : Type*)
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (κ : Type*) [Zero κ] (R : ℕ) where
  /-- The stage embedding. -/
  S : StageEmbedding l H 𝓗
  /-- The stage strips. -/
  T : ∀ i, κ → H i →L[ℂ] H i
  /-- Each stage strip is positive. -/
  T_nonneg : ∀ i p, 0 ≤ T i p
  /-- Each stage strip is a contraction. -/
  T_le_one : ∀ i p, T i p ≤ 1
  /-- The stage strips are injective. -/
  T_injective : ∀ i p, Function.Injective (T i p)
  /-- The limiting strips. -/
  X : κ → 𝓗 →L[ℂ] 𝓗
  /-- The embedded stage strips converge strongly to the limiting strips. -/
  tendsto_T : ∀ p ξ, Tendsto (fun i ↦ S.J i (T i p (S.Λ i ξ))) l (𝓝 (X p ξ))
  /-- The dense set on which non-escape is required. -/
  N : Set 𝓗
  /-- Density of the set used for non-escape. -/
  dense_N : Dense N
  /-- At small positive thickness the reference strip loses arbitrarily little mass on `N`. -/
  norm_sq_sub_le : ∀ ξ ∈ N, ∀ ε > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) h₀, ∀ᶠ i in l,
    ‖ξ‖ ^ 2 - ε ≤ (⟪S.Λ i ξ, (T i 0 ^ h) (S.Λ i ξ)⟫_ℂ).re
  /-- The stage generators acting on the smooth domain of the reference generator. -/
  gen : ∀ i, κ → Module.End ℂ (smoothDomain (T i 0))
  /-- Each action agrees with the corresponding strip generator on the smooth domain. -/
  gen_spec : ∀ i p (z : smoothDomain (T i 0)),
    ∃ hz : (z : H i) ∈ (stripGenerator (T i p)).domain,
      (gen i p z : H i) = stripGenerator (T i p) ⟨z, hz⟩
  /-- The uniform bounds indexed by commutator order and label. -/
  c : ℕ → κ → ℝ
  /-- The commutator bounds are nonnegative. -/
  c_nonneg : ∀ r p, 0 ≤ c r p
  /-- Bounds on iterated commutators with one plus the reference generator. -/
  norm_comm_le : ∀ i p, ∀ r ≤ R, ∀ z,
    ‖((((fun B ↦ ⁅1 + gen i 0, B⁆)^[r]) (gen i p) z : smoothDomain (T i 0)) : H i)‖ ≤
      c r p * ‖((1 + gen i 0) z : H i)‖

private noncomputable def halfStrip : ℂ →L[ℂ] ℂ :=
  algebraMap ℝ (ℂ →L[ℂ] ℂ) (1 / 2)

private theorem halfStrip_nonneg : 0 ≤ halfStrip := by
  rw [halfStrip, ← map_zero (algebraMap ℝ (ℂ →L[ℂ] ℂ))]
  apply (algebraMap_le_iff_le_spectrum (cfc_predicate_algebraMap (1 / 2 : ℝ))).2
  rw [CFC.spectrum_algebraMap_eq]
  rintro x hx
  rw [Set.mem_singleton_iff.mp hx]
  norm_num

private theorem halfStrip_le_one : halfStrip ≤ 1 := by
  rw [halfStrip, ← map_one (algebraMap ℝ (ℂ →L[ℂ] ℂ))]
  apply (le_algebraMap_iff_spectrum_le (cfc_predicate_algebraMap (1 / 2 : ℝ))).2
  rw [CFC.spectrum_algebraMap_eq]
  rintro x hx
  rw [Set.mem_singleton_iff.mp hx]
  norm_num

private theorem halfStrip_apply (z : ℂ) : halfStrip z = (1 / 2 : ℝ) • z := by
  simp [halfStrip, Algebra.algebraMap_eq_smul_one]

private theorem halfStrip_rpow_apply (h : ℝ) (z : ℂ) :
    (halfStrip ^ h) z = ((1 / 2 : ℝ) ^ h) • z := by
  rw [CFC.rpow_eq_cfc_real halfStrip_nonneg, halfStrip, cfc_algebraMap]
  simp [Algebra.algebraMap_eq_smul_one]

private theorem logResolvent_halfStrip_apply (z : ℂ) :
    logResolvent halfStrip z = (1 + Real.log 2)⁻¹ • z := by
  rw [logResolvent, halfStrip, cfc_algebraMap]
  simp [Algebra.algebraMap_eq_smul_one, sub_neg_eq_add]

private theorem one_add_log_two_pos : 0 < 1 + Real.log 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by norm_num))

private theorem mem_stripGenerator_halfStrip_domain (z : ℂ) :
    z ∈ (stripGenerator halfStrip).domain := by
  refine mem_stripGenerator_domain.mpr ⟨(1 + Real.log 2) • z, ?_⟩
  rw [logResolvent_halfStrip_apply, smul_smul, inv_mul_cancel₀ one_add_log_two_pos.ne', one_smul]

private theorem stripGenerator_halfStrip_apply (z : (stripGenerator halfStrip).domain) :
    stripGenerator halfStrip z = Real.log 2 • (z : ℂ) := by
  let L := (logResolvent halfStrip).toLinearMap
  let g := LinearMap.range (L.prod (LinearMap.id - L))
  have hg (x : ℂ × ℂ) (hx : x ∈ g) (hx₀ : x.1 = 0) : x.2 = 0 := by
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    change logResolvent halfStrip v = 0 at hx₀
    rw [logResolvent_halfStrip_apply, smul_eq_zero] at hx₀
    obtain rfl := hx₀.resolve_left (inv_ne_zero one_add_log_two_pos.ne')
    simp
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (g.mem_graph_toLinearPMap hg z)
  have hz : (1 + Real.log 2)⁻¹ • v = (z : ℂ) := by
    simpa [L, logResolvent_halfStrip_apply] using congrArg Prod.fst hv
  have ha : v - (z : ℂ) = stripGenerator halfStrip z := by
    have hv' := congrArg Prod.snd hv
    change v - logResolvent halfStrip v = stripGenerator halfStrip z at hv'
    simpa [logResolvent_halfStrip_apply, hz] using hv'
  rw [← ha, ← hz]
  calc
    v - (1 + Real.log 2)⁻¹ • v = (1 - (1 + Real.log 2)⁻¹) • v := by
      rw [sub_smul, one_smul]
    _ = Real.log 2 • (1 + Real.log 2)⁻¹ • v := by
      rw [smul_smul]
      congr 1
      field_simp [one_add_log_two_pos.ne']
      ring

-- Constant one-dimensional stages. The generator is log 2, and all positive-order
-- commutators with one plus this generator vanish.
noncomputable example (R : ℕ) : StripSystem atTop (fun _ : ℕ ↦ ℂ) ℂ (Fin 1) R := by
  let G : Module.End ℂ (smoothDomain halfStrip) := Real.log 2 • 1
  refine {
    S := {
      Λ := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
      norm_le_one := fun _ ↦ ContinuousLinearMap.norm_id_le
      tendsto_norm := fun _ ↦ tendsto_const_nhds
      J := fun _ ↦ LinearIsometry.id
      inner_Λ_left := fun _ _ _ ↦ rfl }
    T := fun _ _ ↦ halfStrip
    T_nonneg := fun _ _ ↦ halfStrip_nonneg
    T_le_one := fun _ _ ↦ halfStrip_le_one
    T_injective := fun _ _ x y h ↦ ?_
    X := fun _ ↦ halfStrip
    tendsto_T := fun _ _ ↦ tendsto_const_nhds
    N := Set.univ
    dense_N := dense_univ
    norm_sq_sub_le := ?_
    gen := fun _ _ ↦ G
    gen_spec := fun _ _ z ↦ ⟨mem_stripGenerator_halfStrip_domain z, by
      simpa only [G, LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul_of_tower]
        using (stripGenerator_halfStrip_apply ⟨z, mem_stripGenerator_halfStrip_domain z⟩).symm⟩
    c := fun _ _ ↦ 1
    c_nonneg := fun _ _ ↦ zero_le_one
    norm_comm_le := ?_ }
  · simpa only [halfStrip_apply, smul_right_inj (show (1 / 2 : ℝ) ≠ 0 by norm_num)] using h
  · intro ξ _ ε hε
    have hc : Continuous (fun h : ℝ ↦ (1 / 2 : ℝ) ^ h * ‖ξ‖ ^ 2) :=
      (Real.continuous_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).mul continuous_const
    have hlim : Tendsto (fun h : ℝ ↦ (1 / 2 : ℝ) ^ h * ‖ξ‖ ^ 2) (𝓝 0) (𝓝 (‖ξ‖ ^ 2)) := by
      have hh := hc.continuousAt (x := (0 : ℝ))
      change Tendsto _ _ (𝓝 ((1 / 2 : ℝ) ^ (0 : ℝ) * ‖ξ‖ ^ 2)) at hh
      simpa only [Real.rpow_zero, one_mul] using hh
    obtain ⟨h₀, hh₀, hh⟩ := Metric.eventually_nhds_iff.mp
      (hlim.eventually (eventually_gt_nhds (sub_lt_self _ hε)))
    refine ⟨h₀, hh₀, fun h hh' ↦ Eventually.of_forall fun _ ↦ ?_⟩
    change ‖ξ‖ ^ 2 - ε ≤ (⟪ξ, (halfStrip ^ h) ξ⟫_ℂ).re
    have hs : (⟪ξ, (halfStrip ^ h) ξ⟫_ℂ).re = (1 / 2 : ℝ) ^ h * ‖ξ‖ ^ 2 := by
      rw [halfStrip_rpow_apply]
      change (⟪ξ, (((1 / 2 : ℝ) ^ h : ℝ) : ℂ) • ξ⟫_ℂ).re = _
      rw [@inner_smul_right ℂ, Complex.re_ofReal_mul]
      exact congrArg ((1 / 2 : ℝ) ^ h * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) ξ)
    rw [hs]
    exact (hh (by simpa [Real.dist_eq, abs_of_pos hh'.1] using hh'.2)).le
  · intro _ _ r _ z
    cases r with
    | zero =>
      change ‖Real.log 2 • (z : ℂ)‖ ≤ 1 * ‖(z : ℂ) + Real.log 2 • (z : ℂ)‖
      have hP : (z : ℂ) + Real.log 2 • (z : ℂ) = (1 + Real.log 2) • (z : ℂ) := by
        rw [add_smul, one_smul]
      rw [hP, norm_smul, norm_smul, Real.norm_of_nonneg (Real.log_nonneg (by norm_num)),
        Real.norm_of_nonneg one_add_log_two_pos.le, one_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    | succ r =>
      have hG : ⁅1 + G, G⁆ = 0 := by simp [Ring.lie_def, add_mul, mul_add]
      have hzero : (fun B : Module.End ℂ (smoothDomain halfStrip) ↦ ⁅1 + G, B⁆)^[r] 0 = 0 :=
        Function.iterate_fixed (lie_zero _) r
      change ‖(((((fun B ↦ ⁅1 + G, B⁆)^[r + 1]) G) z) : ℂ)‖ ≤
        1 * ‖((1 + G) z : ℂ)‖
      rw [Function.iterate_succ_apply, hG, hzero]
      simp

end CftAnyons
