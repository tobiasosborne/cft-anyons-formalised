/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChargedGroupCode
public import CftAnyons.Defs.TrialTest
public import CftAnyons.Defs.TwistMatching
public import CftAnyons.Results.Carrier.CentreAveraging
public import CftAnyons.Results.Carrier.ProbeKernel

/-!
# The probe trials of a twist matching select the listed punctures

Module `probe-trials`. The trials made from a list of punctures and one dimension-weighted probe
satisfy the hypotheses under which the ring Hamiltonian with charged letters has its limits. They
test every puncture with the constant `1`, and at a listed puncture its own trial alone is selected.
The phase of a trial has the inverse twist of its puncture as its `N`-th power. That the inverse
twist is the inverse of the ribbon twist is not proved in the library.

## Main results

* `CategoryTheory.Center.probeTrials_hasGap`: the trials test every puncture with `σ = 1`.
* `CategoryTheory.Center.probeTrials_selects`: the trial `s` alone is selected at `ζ s`.
* `CategoryTheory.Center.markPhase_pow_smul_id`: the phase of the mark and the inverse twist.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

/-- The trials of a list of punctures with a dimension-weighted probe test every puncture `z` with
the constant `1`, whether `z` is in the list or not. `module: probe-trials.gap` -/
theorem probeTrials_hasGap {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {ζ : ι → Puncture C} (c c' : C) [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ)
    (h : ∀ s, probeAfter (ζ s).obj.obj c c' κ ≫ (probeAfter (ζ s).obj.obj c c' κ)† = 𝟙 _ ∧
      probeBefore (ζ s).obj.obj c c' κ ≫ (probeBefore (ζ s).obj.obj c c' κ)† = 𝟙 _)
    (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] :
    (probeTrials ζ c c' κ h).HasGap z a' (fun _ ↦ c') 1 := by
  intro s f g
  obtain ⟨k, hk, hle⟩ :=
    (probe_test z (ζ s).obj.obj hz (ζ s).obj.property a' c c' hκ f g).2
  refine ⟨k.f, k.f, hk, ?_⟩
  rw [one_pow, one_mul]
  exact hle

/-- For a twist matching the trial `s` alone is selected at the puncture `ζ s`, with the normalised
identity of `ζ s`. `module: probe-trials.selects` -/
theorem probeTrials_selects {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {ζ : ι → Puncture C} (c c' : C) [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ)
    (h : ∀ s, probeAfter (ζ s).obj.obj c c' κ ≫ (probeAfter (ζ s).obj.obj c c' κ)† = 𝟙 _ ∧
      probeBefore (ζ s).obj.obj c c' κ ≫ (probeBefore (ζ s).obj.obj c c' κ)† = 𝟙 _)
    {spin : ι → ℝ} (hζ : IsTwistMatching ζ spin) (s : ι) :
    (probeTrials ζ c c' κ h).Selects (ζ s).obj.obj (ζ s).dual (fun _ ↦ c') s (ζ s).unitVector := by
  have hz := (ζ s).obj.property
  obtain ⟨f₁, ⟨t, rfl⟩, hnorm, hsol, hline⟩ := exists_probe_kernel_line (ζ s).obj.obj hz
    (ζ s).dual c c' hκ (hζ.simple s) (hζ.ne_zero s)
  have hsq (r : ℂ) : traceForm (ζ s).dual (r • 𝟙 (ζ s).obj.obj.1) (r • 𝟙 (ζ s).obj.obj.1) =
      (‖r‖ ^ 2 : ℝ) * traceForm (ζ s).dual (𝟙 (ζ s).obj.obj.1) (𝟙 (ζ s).obj.obj.1) := by
    rw [traceForm_smul_left, ← star_traceForm, traceForm_smul_left, star_mul', star_star,
      star_traceForm, ← mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hsq] at hnorm
  have ht : 0 < ‖t‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hnorm
  have hone : traceForm (ζ s).dual (𝟙 (ζ s).obj.obj.1) (𝟙 (ζ s).obj.obj.1) =
      ((‖t‖⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [inv_pow, Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_right hnorm
  have hunit : (ζ s).unitVector = (‖t‖ : ℂ) • 𝟙 (ζ s).obj.obj.1 := by
    rw [Puncture.unitVector, hone, Complex.ofReal_re, Real.sqrt_sq (by positivity), inv_inv]
  have hu : (ζ s).unitVector = ((‖t‖ : ℂ) / t) • t • 𝟙 (ζ s).obj.obj.1 := by
    rw [hunit, smul_smul, div_mul_cancel₀ _ (norm_pos_iff.1 ht)]
  have hnorm' : traceForm (ζ s).dual (ζ s).unitVector (ζ s).unitVector = 1 := by
    rw [hunit, hsq, Complex.norm_real, norm_norm]
    exact hnorm
  have hsol' : probeReturn (ζ s).obj.obj (ζ s).obj.obj c c' κ (ζ s).unitVector =
      probeStart (ζ s).obj.obj (ζ s).obj.obj c c' κ (ζ s).unitVector := by
    rw [hu]
    exact (map_smul _ _ _).trans ((congrArg _ hsol.symm).trans (map_smul _ _ _).symm)
  have hback (x : ℂ) : x • t • 𝟙 (ζ s).obj.obj.1 = (x * (t / ‖t‖)) • (ζ s).unitVector := by
    rw [hunit, smul_smul, smul_smul, mul_assoc, div_mul_cancel₀ _ (by simpa using ht.ne')]
  refine ⟨hnorm', ⟨(ζ s).unitVector, hsol'⟩, fun f g hfg ↦ ?_, fun r hr f g hfg ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (hline f g hfg).2
    exact ⟨_, hx.trans (hback x)⟩
  · exact (probe_kernel_eq_zero (ζ s).obj.obj (ζ r).obj.obj hz (ζ r).obj.property (ζ s).dual c c'
      hκ (hζ.disjoint s r hr.symm) f g hfg).1

/-- The `N`-th power of the phase of the mark of `ζ s` is the inverse twist of `ζ s`, a scalar on a
simple puncture. That it is the inverse of the ribbon twist is not proved in the library.
`module: probe-trials.phase` -/
theorem markPhase_pow_smul_id {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {ζ : ι → Puncture C} {spin : ι → ℝ} (hζ : IsTwistMatching ζ spin) (s : ι) {N : ℕ}
    (hN : 0 < N) :
    markPhase (spin s) N ^ N • 𝟙 (ζ s).obj.obj.1 = inverseTwist (ζ s).obj.obj (ζ s).dual := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [← hζ.twist s, smul_smul, markPhase, ← Complex.exp_nat_mul, ← Complex.exp_add]
  convert one_smul ℂ _
  convert Complex.exp_zero using 2
  field_simp
  ring

end CategoryTheory.Center
