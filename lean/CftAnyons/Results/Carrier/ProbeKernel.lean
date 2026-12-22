/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.CentreAveraging
public import CftAnyons.Results.Fusion.SphericalTrace

/-!
# The kernel of the probe

Module `probe-kernel`. The start and return maps of a dimension-weighted probe agree on a line when
the trial puncture is the puncture of the ring, if this is simple in the centre, and only at zero
when there is no morphism between the two punctures.

## Main results

* `CategoryTheory.Center.exists_probe_kernel_line`: the line spanned by a normalised multiple of the
  identity.
* `CategoryTheory.Center.probe_kernel_eq_zero`: the kernel is zero for disjoint punctures.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

/-- For a puncture whose endomorphisms in the centre are scalars, the start and return maps of the
probe agree exactly on the line of a normalised multiple of the identity.
`module: probe-kernel.line` -/
theorem exists_probe_kernel_line {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' c c' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ)
    (hs : ∀ h : z ⟶ z, ∃ t : ℂ, h.f = t • 𝟙 z.1) (h₀ : 𝟙 z.1 ≠ 0) :
    ∃ f₀ : z.1 ⟶ z.1, (∃ t : ℂ, f₀ = t • 𝟙 z.1) ∧ traceForm a' f₀ f₀ = 1 ∧
      probeStart z z c c' κ f₀ = probeReturn z z c c' κ f₀ ∧
      ∀ f g, probeStart z z c c' κ f = probeReturn z z c c' κ g → f = g ∧ ∃ t : ℂ, f = t • f₀ := by
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℝ, 0 < n ∧ traceForm a' (𝟙 z.1) (𝟙 z.1) = n := by
    obtain ⟨hnn, hz₀⟩ := traceForm_pos a' (𝟙 z.1)
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hnn
    have e : traceForm a' (𝟙 z.1) (𝟙 z.1) = ((traceForm a' (𝟙 z.1) (𝟙 z.1)).re : ℂ) :=
      Complex.ext rfl him.symm
    exact ⟨_, hre.lt_of_ne fun h ↦ h₀ (hz₀.1 (by rw [e, ← h, Complex.ofReal_zero])), e⟩
  have hs₀ : (((√n)⁻¹ : ℝ) : ℂ) ≠ 0 := by simpa using (Real.sqrt_pos.2 hn).ne'
  have htest (f g : z.1 ⟶ z.1) := (probe_test z z hz hz a' c c' hκ f g).1
  refine ⟨(((√n)⁻¹ : ℝ) : ℂ) • 𝟙 z.1, ⟨_, rfl⟩, ?_, ?_, fun f g hfg ↦ ?_⟩
  · rw [traceForm_smul_left, ← star_traceForm, traceForm_smul_left, ← star_traceForm, hn']
    simp only [Complex.star_def, Complex.conj_ofReal, map_mul]
    norm_cast
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  · rw [map_smul, map_smul]
    exact congrArg _ ((htest _ _).2 ⟨rfl, 𝟙 z, rfl⟩)
  · obtain ⟨rfl, h, rfl⟩ := (htest f g).1 hfg
    obtain ⟨t, ht⟩ := hs h
    exact ⟨rfl, t / (((√n)⁻¹ : ℝ) : ℂ), by rw [ht, smul_smul, div_mul_cancel₀ _ hs₀]⟩

/-- For punctures without a nonzero morphism in the centre, the start and return maps of the probe
agree only at zero. `module: probe-kernel.empty` -/
theorem probe_kernel_eq_zero {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z q : Center C) (hz : z.2.IsUnitary) (hq : q.2.IsUnitary) (a' c c' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ)
    (hzq : ∀ h : z ⟶ q, h.f = 0) (f g : z.1 ⟶ q.1)
    (hfg : probeStart z q c c' κ f = probeReturn z q c c' κ g) : f = 0 ∧ g = 0 := by
  obtain ⟨rfl, h, rfl⟩ := (probe_test z q hz hq a' c c' hκ f g).1.1 hfg
  exact ⟨hzq h, hzq h⟩

end CategoryTheory.Center
