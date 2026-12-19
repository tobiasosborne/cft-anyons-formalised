/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The energy band of a heat -/

@[expose] public section

open scoped Topology

namespace CftAnyons

/-- The energy band of a heat `X` at threshold `r`: the value at `X`, under the real
continuous functional calculus, of the indicator of `[r, ∞)`. When that indicator is
continuous on the spectrum of a self-adjoint `X`, this is the spectral projection for the
part of the spectrum in `[r, ∞)`; otherwise it is Mathlib's junk value `0`.
`db: energy-band` -/
noncomputable def energyBand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : H →L[ℂ] H) (r : ℝ) : H →L[ℂ] H :=
  cfc (Set.indicator (Set.Ici r) (1 : ℝ → ℝ)) X

/-- The energy band at a threshold outside the spectrum of a positive operator is a
projection: the indicator is then continuous on the spectrum. `db: energy-band` -/
theorem isStarProjection_energyBand {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : H →L[ℂ] H} (h0 : 0 ≤ X) {r : ℝ}
    (hr : r ∉ spectrum ℝ X) : IsStarProjection (energyBand X r) := by
  have _hsa : IsSelfAdjoint X :=
    ((ContinuousLinearMap.isPositive_iff' X).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp h0)).1
  set f : ℝ → ℝ := Set.indicator (Set.Ici r) 1 with hf_def
  have hf : ContinuousOn f (spectrum ℝ X) := by
    intro x hx
    have hxr : x ≠ r := fun h ↦ hr (h ▸ hx)
    rcases lt_or_gt_of_ne hxr with h | h
    · apply ContinuousAt.continuousWithinAt
      have hev : f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [isOpen_Iio.mem_nhds h] with y hy
        have hny : y ∉ Set.Ici r := by
          rw [Set.mem_Ici]
          exact not_le.mpr hy
        simp [hf_def, Set.indicator_of_notMem hny]
      exact Filter.EventuallyEq.continuousAt hev
    · apply ContinuousAt.continuousWithinAt
      have hev : f =ᶠ[𝓝 x] (fun _ ↦ 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds h] with y hy
        have hny : y ∈ Set.Ici r := le_of_lt hy
        simp [hf_def, Set.indicator_of_mem hny]
      exact Filter.EventuallyEq.continuousAt hev
  have hid : energyBand X r * energyBand X r = energyBand X r := by
    change cfc f X * cfc f X = cfc f X
    rw [← cfc_mul f f X hf hf]
    congr 1
    funext y
    by_cases hy : y ∈ Set.Ici r
    · simp [hf_def, Set.indicator_of_mem hy]
    · simp [hf_def, Set.indicator_of_notMem hy]
  refine ⟨hid, ?_⟩
  change IsSelfAdjoint (cfc f X)
  exact IsSelfAdjoint.cfc

end CftAnyons
