/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExteriorComparison
public import CftAnyons.Defs.RationalVacuumNet
public import CftAnyons.Defs.SectorData
public import CftAnyons.Defs.SectorSpins
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.ExteriorExample
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.RigidityFromChargeCancellation
import CftAnyons.Results.Nets.SectorExamples
import CftAnyons.Results.Nets.SectorTowerExists
import CftAnyons.Results.Nets.SpatialSplit

/-!
# One finite spin tower for a list of sectors and the vacuum

The net side of the main theorem on finite lists of sectors, for the list with the vacuum added.
-/

public section

open ContinuousLinearMap Filter Topology

namespace CftAnyons

universe w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}

/-- With the vacuum added, all members of a list of sectors of a rational vacuum net are sectors.
`module: sector-tower-vacuum.sectors` -/
theorem IsRationalVacuumNet.isSectorOf_withVacuum (hA : IsRationalVacuumNet A Rot X₀) {ι : Type*}
    {S : ι → SectorData H} (hS : ∀ s, (S s).IsSectorOf A Rot) (o : Option ι) :
    (SectorData.withVacuum Rot X₀ S o).IsSectorOf A Rot := by
  obtain _ | s := o
  · have := hA.dynamics.separableSpace
    exact CircleNet.isCovariantSector_vacuum
      ((hA.split.hasSpatialSplit A hA.rotation hA.additive hA.haag).isIrreducible hA.haag)
      hA.rotation hA.dynamics
  · exact hS s

/-- One finite spin tower of a rational vacuum net carries spins of the vacuum and of every member
of a finite list of sectors. The encodings of the vacuum are those of the tower, and every member
has the comparison on the exterior of short arcs, for arcs shorter than `ℓ < 1` turns.
`module: sector-tower-vacuum.tower` -/
theorem IsRationalVacuumNet.exists_spinTower_option (hA : IsRationalVacuumNet A Rot X₀) {ι : Type*}
    [Finite ι] {S : ι → SectorData H} (hS : ∀ s, (S s).IsSectorOf A Rot) {ℓ : ℝ} (hℓ : ℓ < 1) :
    ∃ (F : FiniteSpinTower A Rot X₀)
      (T : ∀ o : Option ι, SectorSpins F (SectorData.withVacuum Rot X₀ S o).π
        (SectorData.withVacuum Rot X₀ S o).U (SectorData.withVacuum Rot X₀ S o).X
        (SectorData.withVacuum Rot X₀ S o).spin),
      (T none).T = F.T ∧ (∀ k, F.n k = 8 * 2 ^ k) ∧ (∀ k, (F.n k : ℝ) ^ 2 ≤ F.c k) ∧
      ∀ o, F.HasExteriorComparison (SectorData.withVacuum Rot X₀ S o).π (T o).T ℓ := by
  have := hA.dynamics.separableSpace
  have hin := hA.additive.isInnerContinuous hA.rotation
  obtain ⟨V, hV, hVc⟩ := hA.implementers
  obtain ⟨C, -, F, T, -, -, -, -, hCn, hn, -, -, hc, -, -, -, -, -, -, -, -, -, hext⟩ :=
    A.exists_sector_tower hA.rotation hA.additive hA.haag
      (hA.split.hasSpatialSplit A hA.rotation hA.additive hA.haag) hV hVc
      ((CircleNet.hasLocalRigidity_iff_hasChargeCancellation hA.haag hA.additive hin).2 hA.rigid)
      hA.dynamics hS hℓ
  obtain ⟨T₀, -, hT₀, -⟩ := F.exists_sectorSpins_vacuum
  have hF (k : ℕ) : F.n k = 8 * 2 ^ k := by rw [hn, hCn]
  refine ⟨F, fun o ↦ match o with | none => T₀ | some s => T s, hT₀, hF, hc, ?_⟩
  rintro (_ | s)
  · have hlim : Tendsto F.n atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hF k).symm ▸ (Nat.lt_two_pow_self (n := k)).le.trans
        (Nat.le_mul_of_pos_left _ (by norm_num))) tendsto_id
    refine hT₀ ▸ A.hasExteriorComparison_vacuum hlim _ F.T (fun ξ η ↦ ?_) ℓ
    have h (k : ℕ) : inner ℂ (F.T k η) (F.T k ξ) = inner ℂ η (F.P k ξ) := by
      rw [← F.adjoint_comp_T k, comp_apply, adjoint_inner_right]
    simpa only [h] using tendsto_const_nhds.inner (F.tendsto_P ξ)
  · exact hext s

end CftAnyons
