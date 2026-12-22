/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CentreProbe
public import CftAnyons.Results.Carrier.InducedHalfBraiding
public import CftAnyons.Results.Fusion.BendUnitary

/-!
# The dimension-weighted probe projects onto the morphisms of the centre
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

/-- Every unitary fusion category has a dimension-weighted probe.
`module: centre-averaging.exists` -/
theorem exists_isDimensionWeightedProbe (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ (c c' : C) (p : ExactPairing c c') (_ : @IsStandard C _ _ _ c c' p) (κ : c ⟶ c),
      IsDimensionWeightedProbe c c' κ := by
  obtain ⟨n, S, -, -, hS, -, hinj, hall⟩ := exists_standard_representatives C
  obtain ⟨c, v, hv, hv', hv₁⟩ := exists_orthogonal_biproduct n S
  obtain ⟨c', p, hp⟩ := hasStandardDuals C c
  exact ⟨c, c', p, hp, _, n, S, v, hS, hinj, hall, hv, hv', hv₁, rfl⟩

namespace Center

theorem centreAverage_projection {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z q : Center C) (hz : z.2.IsUnitary) (hq : q.2.IsUnitary) (c c' : C)
    [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c} (hκ : IsDimensionWeightedProbe c c' κ) :
    (∀ g, ∃ h : z ⟶ q, h.f = centreAverage z q c c' κ g) ∧
    (∀ h : z ⟶ q, centreAverage z q c c' κ h.f = h.f) ∧
    ∀ (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] (f g : z.1 ⟶ q.1),
      traceForm a' (centreAverage z q c c' κ f) g =
        traceForm a' f (centreAverage z q c c' κ g) := sorry

theorem probe_cup_isometry {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (q : Center C) (hq : q.2.IsUnitary) (c c' : C) [ExactPairing c c'] [IsStandard c c']
    {κ : c ⟶ c} (hκ : IsDimensionWeightedProbe c c' κ) :
    probeAfter q c c' κ ≫ (probeAfter q c c' κ)† = 𝟙 q.1 ∧
    probeBefore q c c' κ ≫ (probeBefore q c c' κ)† = 𝟙 q.1 := sorry

theorem probe_isometric {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z q : Center C) (hz : z.2.IsUnitary) (hq : q.2.IsUnitary) (a' c c' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ) (f g : z.1 ⟶ q.1) :
    traceForm a' (probeStart z q c c' κ f) (probeStart z q c c' κ g) = traceForm a' f g ∧
    traceForm a' (probeReturn z q c c' κ f) (probeReturn z q c c' κ g) = traceForm a' f g ∧
    traceForm a' (probeStart z q c c' κ f) (probeReturn z q c c' κ g) =
      traceForm a' f (centreAverage z q c c' κ g) := sorry

theorem traceForm_probe_sub {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z q : Center C) (hz : z.2.IsUnitary) (hq : q.2.IsUnitary) (a' c c' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ) (f g : z.1 ⟶ q.1) :
    traceForm a' (probeStart z q c c' κ f - probeReturn z q c c' κ g)
        (probeStart z q c c' κ f - probeReturn z q c c' κ g) =
      traceForm a' (f - centreAverage z q c c' κ f) (f - centreAverage z q c c' κ f) +
      traceForm a' (g - centreAverage z q c c' κ g) (g - centreAverage z q c c' κ g) +
      traceForm a' (centreAverage z q c c' κ f - centreAverage z q c c' κ g)
        (centreAverage z q c c' κ f - centreAverage z q c c' κ g) := sorry

theorem probe_test {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z q : Center C) (hz : z.2.IsUnitary) (hq : q.2.IsUnitary) (a' c c' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ) (f g : z.1 ⟶ q.1) :
    (probeStart z q c c' κ f = probeReturn z q c c' κ g ↔ f = g ∧ ∃ h : z ⟶ q, h.f = f) ∧
    ∃ h : z ⟶ q, probeStart z q c c' κ h.f = probeReturn z q c c' κ h.f ∧
      (traceForm a' (f - h.f) (f - h.f)).re + (traceForm a' (g - h.f) (g - h.f)).re ≤
        (traceForm a' (probeStart z q c c' κ f - probeReturn z q c c' κ g)
          (probeStart z q c c' κ f - probeReturn z q c c' κ g)).re := sorry

end Center

end CategoryTheory
