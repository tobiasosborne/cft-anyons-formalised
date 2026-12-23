/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChiralCylinderNet
public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.LatticeClauses
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RotationWeightSpace
import CftAnyons.Results.Fusion.ConformalNetHypotheses
import CftAnyons.Results.Nets.ArcLifts
import CftAnyons.Results.Nets.ChargedIsometries
import CftAnyons.Results.Nets.FixedPointAdditive
import CftAnyons.Results.Nets.FixedPointDiffeos
import CftAnyons.Results.Nets.FixedPointIndex
import CftAnyons.Results.Nets.FixedPointNetExists
import CftAnyons.Results.Nets.FixedPointSplit
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.ReehSchlieder

/-!
# The net of fixed points of a finite group is completely rational

Module `fixed-point-net`. Let `A` be a completely rational local conformal net that is Haag dual on
the circle and has trace-class heat, and let `G` be a finite group of symmetries of `A`, such that
the diffeomorphisms have implementers that commute with `G` up to phases. Then the net of fixed
points of `G` in `A` has all these properties too. So it satisfies the hypotheses of the common
vacuum theorem, and it has the lattice clauses on every unit site of every unitary fusion category.

That fixed points of a finite group in a completely rational net are completely rational is a
theorem of F. Xu (`db: orbifold-net-completely-rational`), which also gives the value of the index.
The proof here is elementary and does not use that theorem. Trace-class heat, Haag duality and
diffeomorphism covariance compatible with `G` are hypotheses here and not there. The condition on
the phases has to be checked for a given net and group. Nothing is said about the value of the
index or about the sectors of the net of fixed points.

## Main results

* `CftAnyons.LocalMobiusNet.exists_not_commute`: the arc algebras of a net with the split property
  are not commutative, unless the Hilbert space is a line.
* `CftAnyons.LocalMobiusNet.IsSymmetryGroup.exists_isFixedPointNet_isCompletelyRational`: the
  theorem.
* `CftAnyons.LocalMobiusNet.IsSymmetryGroup.exists_isCompletelyRationalVacuumNet`: the hypotheses of
  L94 §1.
* `CategoryTheory.Center.uniformInverse_fixedPointNet`: the common vacuum theorem.
-/

@[expose] public section

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

namespace CftAnyons

/-- Every arc contains another one compactly. -/
private theorem exists_compactlyInside (I : ProperArc) :
    ∃ J : ProperArc, J.CompactlyInside I := by
  obtain ⟨a, b, hab, hb, rfl⟩ := I.exists_eq_ofTurnIoo
  have h : (2 * a + b) / 3 < (a + 2 * b) / 3 := by linarith
  refine ⟨.ofTurnIoo ((2 * a + b) / 3) ((a + 2 * b) / 3) h (by linarith), ?_⟩
  rw [ProperArc.CompactlyInside, ProperArc.closure_ofTurnIoo, ProperArc.coe_ofTurnIoo]
  exact Set.image_mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The arc algebras of a local Möbius-covariant net with the split property are not commutative,
unless the Hilbert space is a line: a type I factor inside a commutative algebra is scalar.
`module: fixed-point-net.noncommutative` -/
theorem LocalMobiusNet.exists_not_commute
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : LocalMobiusNet H) (hs : A.toCircleNet.HasSplitProperty) (hH : Module.finrank ℂ H ≠ 1)
    (I : ProperArc) : ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b := by
  by_contra! h
  obtain ⟨J, hJ⟩ := exists_compactlyInside I
  obtain ⟨F, hF, hJF, hFI⟩ := hs J I hJ
  obtain ⟨b, hb, hb'⟩ := A.exists_forall_ne_smul_one hH J
  -- a non-scalar element gives a nontrivial projection in the factor, but `p (1 - p) = 0`
  obtain ⟨p, hpF, hp, hp₀, hp₁⟩ := hF.exists_isStarProjection (hJF hb) hb'
  refine hF.mul_ne_zero hpF hp₀ (d := 1 - p) (fun a ha ↦ ?_) (sub_ne_zero.2 hp₁.symm) ?_
  · exact (Commute.one_right a).sub_right (h a (hFI ha) p (hFI hpF))
  · rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self]

/-- A Hilbert space that has a unit vector and embeds isometrically in a line is a line. -/
private theorem finrank_eq_one_of_isometry {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (S : H →ₗᵢ[ℂ] K)
    (hK : Module.finrank ℂ K = 1) {Ω : H} (hΩ : ‖Ω‖ = 1) : Module.finrank ℂ H = 1 := by
  have : FiniteDimensional ℂ K := Module.finite_of_finrank_eq_succ hK
  have : FiniteDimensional ℂ H := FiniteDimensional.of_injective S.toLinearMap S.injective
  have : Nontrivial H := ⟨Ω, 0, norm_ne_zero_iff.1 (by simp [hΩ])⟩
  exact le_antisymm (hK ▸ LinearMap.finrank_le_finrank_of_injective (f := S.toLinearMap)
    S.injective) Module.finrank_pos

variable {H K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Fixed points of a finite group.** Let `A` be a completely rational local conformal net with
trace-class heat, Haag dual on the circle, and `G` a finite group of symmetries of `A` for which
the diffeomorphisms have implementers that commute with `G` up to phases. Then the fixed points of
`G` in `A` form a net on the space of invariant vectors that is again a completely rational local
conformal net with trace-class heat, Haag dual on the circle. Its arc algebras are not commutative,
unless `H` is a line. `module: fixed-point-net.exists` -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_isFixedPointNet_isCompletelyRational
    {A : LocalMobiusNet H}
    (hvac : A.HasUniqueVacuum) (hrat : A.IsCompletelyRational)
    (htr : HasTraceClassRotationHeat A.U) (hhaag : A.toCircleNet.IsHaagDual)
    {G : Subgroup (unitary (H →L[ℂ] H))} [Finite G] (hG : A.IsSymmetryGroup G)
    (hdiff : A.IsDiffeomorphismCovariantWith G)
    {j : K →ₗᵢ[ℂ] H} (hj : Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) :
    ∃ B : LocalMobiusNet K, IsFixedPointNet A G j B ∧
      B.HasUniqueVacuum ∧ B.IsDiffeomorphismCovariant ∧ B.IsCompletelyRational ∧
      HasTraceClassRotationHeat B.U ∧ B.toCircleNet.IsHaagDual ∧
      (Module.finrank ℂ H ≠ 1 →
        ∀ I : ProperArc, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b) := by
  have : TopologicalSpace.SeparableSpace H := by
    obtain ⟨U, h₁, h₂, h₃, h₄, -⟩ := hdiff
    obtain ⟨X, -, hX, -⟩ :=
      A.exists_isCompletelyRationalVacuumNet hvac ⟨U, h₁, h₂, h₃, h₄⟩ hrat htr hhaag
    exact hX.dynamics.separableSpace
  obtain ⟨B, hB⟩ := hG.exists_isFixedPointNet hj
  have hadd := hB.isStronglyAdditive hG hhaag hrat.additive hrat.split
  have hsplit := hB.hasSplitProperty hG hhaag hrat.additive hrat.split
  obtain ⟨I₁, I₂, h₁, h₂, hd, hi⟩ := hrat.index
  refine ⟨B, hB, hB.hasUniqueVacuum hvac, hB.isDiffeomorphismCovariant hG hdiff,
    ⟨hadd, hsplit, I₁, I₂, h₁, h₂, hd,
      hB.hasFiniteIndex hG hhaag hrat.additive hrat.split hadd hd hi⟩,
    hB.hasTraceClassRotationHeat htr, hB.isHaagDual hG hhaag, fun hH ↦ ?_⟩
  refine B.exists_not_commute hsplit fun hK ↦ hH ?_
  obtain ⟨S, -⟩ := hG.exists_isometry_to_fixed hrat.split hj (Classical.arbitrary ProperArc)
  exact finrank_eq_one_of_isometry S hK A.vacuum_norm

/-- The net of fixed points of a finite group satisfies all hypotheses of
`IsCompletelyRationalVacuumNet`, with the heat `Y = exp (-L₀)` of the net of fixed points.
`module: fixed-point-net.fields` -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_isCompletelyRationalVacuumNet
    {A : LocalMobiusNet H}
    (hvac : A.HasUniqueVacuum) (hrat : A.IsCompletelyRational)
    (htr : HasTraceClassRotationHeat A.U) (hhaag : A.toCircleNet.IsHaagDual)
    {G : Subgroup (unitary (H →L[ℂ] H))} [Finite G] (hG : A.IsSymmetryGroup G)
    (hdiff : A.IsDiffeomorphismCovariantWith G)
    {j : K →ₗᵢ[ℂ] H} (hj : Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) :
    ∃ (B : LocalMobiusNet K) (Y : K →L[ℂ] K), IsFixedPointNet A G j B ∧
      (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace B.U n, Y ξ = (Real.exp (-n) : ℂ) • ξ) ∧
      IsCompletelyRationalVacuumNet B.toCircleNet (fun x ↦ B.U (mobiusRot (2 * Real.pi * x))) Y ∧
      ∀ t : ℝ, (B.U (mobiusRot t) : K →L[ℂ] K) = stripUnitary Y t := by
  obtain ⟨B, hB, h₁, h₂, h₃, h₄, h₅, -⟩ :=
    hG.exists_isFixedPointNet_isCompletelyRational hvac hrat htr hhaag hdiff hj
  obtain ⟨Y, hw, hY, hs⟩ := B.exists_isCompletelyRationalVacuumNet h₁ h₂ h₃ h₄ h₅
  exact ⟨B, Y, hB, hw, hY, hs⟩

end CftAnyons

namespace CategoryTheory.Center

/-- **The common vacuum theorem for the fixed points of a finite group.** For every unit site of a
unitary fusion category there is one dual of the site, chosen before the net and the group, such
that the net of fixed points of every finite group of symmetries, as in
`LocalMobiusNet.IsSymmetryGroup.exists_isFixedPointNet_isCompletelyRational`, has the lattice
clauses on the site. The heat is `exp (-L₀)` of the net of fixed points.

The theorem is on the vacuum of the net of fixed points. Its sectors are not compared with `Z(𝒞)`.
`module: fixed-point-net.uniform` -/
theorem uniformInverse_fixedPointNet
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (s : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing s.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing s.unitaryObj D' ∧
      ∀ {H K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (A : LocalMobiusNet H)
        (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G] (j : K →ₗᵢ[ℂ] H),
        A.HasUniqueVacuum → A.IsCompletelyRational → HasTraceClassRotationHeat A.U →
        A.toCircleNet.IsHaagDual → A.IsSymmetryGroup G → A.IsDiffeomorphismCovariantWith G →
        Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ} →
        ∃ (B : LocalMobiusNet K) (Y : K →L[ℂ] K), IsFixedPointNet A G j B ∧
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace B.U n, Y ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ t : ℝ, (B.U (mobiusRot t) : K →L[ℂ] K) = stripUnitary Y t) ∧
          HasLatticeClauses s.unitaryObj.obj.1 D'.obj.1 B.toCircleNet
            (fun x ↦ B.U (mobiusRot (2 * Real.pi * x))) Y := by
  obtain ⟨D', P, hP, hc, h⟩ := uniformInverse_conformalNet.{v, u, w} s
  refine ⟨D', P, hP, hc, fun A G _ j hvac hrat htr hhaag hG hdiff hj ↦ ?_⟩
  obtain ⟨B, hB, h₁, h₂, h₃, h₄, h₅, -⟩ :=
    hG.exists_isFixedPointNet_isCompletelyRational hvac hrat htr hhaag hdiff hj
  obtain ⟨Y, hw, hs, hY⟩ := h B h₁ h₂ h₃ h₄ h₅
  exact ⟨B, Y, hB, hw, hs, hY⟩

end CategoryTheory.Center
