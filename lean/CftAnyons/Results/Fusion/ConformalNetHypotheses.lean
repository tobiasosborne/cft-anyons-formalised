/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChiralCylinderNet
public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.LatticeClauses
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RotationWeightSpace
import CftAnyons.Results.Fusion.UniformInverseCompletelyRational
import CftAnyons.Results.Nets.IndexFromOnePair
import CftAnyons.Results.Nets.RotationInvariantVector
import CftAnyons.Results.Nets.RotationWeights

/-!
# The common vacuum theorem for completely rational chiral conformal nets

Module `conformal-net-hypotheses`. A local conformal net is a `LocalMobiusNet` with
`LocalMobiusNet.HasUniqueVacuum` and `LocalMobiusNet.IsDiffeomorphismCovariant`: the axioms A to G
of Kawahigashi and Longo, arXiv:math-ph/0201015v3, Section 2.1, with the continuity described at
`LocalMobiusNet.IsDiffeomorphismCovariant`. If such a net is completely rational and Haag dual on
the circle, and its rotations have trace-class heat, then it satisfies the interval, covariance and
heat hypotheses of L94 §1 in the chiral case. So it has the lattice clauses on every unit site of
every unitary fusion category.

The second form of each result has the shortest list of conditions on the net: finite index for one
pair of arcs and trace-class heat. Haag duality on the circle, the split property and strong
additivity are then three explicit hypotheses on all local conformal nets on the same space, each a
theorem of the literature. The first is proved in this library, `LocalMobiusNet.isHaagDual`, and
`uniformInverse_mobiusNet` and `uniformInverse_mobiusNet_of_hasFiniteIndexPair` are the theorems
without it:

* `hHaag`: Haag duality on the circle, Kawahigashi and Longo, arXiv:math-ph/0201015v3, Section 2.1
  (`db: mobius-net-modular-structure`);
* `hSplit`: the split property, Morinelli, Tanimoto and Weiner, Theorem 5.4
  (`db: conformal-net-automatic-split`);
* `hAdd`: strong additivity, given split and finite index, Longo and Xu, Theorem 5.3
  (`db: split-net-finite-uncountable-dichotomy`).

The statements are on chiral nets and their vacuum. The sectors of the net are not compared with
`Z(𝒞)`, and full nets are not covered. The limits of `Center.uniformInverse_completelyRational`
stay. The trivial net and the even part of the real free fermion (module conformal-net-example)
satisfy all conditions on the net.

## Main results

* `CftAnyons.LocalMobiusNet.exists_isCompletelyRationalVacuumNet`: the hypotheses of L94 §1.
* `CategoryTheory.Center.uniformInverse_conformalNet`: the common vacuum theorem.
* `CftAnyons.LocalMobiusNet.exists_isCompletelyRationalVacuumNet_of_hasFiniteIndexPair` and
  `CategoryTheory.Center.uniformInverse_conformalNet_of_hasFiniteIndexPair`: the same for nets with
  finite index for one pair of arcs, under the three hypotheses from the literature.
-/

@[expose] public section

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

namespace CftAnyons

/-- The vectors of weight `0` of a local Möbius-covariant net with a unique vacuum are the multiples
of the vacuum, because a rotation-invariant vector is Möbius invariant. -/
private theorem LocalMobiusNet.HasUniqueVacuum.rotationWeightSpace_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} (hvac : A.HasUniqueVacuum) :
    rotationWeightSpace A.U 0 = Submodule.span ℂ {A.vacuum} := by
  ext ξ
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hvac ξ (apply_eq_of_forall_mobiusRot_apply_eq A.stronglyContinuous
      A.positiveEnergy fun θ ↦ by simpa using h θ)
    exact ⟨z, hz.symm⟩
  · rintro ⟨z, rfl⟩ θ
    simp [A.vacuum_invariant]

/-- A completely rational local conformal net with trace-class heat that is Haag dual on the circle
satisfies all hypotheses of `IsCompletelyRationalVacuumNet`. The heat `X` is `exp (-L₀)`: it acts by
`exp (-n)` on the vectors of weight `n`, and its strip unitaries are the rotations.
`module: conformal-net-hypotheses.fields` -/
theorem LocalMobiusNet.exists_isCompletelyRationalVacuumNet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H}
    (hvac : A.HasUniqueVacuum) (hdiff : A.IsDiffeomorphismCovariant)
    (hrat : A.IsCompletelyRational) (htr : HasTraceClassRotationHeat A.U)
    (hhaag : A.toCircleNet.IsHaagDual) :
    ∃ X : H →L[ℂ] H,
      (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X ξ = (Real.exp (-n) : ℂ) • ξ) ∧
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
      ∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t := by
  obtain ⟨X, hX, hdyn, hstrip⟩ := exists_heat_of_rotationWeightSpace A.stronglyContinuous
    A.positiveEnergy htr A.vacuum_norm hvac.rotationWeightSpace_zero
  obtain ⟨U, hU, hUc, -⟩ := hdiff
  obtain ⟨I₁, I₂, h₁, h₂, hd, hi⟩ := hrat.index
  exact ⟨X, hX, ⟨hdyn, A.toCircleNet_isRotationCovariant, hhaag, hrat.additive, ⟨U, hU, hUc⟩,
    hrat.split, CircleNet.hasFiniteTwoIntervalIndex_of_pair hU h₁ h₂ hd hi⟩, hstrip⟩

/-- A local conformal net with finite index for one pair of arcs and trace-class heat satisfies all
hypotheses of `IsCompletelyRationalVacuumNet`, with the heat `X = exp (-L₀)`. The hypotheses
`hHaag`, `hSplit` and `hAdd` on all local conformal nets on the same space are theorems of the
literature, `db: mobius-net-modular-structure`, `db: conformal-net-automatic-split` and
`db: split-net-finite-uncountable-dichotomy`. They are not proved here.
`module: conformal-net-hypotheses.finite_index` -/
theorem LocalMobiusNet.exists_isCompletelyRationalVacuumNet_of_hasFiniteIndexPair
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hHaag : ∀ B : LocalMobiusNet H, B.HasUniqueVacuum → B.IsDiffeomorphismCovariant →
      B.toCircleNet.IsHaagDual)
    (hSplit : ∀ B : LocalMobiusNet H, B.HasUniqueVacuum → B.IsDiffeomorphismCovariant →
      B.toCircleNet.HasSplitProperty)
    (hAdd : ∀ B : LocalMobiusNet H, B.HasUniqueVacuum → B.IsDiffeomorphismCovariant →
      B.toCircleNet.HasSplitProperty → B.toCircleNet.HasFiniteIndexPair →
        B.toCircleNet.IsStronglyAdditive)
    {A : LocalMobiusNet H} (hvac : A.HasUniqueVacuum) (hdiff : A.IsDiffeomorphismCovariant)
    (hind : A.toCircleNet.HasFiniteIndexPair) (htr : HasTraceClassRotationHeat A.U) :
    ∃ X : H →L[ℂ] H,
      (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X ξ = (Real.exp (-n) : ℂ) • ξ) ∧
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
      ∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t := by
  have hs := hSplit A hvac hdiff
  exact A.exists_isCompletelyRationalVacuumNet hvac hdiff ⟨hAdd A hvac hdiff hs hind, hs, hind⟩
    htr (hHaag A hvac hdiff)

end CftAnyons

namespace CategoryTheory.Center

/-- **The common vacuum theorem for completely rational chiral conformal nets.** For every unit site
of a unitary fusion category `𝒞` there is one dual of the site, which is a dual in the centre and a
standard dual of the underlying objects, such that every completely rational and Haag dual local
conformal net with trace-class heat has the lattice clauses on the site. The heat is `exp (-L₀)`,
and its strip unitaries are the rotations of the net.

Only the site and its dual are chosen before the net. The theorem is on chiral nets and the vacuum:
the sectors of the net are not compared with `Z(𝒞)`, and full nets are not covered. On the
Hamiltonians and the role of the category see `uniformInverse_completelyRational`.
`module: conformal-net-hypotheses.uniform` -/
theorem uniformInverse_conformalNet
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.IsCompletelyRational → HasTraceClassRotationHeat A.U → A.toCircleNet.IsHaagDual →
        ∃ X : H →L[ℂ] H,
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
          HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
            (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X := by
  obtain ⟨D', P, hP, hc, hA, -⟩ := uniformInverse_completelyRational.{v, u, w} u
  refine ⟨D', P, hP, hc, fun A h₁ h₂ h₃ h₄ h₅ ↦ ?_⟩
  obtain ⟨X, hX, hr, hs⟩ := A.exists_isCompletelyRationalVacuumNet h₁ h₂ h₃ h₄ h₅
  exact ⟨X, hX, hs, hA A X hr hs⟩

/-- **The common vacuum theorem for chiral conformal nets of finite index.** As
`uniformInverse_conformalNet`, for every local conformal net with finite index for one pair of arcs
and trace-class heat. The three hypotheses on all local conformal nets `B` on the space `H` are
theorems of the literature: Haag duality on the circle (`db: mobius-net-modular-structure`), the
split property (`db: conformal-net-automatic-split`), and strong additivity given split and finite
index (`db: split-net-finite-uncountable-dichotomy`). The first is proved in
`LocalMobiusNet.isHaagDual`, the other two are not proved in this library. The sectors of the net
are not compared with `Z(𝒞)`, and full nets are not covered.
`module: conformal-net-hypotheses.uniform_finite_index` -/
theorem uniformInverse_conformalNet_of_hasFiniteIndexPair
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        (∀ B : LocalMobiusNet H, B.HasUniqueVacuum → B.IsDiffeomorphismCovariant →
          B.toCircleNet.IsHaagDual) →
        (∀ B : LocalMobiusNet H, B.HasUniqueVacuum → B.IsDiffeomorphismCovariant →
          B.toCircleNet.HasSplitProperty) →
        (∀ B : LocalMobiusNet H, B.HasUniqueVacuum → B.IsDiffeomorphismCovariant →
          B.toCircleNet.HasSplitProperty → B.toCircleNet.HasFiniteIndexPair →
            B.toCircleNet.IsStronglyAdditive) →
        ∀ A : LocalMobiusNet H, A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
          A.toCircleNet.HasFiniteIndexPair → HasTraceClassRotationHeat A.U →
          ∃ X : H →L[ℂ] H,
            (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X ξ = (Real.exp (-n) : ℂ) • ξ) ∧
            (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
            HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
              (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X := by
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_conformalNet.{v, u, w} u
  refine ⟨D', P, hP, hc, fun hHaag hSplit hAdd A h₁ h₂ hi ht ↦ ?_⟩
  have hs := hSplit A h₁ h₂
  exact hA A h₁ h₂ ⟨hAdd A h₁ h₂ hs hi, hs, hi⟩ ht (hHaag A h₁ h₂)

end CategoryTheory.Center
