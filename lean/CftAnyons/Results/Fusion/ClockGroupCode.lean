/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.DualPower
public import CftAnyons.Defs.GroupCode
public import CftAnyons.Defs.MarkWave
public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.RingSpace
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Carrier.NeutralRingIdle
import CftAnyons.Results.Carrier.NeutralRingSchedule
import CftAnyons.Results.Fusion.GroupCode
import CftAnyons.Results.Fusion.GroupWords
import CftAnyons.Results.Fusion.MarkWave
import CftAnyons.Results.Fusion.RingOfBlocks

/-!
# The comparison map of the clock is a group code

The clock of L41 runs on a ring of `n R` blocks of `m` sites. The regrouping to the ring of sites is
unitary and carries a rotation by one block to a rotation by `m` sites. It carries the comparison
map of the clock to the group code of the regrouped group copies with the uniform mark wave, which
is an isometry.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The regrouping acts by composition. `module: clock-group-code.apply` -/
theorem siteRegroup_apply (z : Center C) (a' : C) [ExactPairing z.1 a'] (Y : C) (m N : ℕ) {M : ℕ}
    (h : N * m = M) (f : z.1 ⟶ tensorPow (tensorPow Y m) N) :
    siteRegroup z a' Y m N h f =
      (f ≫ (blockPowerIso Y m N).hom ≫ eqToHom (congrArg (tensorPow Y) h) :
        z.1 ⟶ tensorPow Y M) :=
  rfl

/-- The regrouping is unitary. `module: clock-group-code.regroup` -/
theorem siteRegroup_unitary (z : Center C) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    (Y : C) (m N : ℕ) {M : ℕ} (h : N * m = M) :
    adjoint (siteRegroup z a' Y m N h) ∘L siteRegroup z a' Y m N h = 1 ∧
      siteRegroup z a' Y m N h ∘L adjoint (siteRegroup z a' Y m N h) = 1 := by
  subst h
  obtain ⟨W, hW⟩ := exists_blockPower_linearIsometryEquiv z a' Y m N
  have h : siteRegroup z a' Y m N rfl = (W : RingSpace z a' (tensorPow Y m) N →L[ℂ] _) := by
    ext1 f
    refine (siteRegroup_apply z a' Y m N rfl f).trans ?_
    rw [eqToHom_refl, Category.comp_id]
    exact (hW f).symm
  rw [h]
  constructor
  · ext1 x
    simp [LinearIsometryEquiv.adjoint_eq_symm]
  · ext1 x
    simp [LinearIsometryEquiv.adjoint_eq_symm]

/-- One rotation of the ring of blocks is `m` rotations of the ring of sites.
`module: clock-group-code.rotation` -/
theorem siteRotation_comp_siteRegroup (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a']
    [IsStandard z.1 a'] (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (m N : ℕ) {M : ℕ}
    (e : N * m = M) :
    letI := tensorPowExactPairing Y Y' m
    (ringOp a' (ringRotation z Y Y' M).toLinearMap ^ m) ∘L siteRegroup z a' Y m N e =
      siteRegroup z a' Y m N e ∘L
        ringOp a' (ringRotation z (tensorPow Y m) (dualPow Y' m) N).toLinearMap := by
  subst e
  have h3 (g : z.1 ⟶ tensorPow (tensorPow Y m) N) :
      siteRegroup z a' Y m N rfl g = (g ≫ (blockPowerIso Y m N).hom : z.1 ⟶ tensorPow Y (N * m)) :=
    (siteRegroup_apply _ _ Y m N rfl g).trans (by rw [eqToHom_refl, Category.comp_id])
  rw [← ringOp_toLinearMap_pow]
  ext1 f
  exact (congrArg _ (h3 f)).trans
    ((ringRotation_comp_blockPowerIso z hz Y Y' m N f).symm.trans (h3 _).symm)

/-- The regrouped group copies are orthonormal copies of the unit.
`module: clock-group-code.copies` -/
theorem isUnitCopies_groupCopies {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {Y : C} {n R d b₀ : ℕ}
    [NeZero n] (hR : 0 < R) {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y b₀)}
    (hb : IsUnitCopies b) :
    IsUnitCopies fun p ↦ groupCopies b p ≫ (blockPowerIso Y b₀ R).hom := by
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have h := (idleComparison_groups (tensorPow Y b₀) hR hb).1
  have hu : (blockPowerIso Y b₀ R).hom ≫ (blockPowerIso Y b₀ R).hom† = 𝟙 _ := by
    rw [blockPowerIso_isUnitary Y b₀ R]; simp
  have key (p q) : (groupCopies b p ≫ (blockPowerIso Y b₀ R).hom) ≫
      (groupCopies b q ≫ (blockPowerIso Y b₀ R).hom)† = groupCopies b p ≫ (groupCopies b q)† := by
    rw [DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hu]
  exact ⟨fun p ↦ (key p p).trans (h.1 p), fun p q hpq ↦ (key p q).trans (h.2 p q hpq)⟩

/-- The comparison map of the clock, regrouped from `n * R` blocks of `b₀` sites to `n` groups of
`R * b₀` sites, is the group code of the regrouped group copies with the uniform mark wave.
`module: clock-group-code.words` -/
theorem idleComparison_comp_blockPowerIso {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) {n R d b₀ : ℕ} [NeZero n] (hR : 0 < R)
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y b₀)} (hb : IsUnitCopies b) (w : ZMod n → Fin d) :
    letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    (idleComparison (tensorPow Y b₀) hR b (spinWordBasis n d w) :
        𝟙_ C ⟶ tensorPow (tensorPow Y b₀) (n * R)) ≫
        (blockPowerIso Y b₀ (n * R)).hom ≫ eqToHom (by rw [Nat.mul_assoc]) =
      groupCode (fun p ↦ groupCopies b p ≫ (blockPowerIso Y b₀ R).hom) (markWave n R)
        (spinWordBasis n d w) := by
  have hgroups := letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    (idleComparison_groups (tensorPow Y b₀) hR hb).2 w
  have key (u : Fin n → Fin d × Option (Fin R)) :
      (unitWord (groupCopies b) n u ≫ (blockPowerIso (tensorPow Y b₀) R n).hom) ≫
          (blockPowerIso Y b₀ (n * R)).hom ≫ eqToHom (by rw [Nat.mul_assoc]) =
        unitWord (fun p ↦ groupCopies b p ≫ (blockPowerIso Y b₀ R).hom) n u ≫
          (blockPowerIso Y (R * b₀) n).hom := by
    let ℓ (p : Fin d × Option (Fin R)) (i : Fin R) : Letter n R (Fin d) :=
      idleLetter (p.2 = some i) (if i.val = 0 then some p.1 else none)
    have h1 : unitWord (groupCopies b) n u = unitWord (unitWord b R) n (fun p ↦ ℓ (u p)) := by
      rw [← unitWord_id_comp (groupCopies b), ← unitWord_id_comp (unitWord b R)]
      rfl
    have h2 (p) : groupCopies b p = unitWord id R (fun i ↦ b (ℓ p i)) :=
      (unitWord_id_comp b R _).symm
    rw [h1, unitWord_unitWord_comp_blockPowerIso, ← unitWord_id_comp b,
      ← unitWord_id_comp (fun p ↦ groupCopies b p ≫ (blockPowerIso Y b₀ R).hom)]
    simp only [h2]
    rw [unitWord_unitWord_blockPowerIso Y b₀ R n (fun p i ↦ b (ℓ (u p) i)), Category.assoc]
  have hw : spinWordBasis n d w = EuclideanSpace.single w (1 : ℂ) := by simp [spinWordBasis]
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  rw [groupCode_markWave, hw]
  let c : ℝ := (Real.sqrt (n * R : ℕ))⁻¹
  let vec : 𝟙_ C ⟶ tensorPow (tensorPow Y b₀) (n * R) := ∑ g : Fin n, ∑ i : Fin R,
    (unitWord (groupCopies b) n (fun l ↦ (w (ZMod.finEquiv n l), if l = g then some i else none)) ≫
      (blockPowerIso (tensorPow Y b₀) R n).hom)
  have h : (idleComparison (tensorPow Y b₀) hR b (EuclideanSpace.single w 1) :
      𝟙_ C ⟶ tensorPow (tensorPow Y b₀) (n * R)) = (c : ℂ) • vec := by
    refine Eq.trans hgroups ?_
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) (E := RingSpace (𝟙_ (Center C)) (𝟙_ C)
      (tensorPow Y b₀) (n * R)) c vec
  refine (congrArg
    (· ≫ (blockPowerIso Y b₀ (n * R)).hom ≫ eqToHom (by rw [Nat.mul_assoc])) h).trans ?_
  change ((c : ℂ) • vec) ≫ _ = _
  rw [Linear.smul_comp, Preadditive.sum_comp]
  refine congrArg ((c : ℂ) • ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ key _

/-- The regrouping carries the comparison map of the clock to the site code.
`module: clock-group-code.comparison` -/
theorem siteRegroup_comp_idleComparison (Y : C) {n R m d : ℕ} [NeZero n] (hR : 0 < R)
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)} (hb : IsUnitCopies b) :
    letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) (Nat.mul_assoc n R m) ∘L
      idleComparison (tensorPow Y m) hR b = siteCode b := by
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  refine wordBasis_ext (b := spinWordBasis n d) fun w ↦ ?_
  exact idleComparison_comp_blockPowerIso Y hR hb w

/-- The site code is an isometry. `module: clock-group-code.isometry` -/
theorem siteCode_isometry {Y : C} {n R m d : ℕ} [NeZero n] (hR : 0 < R)
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)} (hb : IsUnitCopies b) :
    adjoint (siteCode b) ∘L siteCode b = 1 :=
  groupCode_isometry (isUnitCopies_groupCopies hR hb) (markWave_norm hR)

end CategoryTheory.Center
