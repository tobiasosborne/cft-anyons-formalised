/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.PunctureProjection
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.StageAlgebra
import CftAnyons.ForMathlib.ExponentialShift
import CftAnyons.Results.Carrier.SectorClockLocal
import CftAnyons.Results.Carrier.SparseProgram
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.RingOfBlocks
import CftAnyons.Results.Fusion.SiteSpinLift
import CftAnyons.Results.Fusion.StageAlgebra

/-!
# One Hamiltonian on the sites of the ring for all punctures

Module `sector-site-form`. On the ring of `M = n R m` sites there is one self-adjoint element of the
stage algebra whose block at every puncture is the regrouped ring Hamiltonian with charged letters.
It is a sum of terms on two neighbouring blocks, and it commutes with the rotation by `R m` sites if
the energies commute with the shift of the bins. The letters need not be orthonormal.

## Main results

* `CategoryTheory.Center.IsSectorSiteHamiltonian.unique`: the blocks determine the element.
* `CategoryTheory.Center.exists_isSectorSiteHamiltonian`: existence, as a sum of local terms.
* `CategoryTheory.Center.IsSectorSiteHamiltonian.period`: the period.
-/

@[expose] public section

universe v u

open ContinuousLinearMap
open CftAnyons CftAnyons.UnitChart

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

private theorem stagePunctureProjection_eq_block (P : Puncture C) (Y : C) (M : ℕ)
    (x : StageAlgebra C Y M) : stagePunctureProjection P Y M x =
      block ((stageEquiv Y M x : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) P P := by
  unfold stagePunctureProjection
  rfl

/-- The blocks at all punctures determine an element of the stage algebra. -/
private theorem eq_of_stagePunctureProjection {Y : C} {M : ℕ} {x y : StageAlgebra C Y M}
    (h : ∀ P : Puncture C, stagePunctureProjection P Y M x = stagePunctureProjection P Y M y) :
    x = y := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine norm_le_of_blocks _ fun P ↦ norm_le_zero_iff.2 ?_
  rw [← stagePunctureProjection_eq_block, map_sub, h, sub_self]

private theorem siteRegroup_rfl_apply (z : Center C) (a' : C) [ExactPairing z.1 a'] (Y : C)
    (m N : ℕ) (f : z.1 ⟶ tensorPow (tensorPow Y m) N) :
    siteRegroup z a' Y m N rfl f =
      (f ≫ (blockPowerIso Y m N).hom : z.1 ⟶ tensorPow Y (N * m)) := by
  have h : siteRegroup z a' Y m N rfl f =
      (f ≫ (blockPowerIso Y m N).hom ≫ eqToHom rfl : z.1 ⟶ tensorPow Y (N * m)) := rfl
  rw [h, eqToHom_refl, Category.comp_id]

/-- The regrouping is unitary. -/
private theorem siteRegroup_isUnitary (z : Center C) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (Y : C) (m N : ℕ) {M : ℕ} (h : N * m = M) :
    adjoint (siteRegroup z a' Y m N h) ∘L siteRegroup z a' Y m N h = 1 ∧
      siteRegroup z a' Y m N h ∘L adjoint (siteRegroup z a' Y m N h) = 1 := by
  subst h
  obtain ⟨W, hW⟩ := exists_blockPower_linearIsometryEquiv z a' Y m N
  have h : siteRegroup z a' Y m N rfl = (W : RingSpace z a' (tensorPow Y m) N →L[ℂ] _) :=
    ContinuousLinearMap.ext fun f ↦ (siteRegroup_rfl_apply z a' Y m N f).trans (hW f).symm
  rw [h]
  constructor <;> ext1 x <;> simp [LinearIsometryEquiv.adjoint_eq_symm]

/-- One rotation of the ring of blocks is `m` rotations of the ring of sites. -/
private theorem ringRotation_pow_comp_siteRegroup (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a'] (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (m N : ℕ) {M : ℕ}
    (e : N * m = M) : letI := tensorPowExactPairing Y Y' m
    (ringOp a' (ringRotation z Y Y' M).toLinearMap ^ m) ∘L siteRegroup z a' Y m N e =
      siteRegroup z a' Y m N e ∘L
        ringOp a' (ringRotation z (tensorPow Y m) (dualPow Y' m) N).toLinearMap := by
  subst e
  rw [← ringOp_toLinearMap_pow]
  exact ContinuousLinearMap.ext fun f ↦ (congrArg _ (siteRegroup_rfl_apply z a' Y m N f)).trans
    ((ringRotation_comp_blockPowerIso z hz Y Y' m N f).symm.trans
      (siteRegroup_rfl_apply z a' Y m N _).symm)

/-- An operator equation can be cancelled on the right by a coisometry. -/
private theorem eq_of_comp_eq {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] {W : E →L[ℂ] F} (hW : W ∘L adjoint W = 1)
    {A B : F →L[ℂ] G} (h : A ∘L W = B ∘L W) : A = B := by
  have h' := congrArg (· ∘L adjoint W) h
  simp only [ContinuousLinearMap.comp_assoc, hW] at h'
  exact h'

/-- Two elements of the stage algebra that are site Hamiltonians with charged letters of the same
data are equal. `module: sector-site-form.unique` -/
theorem IsSectorSiteHamiltonian.unique {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ}
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {m d M : ℕ} [NeZero n]
    {hR : 0 < R} {h : 2 ≤ n * R} {e : n * R * m = M}
    {v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ tensorPow Y m} {p : Q → ℂ}
    {K : Q → SpinWords n d →L[ℂ] SpinWords n d} {S S' : StageAlgebra C Y M}
    (hS : IsSectorSiteHamiltonian Y Y' hR h e v p K S)
    (hS' : IsSectorSiteHamiltonian Y Y' hR h e v p K S') : S = S' :=
  eq_of_stagePunctureProjection fun P ↦
    eq_of_comp_eq (siteRegroup_isUnitary P.obj.obj P.dual Y m (n * R) e).2
      ((hS P).trans (hS' P).symm)

/-- For self-adjoint energies and at least three blocks there is one self-adjoint site Hamiltonian
with charged letters for all punctures. It is a sum of self-adjoint terms, one for each block, on
the sites of that block and the next. `module: sector-site-form.exists` -/
theorem exists_isSectorSiteHamiltonian {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ}
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m d M l : ℕ} [NeZero n]
    [NeZero M] (hR : 0 < R) (h : 2 ≤ n * R) (h3 : 3 ≤ n * R) (hm : 0 < m) (e : n * R * m = M)
    (h2 : 2 * m + l = M) (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ tensorPow Y m)
    (p : Q → ℂ) {K : Q → SpinWords n d →L[ℂ] SpinWords n d} (hK : ∀ q, IsSelfAdjoint (K q)) :
    ∃ S, IsSectorSiteHamiltonian Y Y' hR h e v p K S ∧ IsSelfAdjoint S ∧
      ∃ x : Fin (n * R) → StageAlgebra C Y M, S = ∑ j, x j ∧
        ∀ j, IsSelfAdjoint (x j) ∧ x j ∈ stageArc Y Y' h2 ((j.val * m : ℕ) : ZMod M) := by
  let _ := tensorPowExactPairing Y Y' m
  have _ : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  have h1 : 1 * m + (M - 1 * m) = M := by
    have : m ≤ n * R * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hi (j : Fin (n * R)) : ((j.val * m : ℕ) : ZMod M) = (((j.val : ℤ) * m : ℤ) : ZMod M) := by
    push_cast; rfl
  let K' (q : Q) := programOnData hR (K q)
  choose x₁ hx₁ hb₁ using fun j : Fin (n * R) ↦ exists_siteGate Y Y' e
    (show 1 + (n * R - 1) = n * R by omega) rfl h1 (j.val : ℤ) _ (hi j) (sectorCellTerm v h K' j)
  choose x₂ hx₂ hb₂ using fun j : Fin (n * R) ↦ exists_siteGate Y Y' e
    (show 2 + (n * R - 2) = n * R by omega) rfl h2 (j.val : ℤ) _ (hi j) (sectorBondTerm v p)
  let W (P : Puncture C) := siteRegroup P.obj.obj P.dual Y m (n * R) e
  let H (P : Puncture C) (j : Fin (n * R)) :=
    ringOp P.dual (arcOp P.obj.obj (tensorPow Y m) (dualPow Y' m)
        (show 1 + (n * R - 1) = n * R by omega) (j.val : ℤ) (sectorCellTerm v h K' j)) +
      ringOp P.dual (arcOp P.obj.obj (tensorPow Y m) (dualPow Y' m)
        (show 2 + (n * R - 2) = n * R by omega) (j.val : ℤ) (sectorBondTerm v p))
  have hx (P : Puncture C) (j) :
      stagePunctureProjection P Y M (x₁ j + x₂ j) ∘L W P = W P ∘L H P j := by
    rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      stagePunctureProjection_eq_block, stagePunctureProjection_eq_block]
    exact congrArg₂ (· + ·) (hb₁ j P) (hb₂ j P)
  have hW (P : Puncture C) : W P ∘L adjoint (W P) = 1 :=
    (siteRegroup_isUnitary P.obj.obj P.dual Y m (n * R) e).2
  have hH (P : Puncture C) (j) : IsSelfAdjoint (H P j) := by
    obtain ⟨t₁, t₂⟩ := sectorTerms_selfAdjoint v h p (fun q ↦ (programOnData_energy hR (hK q)).1) j
    refine .add ?_ ?_
    · exact (star_ringOp_arcOp P.obj.obj P.obj.property P.dual _ _ _ _ _).trans
        (congrArg (fun S ↦ ringOp P.dual (arcOp P.obj.obj _ _ _ _ S)) t₁)
    · exact (star_ringOp_arcOp P.obj.obj P.obj.property P.dual _ _ _ _ _).trans
        (congrArg (fun S ↦ ringOp P.dual (arcOp P.obj.obj _ _ _ _ S)) t₂)
  have hs (j) : IsSelfAdjoint (x₁ j + x₂ j) := by
    refine eq_of_stagePunctureProjection fun P ↦ ?_
    have e₁ : stagePunctureProjection P Y M (x₁ j + x₂ j) = W P ∘L H P j ∘L adjoint (W P) := by
      refine eq_of_comp_eq (hW P) ?_
      have e₂ : adjoint (W P) ∘L W P = 1 :=
        (siteRegroup_isUnitary P.obj.obj P.dual Y m (n * R) e).1
      rw [hx, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, e₂]
      rfl
    rw [map_star, e₁]
    exact (hH P j).conj_adjoint (W P)
  refine ⟨∑ j, (x₁ j + x₂ j), fun P ↦ ?_, isSelfAdjoint_sum _ fun j _ ↦ hs j, _, rfl,
    fun j ↦ ⟨hs j, add_mem ?_ (hx₂ j)⟩⟩
  · rw [map_sum, ContinuousLinearMap.finsetSum_comp, Finset.sum_congr rfl fun j _ ↦ hx P j,
      ← ContinuousLinearMap.comp_finsetSum]
    rfl
  · have hlt : 2 * m < M := by
      rw [← e]; exact Nat.mul_lt_mul_of_pos_right (by omega) hm
    refine stageArc_mono Y Y' h1 h2 _ _ hlt (fun i hi ↦ ?_) (hx₁ j)
    obtain ⟨c, hc, hci⟩ := mem_cyclicArc.1 hi
    exact mem_cyclicArc.2 ⟨c, by omega, hci⟩

/-- If every energy commutes with the cyclic shift of the bins, the block of the site Hamiltonian at
every puncture commutes with the rotation by `R * m` sites. `module: sector-site-form.period` -/
theorem IsSectorSiteHamiltonian.period {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ}
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {m d M : ℕ} [NeZero n]
    {hR : 0 < R} {h : 2 ≤ n * R} {e : n * R * m = M}
    {v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ tensorPow Y m} {p : Q → ℂ}
    {K : Q → SpinWords n d →L[ℂ] SpinWords n d} {S : StageAlgebra C Y M}
    (hS : IsSectorSiteHamiltonian Y Y' hR h e v p K S) {Sh : SpinWords n d →L[ℂ] SpinWords n d}
    (hSh : IsBinShift (spinWordBasis n d) Sh) (hK : ∀ q, Sh ∘L K q = K q ∘L Sh) (P : Puncture C) :
    Commute (ringOp P.dual (ringRotation P.obj.obj Y Y' M).toLinearMap ^ (R * m))
      (stagePunctureProjection P Y M S) := by
  let _ := tensorPowExactPairing Y Y' m
  have _ : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  let W := siteRegroup P.obj.obj P.dual Y m (n * R) e
  let Us := ringOp P.dual (ringRotation P.obj.obj Y Y' M).toLinearMap
  let Ub := ringOp P.dual
    (ringRotation P.obj.obj (tensorPow Y m) (dualPow Y' m) (n * R)).toLinearMap
  let B := stagePunctureProjection P Y M S
  let Hc := sectorHamiltonian P.obj.obj P.dual (tensorPow Y m) (dualPow Y' m) v h p
    (fun q ↦ programOnData hR (K q))
  have h2 : (Us ^ (R * m)) ∘L W = W ∘L (Ub ^ R) := by
    refine (congrArg (fun j ↦ (Us ^ j) ∘L W) (Nat.mul_comm R m)).trans ?_
    rw [pow_mul]
    exact pow_comp_of_comp_eq
      (ringRotation_pow_comp_siteRegroup _ P.obj.property P.dual Y Y' m (n * R) e) R
  have h3 : B ∘L W = W ∘L Hc := hS P
  have h4 : (Ub ^ R) ∘L Hc = Hc ∘L (Ub ^ R) :=
    sectorHamiltonian_period P.obj.obj P.obj.property P.dual (dualPow Y' m) v h p
      fun q ↦ (wordShift_pow_programOnData hR hSh (hK q).symm).2
  refine eq_of_comp_eq (siteRegroup_isUnitary P.obj.obj P.dual Y m (n * R) e).2 ?_
  change ((Us ^ (R * m)) ∘L B) ∘L W = (B ∘L (Us ^ (R * m))) ∘L W
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, h3, h2,
    ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, h2, h3,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, h4]

end CategoryTheory.Center
