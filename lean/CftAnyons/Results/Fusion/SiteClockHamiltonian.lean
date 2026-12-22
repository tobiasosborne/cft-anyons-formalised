/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.DualPower
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.RingSpace
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.SiteHamiltonian
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.UnitSite
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import CftAnyons.ForMathlib.ExponentialShift
import CftAnyons.Results.Carrier.RingClockFamily
import CftAnyons.Results.Carrier.RingClockLocal
import CftAnyons.Results.Carrier.SparseProgram
import CftAnyons.Results.Fusion.ClockGroupCode
import CftAnyons.Results.Fusion.NaturalFamilyRules
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.SiteSpinLift
import CftAnyons.Results.Fusion.StageAlgebra

/-!
# The clock Hamiltonian on the ring of sites

At every ring of sites there is one element of the stage algebra whose puncture blocks are the
regrouped clock Hamiltonians. It is self-adjoint and a sum of terms on two neighbouring blocks. Its
heats at all punctures together are almost contractive on large rings, and it commutes with the
rotation by one group.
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

/-- The definition determines the element. `module: site-clock-hamiltonian.unique` -/
theorem IsSiteHamiltonian.unique {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ}
    [NeZero n] {hR : 0 < R} {h : 2 ≤ n * R} {e : n * R * m = M} {b : Letter n R (Fin d) →
    (𝟙_ C ⟶ tensorPow Y m)} {K : SpinWords n d →L[ℂ] SpinWords n d} {S S' : StageAlgebra C Y M}
    (hS : IsSiteHamiltonian Y Y' hR h e b K S) (hS' : IsSiteHamiltonian Y Y' hR h e b K S') :
    S = S' := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine norm_le_of_blocks _ fun p ↦ (norm_le_zero_iff.2 ?_)
  have hW := (siteRegroup_unitary p.obj.obj p.dual Y m (n * R) e).2
  have h1 := (hS p).trans (hS' p).symm
  have h2 :
      block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p =
      block ((stageEquiv Y M S' : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p := by
    have h3 := congrArg (· ∘L adjoint (siteRegroup p.obj.obj p.dual Y m (n * R) e)) h1
    simp only [ContinuousLinearMap.comp_assoc, hW] at h3
    exact h3
  rw [map_sub]
  change block ((stageEquiv Y M S : PunctureSum C Y M →L[ℂ] _) -
    (stageEquiv Y M S' : PunctureSum C Y M →L[ℂ] _)) p p = 0
  refine Eq.trans ?_ (sub_eq_zero.2 h2)
  rfl

/-- The defining equation on vectors, for the ring of exactly `n * R * m` sites. -/
private theorem isSiteHamiltonian_iff_of_rfl {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y']
    {n R m d : ℕ} [NeZero n]
    {hR : 0 < R} {h : 2 ≤ n * R} {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)}
    {K : SpinWords n d →L[ℂ] SpinWords n d} {S : StageAlgebra C Y (n * R * m)} :
    IsSiteHamiltonian Y Y' hR h rfl b K S ↔ letI := tensorPowExactPairing Y Y' m
      ∀ (p : Puncture C) (f : RingSpace p.obj.obj p.dual (tensorPow Y m) (n * R)),
        block ((stageEquiv Y _ S : naturalFamilyAlgebra C Y _) :
            PunctureSum C Y (n * R * m) →L[ℂ] _) p p (f ≫ (blockPowerIso Y m (n * R)).hom) =
        (clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h
          (programOnData hR K) f ≫ (blockPowerIso Y m (n * R)).hom :
            RingSpace p.obj.obj p.dual Y (n * R * m)) := by
  have h3 (p : Puncture C) (g : p.obj.obj.1 ⟶ tensorPow (tensorPow Y m) (n * R)) :
      siteRegroup p.obj.obj p.dual Y m (n * R) rfl g = (g ≫ (blockPowerIso Y m (n * R)).hom :
        p.obj.obj.1 ⟶ tensorPow Y (n * R * m)) :=
    (siteRegroup_apply _ _ Y m (n * R) rfl g).trans (by rw [eqToHom_refl, Category.comp_id])
  refine forall_congr' fun p ↦ ⟨fun H f ↦ ?_, fun H ↦ ?_⟩
  · exact (congrArg _ (h3 p f)).symm.trans ((DFunLike.congr_fun H f).trans (h3 p _))
  · ext1 f
    exact (congrArg _ (h3 p f)).trans ((H f).trans (h3 p _).symm)

/-- The Hamiltonian exists, is self-adjoint and is a sum of terms on two neighbouring blocks, one
for each block. `module: site-clock-hamiltonian.exists` -/
theorem exists_isSiteHamiltonian (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M l : ℕ}
    [NeZero n]
    [NeZero M] (hR : 0 < R) (h : 2 ≤ n * R) (h3 : 3 ≤ n * R) (hm : 0 < m) (e : n * R * m = M)
    (h2 : 2 * m + l = M) {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)} (hb : IsUnitCopies b)
    {K : SpinWords n d →L[ℂ] SpinWords n d} (hK : IsSelfAdjoint K) :
    ∃ S, IsSiteHamiltonian Y Y' hR h e b K S ∧ IsSelfAdjoint S ∧
      ∃ x : Fin (n * R) → StageAlgebra C Y M, S = ∑ j, x j ∧
        ∀ j, IsSelfAdjoint (x j) ∧ x j ∈ stageArc Y Y' h2 ((j.val * m : ℕ) : ZMod M) := by
  suffices hx : ∃ S, IsSiteHamiltonian Y Y' hR h e b K S ∧ IsSelfAdjoint S ∧
      ∃ x : Fin (n * R) → StageAlgebra C Y M, S = ∑ j, x j ∧
        ∀ j, x j ∈ stageArc Y Y' h2 ((j.val * m : ℕ) : ZMod M) by
    obtain ⟨S, hS, hSs, x, rfl, hx⟩ := hx
    refine ⟨_, hS, hSs, fun j ↦ (2⁻¹ : ℂ) • (x j + star (x j)), ?_, fun j ↦ ⟨?_, ?_⟩⟩
    · rw [← Finset.smul_sum, Finset.sum_add_distrib, ← star_sum, hSs.star_eq, ← two_smul ℂ,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · exact IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) (IsSelfAdjoint.add_star_self (x j))
    · exact SMulMemClass.smul_mem _ (add_mem (hx j) (star_mem (hx j)))
  let _ := tensorPowExactPairing Y Y' m
  have _ : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  obtain ⟨S, hS, hSs⟩ : ∃ S, IsSiteHamiltonian Y Y' hR h e b K S ∧ IsSelfAdjoint S := by
    subst e
    obtain ⟨S, hs, hblk⟩ := exists_clockHamiltonian_family Y Y' hb h (programOnData_energy hR hK).1
    refine ⟨(stageEquiv Y _).symm S, isSiteHamiltonian_iff_of_rfl.2 fun p f ↦ ?_, ?_⟩
    swap
    · refine EquivLike.injective (stageEquiv Y (n * R * m))
        ((map_star (stageEquiv Y (n * R * m)) _).trans ?_)
      rw [StarAlgEquiv.apply_symm_apply]
      exact hs
    rw [StarAlgEquiv.apply_symm_apply]
    exact hblk p f
  have h1 : 1 * m + (M - 1 * m) = M := by
    have : m ≤ n * R * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hi (j : Fin (n * R)) : ((j.val * m : ℕ) : ZMod M) = (((j.val : ℤ) * m : ℤ) : ZMod M) := by
    push_cast; rfl
  choose x₁ hx₁ hb₁ using fun j : Fin (n * R) ↦ exists_siteGate Y Y' e
    (show 1 + (n * R - 1) = n * R by omega) rfl h1 (j.val : ℤ) _ (hi j)
    (clockSiteTerm b (programOnData hR K) j)
  choose x₂ hx₂ hb₂ using fun j : Fin (n * R) ↦ exists_siteGate Y Y' e
    (show 2 + (n * R - 2) = n * R by omega) rfl h2 (j.val : ℤ) _ (hi j) (clockBondTerm b)
  refine ⟨S, hS, hSs, fun j ↦ x₁ j + x₂ j, hS.unique fun p ↦ ?_, fun j ↦ add_mem ?_ (hx₂ j)⟩
  · let W := siteRegroup p.obj.obj p.dual Y m (n * R) e
    let B : StageAlgebra C Y M →ₗ[ℂ]
        (RingSpace p.obj.obj p.dual Y M →L[ℂ] RingSpace p.obj.obj p.dual Y M) :=
      { toFun := fun x ↦
          block ((stageEquiv Y M x : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p
        map_add' := fun x y ↦ by rw [map_add]; exact block_add _ _ p p
        map_smul' := fun c x ↦ by rw [map_smul]; exact block_smul _ _ _ c }
    change B (∑ j, (x₁ j + x₂ j)) ∘L W = W ∘L _
    have hj (j) : B (x₁ j + x₂ j) ∘L W = W ∘L
        (ringOp p.dual (arcOp p.obj.obj (tensorPow Y m) (dualPow Y' m)
            (show 1 + (n * R - 1) = n * R by omega) (j.val : ℤ)
            (clockSiteTerm b (programOnData hR K) j)) +
          ringOp p.dual (arcOp p.obj.obj (tensorPow Y m) (dualPow Y' m)
            (show 2 + (n * R - 2) = n * R by omega) (j.val : ℤ) (clockBondTerm b))) := by
      rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      exact congrArg₂ (· + ·) (hb₁ j p) (hb₂ j p)
    rw [map_sum, ContinuousLinearMap.finsetSum_comp, Finset.sum_congr rfl fun j _ ↦ hj j,
      ← ContinuousLinearMap.comp_finsetSum]
    rfl
  · have hlt : 2 * m < M := by
      rw [← e]; exact Nat.mul_lt_mul_of_pos_right (by omega) hm
    refine stageArc_mono Y Y' h1 h2 _ _ hlt ?_ (hx₁ j)
    intro i hi
    obtain ⟨c, hc, hci⟩ := mem_cyclicArc.1 hi
    exact mem_cyclicArc.2 ⟨c, by omega, hci⟩

/-- The heats of the Hamiltonians at all punctures together are bounded by `exp (t ε)` for large
rings. `module: site-clock-hamiltonian.bound` -/
theorem exists_norm_exp_siteHamiltonian_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n R d M : ℕ}
      [NeZero n] [NeZero d] (_ : 2 ≤ n) (hR : 0 < R) (_ : 2 ≤ R)
      (h : 2 ≤ n * R) (e : n * R * m = M) (_ : N₀ ≤ n * R)
      (_ : d ^ n ≤ n * R)
      (b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)) (_ : IsUnitCopies b)
      (K : SpinWords n d →L[ℂ] SpinWords n d) (_ : 0 ≤ K) (_ : ‖K‖ < (n * R : ℕ))
      (S : StageAlgebra C Y M) (_ : IsSelfAdjoint S) (_ : IsSiteHamiltonian Y Y' hR h e b K S)
      (t : ℝ) (_ : 0 ≤ t),
      ‖NormedSpace.exp ((-t : ℂ) • S)‖ ≤ Real.exp (t * ε) := by
  obtain ⟨N₀, hN₀⟩ := exists_norm_exp_clockHamiltonian_family_le (C := C) (c₀ := 0) hε
  refine ⟨N₀, ?_⟩
  intro Y Y' _ _ m n R d M _ _ hn hR hR2 h e hN hd b hb K hK hKN S hS hSH t ht
  subst e
  have h0 : -(0 : ℝ) • (1 : SpinWords n d →L[ℂ] SpinWords n d) ≤ K := by
    refine Eq.trans_le ?_ hK
    ext1 x
    exact (congrArg (· • x) neg_zero).trans (zero_smul ℝ x)
  have h1 := hN₀ Y Y' hn hR2 h hN hd b hb K (.of_nonneg hK) hKN h0 (stageEquiv Y _ S)
    ((map_star (stageEquiv Y _) S).symm.trans (congrArg _ hS))
    (isSiteHamiltonian_iff_of_rfl.1 hSH) t ht
  rw [zero_add] at h1
  refine Eq.trans_le ?_ h1
  let _ : NormedAlgebra ℚ (StageAlgebra C Y (n * R * m)) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (naturalFamilyAlgebra C Y (n * R * m)) := .restrictScalars ℚ ℂ _
  have hcont : Continuous (stageEquiv Y (n * R * m)) :=
    (AddMonoidHomClass.isometry_of_norm _ (norm_stageEquiv Y (n * R * m))).continuous
  rw [← norm_stageEquiv, NormedSpace.map_exp (stageEquiv Y (n * R * m)) hcont, map_smul]

/-- The Hamiltonian commutes with the rotation by one group of `R * m` sites, at every puncture.
`module: site-clock-hamiltonian.period` -/
theorem IsSiteHamiltonian.period {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ}
    [NeZero n] {hR : 0 < R} {h : 2 ≤ n * R} {e : n * R * m = M} {b : Letter n R (Fin d) →
    (𝟙_ C ⟶ tensorPow Y m)} {K : SpinWords n d →L[ℂ] SpinWords n d} {S : StageAlgebra C Y M}
    (hS : IsSiteHamiltonian Y Y' hR h e b K S) {Sh : SpinWords n d →L[ℂ] SpinWords n d}
    (hSh : IsBinShift (spinWordBasis n d) Sh) (hK : Sh ∘L K = K ∘L Sh) (p : Puncture C) :
    Commute (ringOp p.dual (ringRotation p.obj.obj Y Y' M).toLinearMap ^ (R * m))
      (block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) :
        PunctureSum C Y M →L[ℂ] _) p p) := by
  let _ := tensorPowExactPairing Y Y' m
  have _ : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  let W := siteRegroup p.obj.obj p.dual Y m (n * R) e
  let Us := ringOp p.dual (ringRotation p.obj.obj Y Y' M).toLinearMap
  let Ub := ringOp p.dual
    (ringRotation p.obj.obj (tensorPow Y m) (dualPow Y' m) (n * R)).toLinearMap
  let B := block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p
  let Hc := clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h
    (programOnData hR K)
  have hW := (siteRegroup_unitary p.obj.obj p.dual Y m (n * R) e).2
  have h1 : (Us ^ m) ∘L W = W ∘L Ub :=
    siteRotation_comp_siteRegroup _ p.obj.property p.dual Y Y' m (n * R) e
  have h2 : (Us ^ (R * m)) ∘L W = W ∘L (Ub ^ R) := by
    refine (congrArg (fun j ↦ (Us ^ j) ∘L W) (Nat.mul_comm R m)).trans ?_
    rw [pow_mul]
    exact pow_comp_of_comp_eq h1 R
  have h3 : B ∘L W = W ∘L Hc := hS p
  have h4 : (Ub ^ R) ∘L Hc = Hc ∘L (Ub ^ R) :=
    (commute_ringRotation_pow_clockHamiltonian p.obj.obj p.obj.property p.dual (tensorPow Y m)
      (dualPow Y' m) b h (wordShift_pow_programOnData hR hSh hK.symm).2)
  have h5 : ((Us ^ (R * m)) ∘L B) ∘L W = (B ∘L (Us ^ (R * m))) ∘L W := by
    calc _ = (Us ^ (R * m)) ∘L (B ∘L W) := rfl
      _ = ((Us ^ (R * m)) ∘L W) ∘L Hc := by rw [h3]; rfl
      _ = W ∘L ((Ub ^ R) ∘L Hc) := by rw [h2]; rfl
      _ = (W ∘L Hc) ∘L (Ub ^ R) := by rw [h4]; rfl
      _ = B ∘L (W ∘L (Ub ^ R)) := by rw [← h3]; rfl
      _ = _ := by rw [← h2]; rfl
  have h6 := congrArg (· ∘L adjoint W) h5
  simp only [ContinuousLinearMap.comp_assoc] at h6
  change (Us ^ (R * m)) ∘L B = B ∘L (Us ^ (R * m))
  have hW' : W ∘L adjoint W = 1 := hW
  rw [hW'] at h6
  exact h6

end CategoryTheory.Center
