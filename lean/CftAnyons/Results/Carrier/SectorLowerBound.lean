/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.TrialTest
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import CftAnyons.ForMathlib.IntertwiningIsometry
import CftAnyons.Results.Carrier.SectorClockLocal
import CftAnyons.Results.Carrier.SectorLowerBound.KernelEnergy
import CftAnyons.Results.Carrier.SectorClockForm
import CftAnyons.Results.Carrier.SectorPlaceholder
import CftAnyons.Results.Carrier.SparseProgram
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.RingOfBlocks
import CftAnyons.Results.Fusion.StageAlgebra
import CftAnyons.Results.Limits.AllPunctureBound

/-!
# A lower bound of the ring Hamiltonian with charged letters at every puncture

The ring Hamiltonian with charged letters is bounded below by `-(c₀ + ε)` at every puncture that the
trials test, if all energies `K q` are bounded below by `-c₀` and the ring is long. How long depends
only on the constant of the test, on `c₀` and on `ε`. At such a puncture several trials or none may
be selected, and the kernel of the test may have any dimension.

On the states of clock words the Hamiltonian is a clock selector, a hopping and the programs, and
the bound is that of `CftAnyons.Selector.exists_le_selectorHamiltonian`. The states with an unused
cell are a reducing subspace, on which the penalty wins.

## Main results

* `CategoryTheory.Center.exists_le_sectorHamiltonian`: the bound on one ring.
* `CategoryTheory.Center.exists_norm_exp_sectorSiteHamiltonian_le`: the bound of the heat of the
  Hamiltonian in the stage algebra.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace TensorProduct

/-- The squared norm of a morphism in the Hilbert space of the trace form. -/
private theorem homSpace_norm_sq {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (a a' V : C)
    [ExactPairing a a'] (f : HomSpace a a' V) :
    ‖f‖ ^ 2 = (traceForm (X := a) a' (f : a ⟶ V) f).re :=
  norm_sq_eq_re_inner (𝕜 := ℂ) f

/-- For a ring of `N ≥ N₀` cells the Hamiltonian with charged letters is at least `-(c₀ + ε)` at
every puncture that the trials test with the constant `σ`. The number `N₀` depends only on `σ`, `c₀`
and `ε`. `module: sector-lower-bound.lower` -/
theorem exists_le_sectorHamiltonian {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ c₀ ε : ℝ} (hσ : 0 < σ) (hc₀ : 0 ≤ c₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ)) (_ : ∀ q, -c₀ • 1 ≤ K q)
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (x : RingSpace z a' X (n * R)),
      -(c₀ + ε) * ‖x‖ ^ 2 ≤
        (⟪x, sectorHamiltonian z a' X X' v h p
          (fun q ↦ programOnData (by omega) (K q)) x⟫_ℂ).re := by
  classical
  obtain ⟨N₀, hN₀⟩ := Selector.exists_le_selectorHamiltonian hσ hc₀ hε
  refine ⟨N₀, fun {Q} _ T c' _ _ X X' _ _ {n R d} _ _ hn hR h hN v hv p hp K hK hKN hKc
    z hz a' _ _ hgap x ↦ ?_⟩
  have hR₀ : 0 < R := by omega
  have hE (q : Q) := programOnData_energy hR₀ (hK q)
  have hsa (q : Q) : IsSelfAdjoint (programOnData hR₀ (K q)) := (hE q).1
  have hnorm (q : Q) : ‖programOnData hR₀ (K q)‖ ≤ (n * R : ℕ) := (hE q).2.2.2.2.1 (hKN q).le
  have hlow (q : Q) : -c₀ • 1 ≤ programOnData hR₀ (K q) := (hE q).2.2.2.2.2 c₀ hc₀ (hKc q)
  have hinv (q : Q) (y) (_ : y ∈ sparsePrefixSpace n R (Fin d) (n * R)) :
      programOnData hR₀ (K q) y ∈ sparsePrefixSpace n R (Fin d) (n * R) := by
    rw [← (hE q).2.1]
    exact Submodule.coe_mem _
  obtain ⟨i₀, j₀, c, hi₀, hj₀, -, -, hκ, hκ₀⟩ :=
    exists_sectorPathChart z hz a' X X' c' hn hR h hv (fun q ↦ programOnData hR₀ (K q)) hinv
  obtain ⟨hhop, -, hB⟩ := sectorHop_sectorProgram_bounds z hz a' X X' hv h hsa
  obtain ⟨hJ, hran, hHJ⟩ :=
    sectorHamiltonian_comp_wordSectorMap z hz a' X X' hv h p fun q ↦ programOnData hR₀ (K q)
  obtain ⟨hH, -, -, hunused⟩ := sectorHamiltonian_unused z hz a' X X' hv h hp hsa
  have hN₂ : (2 : ℝ) ≤ (n * R : ℕ) := by exact_mod_cast h
  have hδ : 0 < (((n * R : ℕ) : ℝ) ^ 2)⁻¹ := inv_pos.2 (pow_pos (two_pos.trans_le hN₂) 2)
  have hgap' (q : Q) (f g : HomSpace z.1 a' (T.mark q)) : ∃ f' g', i₀ q f' = j₀ q g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2 := by
    obtain ⟨f', g', h₁, h₂⟩ := hgap q f g
    refine ⟨f', g', (hi₀ q f').trans (h₁.trans (hj₀ q g').symm), ?_⟩
    rw [hi₀, hj₀, homSpace_norm_sq, homSpace_norm_sq, homSpace_norm_sq]
    exact h₂
  have hpow (N : ℝ) (h₂ : 2 ≤ N) : N ≤ N ^ 2 ∧ 2 * N ^ 6 ≤ (N ^ 2) ^ 6 :=
    ⟨by nlinarith, by
      nlinarith [pow_le_pow_left₀ zero_le_two h₂ 6, pow_nonneg (zero_le_two.trans h₂) 6]⟩
  -- the states of clock words
  have hword := hN₀ (F := fun w ↦ wordSector z a' X v w) (rowSource z a' X X' v h)
    (rowTarget z a' X X' v h) hN i₀ j₀ (n * R - 1) le_rfl _ c hgap' p hp (sectorHop z a' X X' v h)
    hhop (sectorProgram z a' X X' v h fun q ↦ programOnData hR₀ (K q))
    (fun y hy hy₀ ↦ Selector.mul_norm_sq_le_re_inner_blockDiag h hδ c hlow hκ hκ₀ hy hy₀) _
    (hpow _ hN₂).1 ((hB hnorm).trans (hpow _ hN₂).2)
  -- the states with an unused cell
  rw [clockNorm] at hHJ
  have h₁ := mul_norm_sq_le_re_inner_of_comp_eq (c := -(c₀ + ε)) hH hHJ hJ
  refine h₁ hword (fun r hr ↦ ?_) x
  rw [hran] at hr
  refine le_trans ?_ (hunused hnorm r hr)
  exact mul_le_mul_of_nonneg_right ((neg_nonpos.2 (add_nonneg hc₀ hε.le)).trans (by positivity))
    (sq_nonneg _)

/-- The heat of the Hamiltonian with charged letters in the stage algebra is at most
`exp (t (c₀ + ε))` on every ring of `N ≥ N₀` cells, if the trials test all punctures with the
constant `σ`. The number `N₀` depends only on `σ`, `c₀` and `ε`.
`module: sector-lower-bound.stage` -/
theorem exists_norm_exp_sectorSiteHamiltonian_le {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ c₀ ε : ℝ} (hσ : 0 < σ) (hc₀ : 0 ≤ c₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 0 < R) (_ : 2 ≤ R) (h : 2 ≤ n * R) (e : n * R * m = M) (_ : N₀ ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ tensorPow Y m) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, ‖K q‖ < (n * R : ℕ)) (_ : ∀ q, -c₀ • 1 ≤ K q)
      (_ : ∀ P : Puncture C, T.HasGap P.obj.obj P.dual c' σ)
      (S : StageAlgebra C Y M) (_ : IsSelfAdjoint S)
      (_ : IsSectorSiteHamiltonian Y Y' hR h e v p K S)
      (t : ℝ) (_ : 0 ≤ t), ‖NormedSpace.exp ((-t : ℂ) • S)‖ ≤ Real.exp (t * (c₀ + ε)) := by
  obtain ⟨N₀, hN₀⟩ := exists_le_sectorHamiltonian (C := C) hσ hc₀ hε
  refine ⟨N₀, fun {Q} _ T c' _ _ Y Y' _ _ {n R m d M} _ _ hn hR hR₂ h e hN v hv p hp K hKN hKc hgap
    S hS hSH t ht ↦ ?_⟩
  subst e
  let := tensorPowExactPairing Y Y' m
  have : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  have hK (q : Q) : IsSelfAdjoint (K q) := by
    have h₁ := (sub_nonneg.2 (hKc q)).isSelfAdjoint.add
      ((IsSelfAdjoint.all (-c₀)).smul (.one (SpinWords n d →L[ℂ] SpinWords n d)))
    rwa [sub_add_cancel] at h₁
  have hblock (P : Puncture C) (x : RingSpace P.obj.obj P.dual Y (n * R * m)) :
      -(c₀ + ε) * ‖x‖ ^ 2 ≤ (⟪x, block (stageEquiv Y (n * R * m) S :
        PunctureSum C Y (n * R * m) →L[ℂ] PunctureSum C Y (n * R * m)) P P x⟫_ℂ).re := by
    obtain ⟨W, hW⟩ := exists_blockPower_linearIsometryEquiv P.obj.obj P.dual Y m (n * R)
    have hreg (f : RingSpace P.obj.obj P.dual (tensorPow Y m) (n * R)) :
        siteRegroup P.obj.obj P.dual Y m (n * R) rfl f = W f :=
      (congrArg (f ≫ ·) (Category.comp_id _)).trans (hW f).symm
    obtain ⟨f, rfl⟩ := W.surjective x
    have hSW : block (stageEquiv Y (n * R * m) S :
        PunctureSum C Y (n * R * m) →L[ℂ] PunctureSum C Y (n * R * m)) P P (W f) =
        W (sectorHamiltonian P.obj.obj P.dual (tensorPow Y m) (dualPow Y' m) v h p
          (fun q ↦ programOnData hR (K q)) f) := by
      have h₁ := DFunLike.congr_fun (hSH P) f
      unfold stagePunctureProjection at h₁
      exact (congrArg _ (hreg f)).symm.trans (h₁.trans (hreg _))
    rw [hSW, W.inner_map_map, W.norm_map]
    exact hN₀ T c' (tensorPow Y m) (dualPow Y' m) hn hR₂ h hN v hv p hp K hK hKN hKc P.obj.obj
      P.obj.property P.dual (hgap P) f
  have hexp : stageEquiv Y (n * R * m) (NormedSpace.exp ((-t : ℂ) • S)) =
      NormedSpace.exp ((-t : ℂ) • stageEquiv Y (n * R * m) S) := by
    let _ : NormedAlgebra ℚ (StageAlgebra C Y (n * R * m)) := .restrictScalars ℚ ℂ _
    let _ : NormedAlgebra ℚ (naturalFamilyAlgebra C Y (n * R * m)) := .restrictScalars ℚ ℂ _
    rw [NormedSpace.map_exp (stageEquiv Y (n * R * m)) (AddMonoidHomClass.isometry_of_norm _
      (norm_stageEquiv Y (n * R * m))).continuous, map_smul]
  rw [← norm_stageEquiv, hexp]
  exact (norm_exp_neg_smul_le _ (hS.map (stageEquiv Y (n * R * m))) _ hblock t ht).trans
    (by rw [mul_neg, neg_neg])

end CategoryTheory.Center
