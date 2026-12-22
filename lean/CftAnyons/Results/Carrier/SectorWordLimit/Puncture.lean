/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.SectorWord
public import CftAnyons.Defs.TrialTest
public import CftAnyons.Results.Carrier.SectorClockLocal
public import CftAnyons.Results.Carrier.SectorPlaceholder
public import CftAnyons.Results.Carrier.SectorWordLimit.Instance
public import CftAnyons.Results.Carrier.SparseCode
public import CftAnyons.Results.Carrier.SparseProgram

/-!
# The word sectors at a listed puncture

At a puncture that one trial alone selects, the ring Hamiltonian on the word sectors is a clock
selector with a path chart for every trial, and its hypotheses are those of
`CftAnyons.Selector.exists_selector_program_bounds`. The coherent idle embedding of the chart, after
the insertion of the spin words at the offset `0`, is the idle comparison of the selected trial.

## Main results

* `CategoryTheory.Center.exists_wordSector_bounds`: heat, evolution and band on the word sectors,
  and how the word sectors sit in the ring.
-/

@[expose] public section

universe v u

open MonoidalCategory ExactPairing ContinuousLinearMap Module CftAnyons CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProduct InnerProductSpace TensorProduct

namespace CategoryTheory

section HomSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The square of the norm of a morphism space is the trace form. `db: hom-hilbert-space` -/
private theorem homSpace_norm_sq {a a' V : C} [ExactPairing a a'] (f : HomSpace a a' V) :
    ‖f‖ ^ 2 = (traceForm (X := a) (Y := V) a' f f).re :=
  (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm

end HomSpace

namespace Center

section Comparison

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R d : ℕ}

/-- The map of the word sectors on a vector of one sector. `db: word-sector-map` -/
private theorem wordSectorMap_single [DecidableEq Q] (z : Center C) (a' X : C) [ExactPairing z.1 a']
    (v : ∀ p : SectorLetter Q n R (Fin d), T.obj p.1 ⟶ X) (w : Fin (n * R) → ClockLetter Q (n * R))
    (x : wordSector z a' X v w) :
    wordSectorMap z a' X v (PiLp.single 2 w x) = (x : RingSpace z a' X (n * R)) := by
  classical
  rw [wordSectorMap, _root_.sum_apply, Finset.sum_eq_single w (fun w' _ hw ↦ ?_) (by simp)]
  · simp
  · simp [PiLp.single_eq_of_ne, hw]

/-- The idle comparison on the basis vector of a spin word. `db: sector-idle-comparison` -/
private theorem sectorComparison_single [NeZero n] (z : Center C) (a' X : C) [ExactPairing z.1 a']
    (v : ∀ p : SectorLetter Q n R (Fin d), T.obj p.1 ⟶ X) (hR : 0 < R) (p : Q → ℂ) (q : Q)
    (f : z.1 ⟶ T.mark q) (w : ZMod n → Fin d) :
    let x := sparseWord (n := n) (R := R) ⟨0, hR⟩ (w ∘ ZMod.finEquiv n)
    sectorComparison z a' X v hR p q f (EuclideanSpace.single w 1) =
      ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) • ∑ j : Fin (n * R), p q ^ (j : ℕ) •
        (f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ x j, trivial⟩⟩) (fun i ↦ v ⟨.R, ⟨fun _ ↦ x i, trivial⟩⟩)
          (n * R) j id) : z.1 ⟶ tensorPow X (n * R)) : RingSpace z a' X (n * R)) := by
  classical
  intro x
  rw [sectorComparison, _root_.sum_apply, Finset.sum_eq_single w (fun w' _ hw ↦ ?_) (by simp)]
  · simp only [comp_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
      EuclideanSpace.single_apply, if_true, toSpanSingleton_apply, one_smul]
    rfl
  · simp only [comp_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
      EuclideanSpace.single_apply, if_neg hw, map_zero]

end Comparison

/-- The ring at a listed puncture. On the word sectors, which the isometry `J` maps to the ring, the
Hamiltonian is an operator `L`, and it is at least `N ^ 36 / 4` off them. The idle comparison is
`J Φ P E₀` with the coherent idle embedding `Φ` of the sparse code. The heat, the evolution and the
band of `L` are those of the program operator of `K q₀` up to errors of order `1 / N`. The numbers
`n₀` and `A` depend on the constant `σ` of the test only. `module: sector-word-limit.heat` -/
theorem exists_wordSector_bounds {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {σ : ℝ} (hσ : 0 < σ) :
    ∃ (n₀ : ℕ) (A : ℝ), 8 ≤ n₀ ∧ 0 ≤ A ∧ ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q)
      (c' : Q → C) [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : n₀ ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a'),
      let N : ℝ := (n * R : ℕ)
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let D := sectorComparison z a' X v (by omega) p q₀ f₀
      let B := programOnData (show 0 < R by omega) (K q₀)
      let J := wordSectorMap z a' X v
      ∃ (Y : Submodule ℂ (EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))))
        (L : (PiLp 2 fun w ↦ wordSector z a' X v w) →L[ℂ] PiLp 2 fun w ↦ wordSector z a' X v w)
        (Φ : Y →L[ℂ] PiLp 2 fun w ↦ wordSector z a' X v w),
        Y = sparsePrefixSpace n R (Fin d) (n * R) ∧ IsSelfAdjoint H ∧ adjoint J ∘L J = 1 ∧
        H ∘L J = J ∘L L ∧
        (∀ r, adjoint J r = 0 → N ^ 36 / 4 * ‖r‖ ^ 2 ≤ (⟪r, H r⟫_ℂ).re) ∧ ‖Φ‖ ≤ 1 ∧
        D = J ∘L (Φ ∘L adjoint Y.subtypeL) ∘L sparseInsert n R d ⟨0, by omega⟩ ∧
        (∀ {t r τ : ℝ}, 0 < t → 8 / t ≤ N → A ≤ N →
          -r • (Y.subtypeL ∘L adjoint Y.subtypeL) ≤ B →
          (finrank ℂ (PiLp 2 fun w ↦ wordSector z a' X v w) : ℝ) ≤ Real.exp (N ^ 2) →
          (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)))
            (NormedSpace.exp (-(t / 2) • B) : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)) →L[ℂ]
              EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)))).re -
            ((finrank ℂ (EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))) : ℝ) - finrank ℂ Y) ≤ τ →
          0 ≤ τ →
          traceNorm (NormedSpace.exp (-t • L) - (Φ ∘L adjoint Y.subtypeL) ∘L
            NormedSpace.exp (-t • B) ∘L adjoint (Φ ∘L adjoint Y.subtypeL)) ≤
            (1 + A * (t * Real.exp (t * (r / 2 + 1)) + 2 * Real.exp (t * r / 2)) * τ) / N) ∧
        (∀ t : ℝ, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • L) ∘L (Φ ∘L adjoint Y.subtypeL) -
          (Φ ∘L adjoint Y.subtypeL) ∘L NormedSpace.exp (((t : ℂ) * Complex.I) • B)‖ ≤
            A * (2 + |t|) / N) ∧
        ∃ W : Y →L[ℂ] PiLp 2 fun w ↦ wordSector z a' X v w,
          adjoint W ∘L W = 1 ∧ Commute L (W ∘L adjoint W) ∧ ‖W - Φ‖ ≤ A / N ∧
          ‖adjoint W ∘L L ∘L W - adjoint Y.subtypeL ∘L B ∘L Y.subtypeL‖ ≤ A / N ∧
          ∀ x ∈ W.rangeᗮ, N ^ 36 / 4 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_ℂ := by
  classical
  obtain ⟨n₀, A, h8, hA, hbd⟩ := Selector.exists_selector_program_bounds hσ
  refine ⟨n₀, A, h8, hA, ?_⟩
  intro Q _ T c' _ _ X X' _ _ n R d _ _ hn hR h hN v hv p hp K hK hKN z hz a' _ _ hgap q₀ f₀ hsel
    hphase N H D B J
  have hR0 : 0 < R := by omega
  have hN8 : (8 : ℝ) ≤ N := by exact_mod_cast h8.trans hN
  -- the program operators
  let B' (q : Q) := programOnData hR0 (K q)
  have hBsa (q) : IsSelfAdjoint (B' q) := (programOnData_energy hR0 (hK q)).1
  have hBN (q) : ‖B' q‖ ≤ (n * R : ℕ) := (programOnData_energy hR0 (hK q)).2.2.2.2.1 (hKN q).le
  have hBX (q) (x) (_ : x ∈ sparsePrefixSpace n R (Fin d) (n * R)) :
      B' q x ∈ sparsePrefixSpace n R (Fin d) (n * R) := by
    rw [← DFunLike.congr_fun (programOnData_energy hR0 (hK q)).2.1 x]
    exact Submodule.coe_mem _
  -- the word sectors and the chart
  obtain ⟨hJJ, hran, hHJ⟩ := sectorHamiltonian_comp_wordSectorMap z hz a' X X' hv h p B'
  obtain ⟨hh, hκsa, hBn⟩ := sectorHop_sectorProgram_bounds z hz a' X X' hv h hBsa
  obtain ⟨hH, -, -, hoff⟩ := sectorHamiltonian_unused z hz a' X X' hv h hp hBsa
  obtain ⟨i₀, j₀, c, hi, hj, hword, hhop, hprog, hzero⟩ :=
    exists_sectorPathChart z hz a' X X' c' hn hR h hv B' hBX
  sorry

end Center

end CategoryTheory
