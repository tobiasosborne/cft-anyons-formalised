/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SectorClockForm.Hop
public import CftAnyons.Results.Carrier.SectorClockForm.Program
public import CftAnyons.Results.Carrier.SectorClockForm.Selector

/-!
# The ring Hamiltonian with charged letters on clock words

Module `sector-clock-form`. Where every cell carries a letter, the ring is the Hilbert sum of the
sectors of the clock words. On this sum the ring Hamiltonian with charged letters is
`s⁵⁴ C + s²⁰ (G - 2 (1 - Z⁻¹)) + B` with `s = N²`, the clock selector `C`, the mark hopping `G` and
the program `B` on every sector.

## Main results

* `CategoryTheory.Center.sectorHamiltonian_comp_wordSectorMap`: the map of the word sectors is an
  isometry onto the states without an unused cell, and the Hamiltonian on them is the clock form.
* `CategoryTheory.Center.sectorHop_sectorProgram_bounds`: the hops have norm at most one, the
  programs are self-adjoint, and their sum has norm at most `2 N⁶`.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace

section general

/-- The terms of the Hamiltonian, each with its form on the range of `J`, add up to the form of the
sum. -/
private theorem add_comp_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {J : E →L[ℂ] F} {P S M G B : F →L[ℂ] F}
    {S' M' G' B' : E →L[ℂ] E} (x y b c : ℝ) (hP : P ∘L J = 0) (hS : S ∘L J = J ∘L S')
    (hM : M ∘L J = J ∘L M') (hG : G ∘L J = -(J ∘L G')) (hB : B ∘L J = J ∘L B') :
    (x • (P + S) + y • (b • M - c • 1 + G) + B) ∘L J =
      J ∘L (x • S' + y • (b • M' - c • 1 - G') + B') := by
  ext ψ
  have e {T : F →L[ℂ] F} {T' : E →L[ℂ] F} (h : T ∘L J = T') : T (J ψ) = T' ψ := by rw [← h]; rfl
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, one_apply_eq_self, e hP, e hS,
    e hM, e hG, e hB, neg_apply, zero_apply, map_add, map_neg, map_smul_of_tower, zero_add,
    sub_eq_add_neg]

end general

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
  (z : Center C) (a' X X' : C) [ExactPairing z.1 a'] [ExactPairing X X']

open Classical in
/-- The mark cost: the projections onto the marks of all cells count the marks of the clock word.
`module: sector-clock-form.form` -/
theorem sum_arcOp_letterProjection_isMark_comp_wordSectorMap [IsStandard z.1 a'] [IsStandard X X']
    (hz : z.2.IsUnitary) {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)
    (h : 2 ≤ n * R) :
    (∑ j : Fin (n * R), ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (j : ℤ)
      (letterProjection v fun a ↦ a.1.IsMark))) ∘L wordSectorMap z a' X v =
        wordSectorMap z a' X v ∘L blockDiag fun w ↦ (markCount w : ℂ) • 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, wordSectorMap_apply,
    wordSectorMap_apply, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hj (j : Fin (n * R)) : ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega)
      (j : ℤ) (letterProjection v fun a ↦ a.1.IsMark)) (ψ w) =
        (if (w j).IsMark then (1 : ℂ) else 0) • (ψ w : RingSpace z a' X (n * R)) :=
    (arcOp_letterProjection z a' X X' hz hv h j ClockLetter.IsMark (ψ w).2).trans
      (by split_ifs <;> simp)
  rw [sum_apply, Finset.sum_congr rfl fun j _ ↦ hj j, ← Finset.sum_smul, blockDiag_apply,
    markCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

open Classical in
/-- The Hamiltonian, sorted into the unused cells, the selector, the mark cost, the hopping and the
program. `module: sector-clock-form.form` -/
theorem sectorHamiltonian_eq [DecidableEq V] (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)
    (h : 2 ≤ n * R) (p : Q → ℂ) (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    let s : ℝ := ((n * R : ℕ) : ℝ) ^ 2
    sectorHamiltonian z a' X X' v h p K =
      s ^ 54 • (∑ j : Fin (n * R), unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) (j : ℤ) +
        ∑ j : Fin (n * R), ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℤ)
          (selectorGate v s⁻¹))) +
      s ^ 20 • ((2 - s⁻¹) • (∑ j : Fin (n * R), ringOp a' (arcOp z X X'
          (show 1 + (n * R - 1) = n * R by omega) (j : ℤ)
            (letterProjection v fun a ↦ a.1.IsMark))) -
          (2 * (1 - (clockNorm (n * R))⁻¹) - s⁻¹) • 1 +
        ∑ j : Fin (n * R), ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℤ)
          (sectorHoppingGate v p))) +
      ∑ t : Fin (n * R), ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (t : ℤ)
        (sectorProgramGate v h K t)) := by
  intro s
  have hN : ((n * R : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n * R ≠ 0)
  -- the scalar shared out over the cells sums up to the scalar
  have hc (c : ℝ) : ((c / ((n * R : ℕ) : ℝ) : ℝ) : ℂ) •
      ((n * R) • (1 : RingSpace z a' X (n * R) →L[ℂ] RingSpace z a' X (n * R))) = (c : ℂ) • 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_mul_cancel₀ _ hN]
  simp only [sectorHamiltonian, sectorCellTerm, sectorBondTerm, arcOp_add, arcOp_smul, ringOp_add,
    ringOp_smul, ringOp_arcOp_sub, arcOp_id, ringOp_id, Finset.sum_add_distrib,
    ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.coe_smul, unusedSectorAt]
  simp only [hc, smul_add, smul_sub]
  abel

/-- The mark cost with the constant and the hops is the mark hopping up to the chemical potential.
-/
private theorem markHopping_sub_eq [DecidableEq Q] {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
    (p : Q → ℂ) (f : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (k : ℝ) :
    markHopping p f - k • 1 =
      (2 - ((n : ℝ) ^ 2)⁻¹) • blockDiag (fun w ↦ (markCount w : ℂ) • 1) -
        (k - ((n : ℝ) ^ 2)⁻¹) • 1 -
        ∑ e : HopEdge Q n, (p e.1.2.2 • blockOp e.src e.tgt (f e) +
          adjoint (p e.1.2.2 • blockOp e.src e.tgt (f e))) := by
  rw [markHopping, sub_right_comm]
  congr 1
  refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun w ↦ ?_
  simp only [sub_apply, smul_apply, blockDiag_apply, one_apply_eq_self, PiLp.sub_apply,
    PiLp.smul_apply, ← Complex.coe_smul, smul_smul, ← sub_smul]
  congr 1
  push_cast
  ring

/-- On the states of the clock words the ring Hamiltonian with charged letters is the clock form.
The map of the word sectors is an isometry onto the states on which no cell is unused.
`module: sector-clock-form.form` -/
theorem sectorHamiltonian_comp_wordSectorMap {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] [DecidableEq Q] {T : TrialObjects C Q} {n R : ℕ}
    {V : Type*} [Fintype V] [DecidableEq V]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) (h : 2 ≤ n * R)
    (p : Q → ℂ) (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    let J := wordSectorMap z a' X v
    let s : ℝ := ((n * R : ℕ) : ℝ) ^ 2
    adjoint J ∘L J = 1 ∧
      LinearMap.range J.toLinearMap =
        ⨅ j, LinearMap.ker (unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) j).toLinearMap ∧
      sectorHamiltonian z a' X X' v h p K ∘L J = J ∘L
        (s ^ 54 • clockSelector s⁻¹ (rowSource z a' X X' v h) (rowTarget z a' X X' v h) +
          s ^ 20 • (markHopping p (sectorHop z a' X X' v h) -
            (2 * (1 - (clockNorm (n * R))⁻¹)) • 1) +
          blockDiag (sectorProgram z a' X X' v h K)) := by
  classical
  intro J s
  have hrange := range_wordSectorMap_eq_iInf z a' X X' hz hv h
  refine ⟨adjoint_wordSectorMap_comp_self z a' X hv, hrange, ?_⟩
  have hP : (∑ j : Fin (n * R), unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) (j : ℤ)) ∘L
      J = 0 := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    have hψ := hrange.le (LinearMap.mem_range_self J.toLinearMap ψ)
    rw [ContinuousLinearMap.comp_apply, sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ (Submodule.mem_iInf _).1 hψ (j : ℤ)
  rw [sectorHamiltonian_eq z a' X X' v h p K, markHopping_sub_eq]
  exact add_comp_eq _ _ _ _ hP (sum_arcOp_selectorGate_comp_wordSectorMap z hz a' X X' hv h s⁻¹)
    (sum_arcOp_letterProjection_isMark_comp_wordSectorMap z a' X X' hz hv h)
    (sum_arcOp_sectorHoppingGate_comp_wordSectorMap z hz a' X X' hv h p)
    (sum_arcOp_sectorProgramGate_comp_wordSectorMap z hz a' X X' hv h)

/-- The hops have norm at most one, the programs of self-adjoint energies are self-adjoint, and
their sum has norm at most `2 N⁶` if the energies have norm at most `N`.
`module: sector-clock-form.bounds` -/
theorem sectorHop_sectorProgram_bounds {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ}
    {V : Type*} [Fintype V] [DecidableEq V]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) (h : 2 ≤ n * R)
    {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : ∀ q, IsSelfAdjoint (K q)) :
    (∀ e, ‖sectorHop z a' X X' v h e‖ ≤ 1) ∧
      (∀ w, IsSelfAdjoint (sectorProgram z a' X X' v h K w)) ∧
      ((∀ q, ‖K q‖ ≤ (n * R : ℕ)) →
        ‖blockDiag (sectorProgram z a' X X' v h K)‖ ≤ 2 * ((n * R : ℕ) : ℝ) ^ 6) :=
  ⟨norm_sectorHop_le z hz a' X X' hv h, isSelfAdjoint_sectorProgram z hz a' X X' hv h hK,
    norm_blockDiag_sectorProgram_le z hz a' X X' hv h⟩

end CategoryTheory.Center
