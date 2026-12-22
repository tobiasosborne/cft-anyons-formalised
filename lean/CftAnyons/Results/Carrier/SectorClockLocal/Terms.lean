/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ProgramSite
public import CftAnyons.Defs.SectorGate

/-!
# The terms with charged letters are self-adjoint

Part of module `sector-clock-local`. The gates of the ring Hamiltonian with charged letters are
self-adjoint for all letters, orthonormal or not, and all phases.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
  (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)

/-- The projection onto letters is self-adjoint. Auxiliary to `module: sector-clock-local.terms`. -/
theorem dagger_letterProjection (s : SectorLetter Q n R V → Prop) [DecidablePred s] :
    (letterProjection v s)† = letterProjection v s := by
  refine (DaggerMonoidal.dagger_whiskerRight _ _).trans (congrArg (· ▷ 𝟙_ C) ?_)
  rw [DaggerCategory.dagger_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

/-- The violation gate is self-adjoint. Auxiliary to `module: sector-clock-local.terms`. -/
theorem dagger_violationGate : (violationGate v)† = violationGate v := by
  classical
  simp only [violationGate, DaggerCategory.dagger_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp

/-- The selector gate is self-adjoint. Auxiliary to `module: sector-clock-local.terms`. -/
theorem dagger_selectorGate (δ : ℝ) : (selectorGate v δ)† = selectorGate v δ := by
  simp [selectorGate, dagger_violationGate]

/-- The hopping gate is self-adjoint. Auxiliary to `module: sector-clock-local.terms`. -/
theorem dagger_sectorHoppingGate (p : Q → ℂ) :
    (sectorHoppingGate v p)† = sectorHoppingGate v p := by
  simp [sectorHoppingGate, add_comm]

/-- The two-cell term is self-adjoint. Auxiliary to `module: sector-clock-local.terms`. -/
theorem dagger_sectorBondTerm (p : Q → ℂ) : (sectorBondTerm v p)† = sectorBondTerm v p := by
  simp only [sectorBondTerm, DaggerPreadditive.dagger_add, DaggerLinear.dagger_smul,
    dagger_selectorGate, dagger_sectorHoppingGate, Complex.star_def, Complex.conj_ofReal]

variable [DecidableEq V] (h : 2 ≤ n * R)
  {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
    EuclideanSpace ℂ (Fin (n * R) → Option V)}

/-- The program gate of self-adjoint operators is self-adjoint. Auxiliary to
`module: sector-clock-local.terms`. -/
theorem dagger_sectorProgramGate (hK : ∀ q, IsSelfAdjoint (K q)) (t : Fin (n * R)) :
    (sectorProgramGate v h K t)† = sectorProgramGate v h K t := by
  refine (DaggerMonoidal.dagger_whiskerRight _ _).trans (congrArg (· ▷ 𝟙_ C) ?_)
  simp only [DaggerCategory.dagger_sum]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [DaggerLinear.dagger_smul, (programSite_isHermitian (hK q) t).apply,
    DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger]

/-- The one-cell term is self-adjoint. Auxiliary to `module: sector-clock-local.terms`. -/
theorem dagger_sectorCellTerm (hK : ∀ q, IsSelfAdjoint (K q)) (t : Fin (n * R)) :
    (sectorCellTerm v h K t)† = sectorCellTerm v h K t := by
  simp only [sectorCellTerm, DaggerPreadditive.dagger_add, DaggerLinear.dagger_smul,
    DaggerCategory.dagger_sub, DaggerCategory.dagger_id, dagger_letterProjection,
    dagger_sectorProgramGate v h hK, Complex.star_def, Complex.conj_ofReal]

end CategoryTheory
