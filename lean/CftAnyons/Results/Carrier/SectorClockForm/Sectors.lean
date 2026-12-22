/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorWord
public import CftAnyons.Results.Fusion.ObjectWords

/-!
# The word sectors are orthogonal

Part of module `sector-clock-form`, step ⟨1⟩6. The map `J` of the word sectors is an isometry onto
their sum.

## Main results

* `CategoryTheory.Center.adjoint_wordSectorMap_comp_self`: `J† J = 1`.
* `CategoryTheory.Center.range_wordSectorMap`: the range of `J` is the sum of the sectors.
* `CategoryTheory.Center.comp_wordSectorMap_eq`: an operator that keeps the range of `J`.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory ExactPairing ContinuousLinearMap CftAnyons
open scoped DaggerCategory InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

namespace Center

variable {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
  (z : Center C) (a' X : C) [ExactPairing z.1 a'] {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}
  {w w' : Fin (n * R) → ClockLetter Q (n * R)}

omit [Fintype Q] [Fintype V] in
/-- The states of different clock words are orthogonal. `module: sector-clock-form.form` -/
theorem wordSector_orthogonal (hv : IsObjectCopies v) (hw : w ≠ w') :
    wordSector z a' X v w ⟂ wordSector z a' X v w' := by
  refine Submodule.isOrtho_span.2 ?_
  rintro _ ⟨x, f, rfl⟩ _ ⟨y, g, rfl⟩
  have key := (hv.objectWord v (n * R)).2 (fun i ↦ ⟨w' i, y i⟩) (fun i ↦ ⟨w i, x i⟩)
    fun e ↦ hw (funext fun i ↦ (congrArg Sigma.fst (congrFun e i)).symm)
  change traceForm a' (f ≫ _) (g ≫ _) = 0
  simp only [traceForm, DaggerCategory.dagger_comp, Category.assoc]
  rw [reassoc_of% key]
  simp [trace]

omit [Fintype V] in
private theorem wordSectorMap_apply (ψ) :
    wordSectorMap z a' X v ψ = ∑ w, (ψ w : RingSpace z a' X (n * R)) := by
  simp [wordSectorMap]

omit [Fintype V] in
/-- The map of the word sectors is an isometry. `module: sector-clock-form.form` -/
theorem adjoint_wordSectorMap_comp_self (hv : IsObjectCopies v) :
    adjoint (wordSectorMap z a' X v) ∘L wordSectorMap z a' X v = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, adjoint_inner_right, wordSectorMap_apply,
    wordSectorMap_apply, sum_inner, one_apply_eq_self, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem w (Finset.mem_univ w) fun w' _ h ↦
    (wordSector_orthogonal z a' X hv h.symm).inner_eq (φ w).2 (ψ w').2]
  rfl

omit [Fintype V] in
/-- The range of the map of the word sectors is the sum of the word sectors.
`module: sector-clock-form.form` -/
theorem range_wordSectorMap :
    LinearMap.range (wordSectorMap z a' X v).toLinearMap = ⨆ w, wordSector z a' X v w := by
  classical
  refine le_antisymm ?_ (iSup_le fun w ψ hψ ↦ ⟨PiLp.single 2 w ⟨ψ, hψ⟩, ?_⟩)
  · rintro _ ⟨ψ, rfl⟩
    refine (wordSectorMap_apply z a' X ψ) ▸ Submodule.sum_mem _ fun w _ ↦ ?_
    exact Submodule.mem_iSup_of_mem w (ψ w).2
  · refine (wordSectorMap_apply z a' X _).trans ?_
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w) fun w' _ h ↦ ?_, PiLp.single_eq_same]
    rw [PiLp.single_eq_of_ne _ h, Submodule.coe_zero]

omit [Fintype V] in
/-- An operator that maps every word sector into the range of `J` satisfies `T J = J J† T J`.
`module: sector-clock-form.form` -/
theorem comp_wordSectorMap_eq (hv : IsObjectCopies v)
    {S : RingSpace z a' X (n * R) →L[ℂ] RingSpace z a' X (n * R)}
    (hS : ∀ w, ∀ ψ ∈ wordSector z a' X v w,
      S ψ ∈ LinearMap.range (wordSectorMap z a' X v).toLinearMap) :
    S ∘L wordSectorMap z a' X v =
      wordSectorMap z a' X v ∘L adjoint (wordSectorMap z a' X v) ∘L S ∘L
        wordSectorMap z a' X v := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  obtain ⟨φ, hφ⟩ : S (wordSectorMap z a' X v ψ) ∈
      LinearMap.range (wordSectorMap z a' X v).toLinearMap := by
    rw [wordSectorMap_apply, map_sum]
    exact Submodule.sum_mem _ fun w _ ↦ hS w _ (ψ w).2
  have e := congrArg (wordSectorMap z a' X v)
    (DFunLike.congr_fun (adjoint_wordSectorMap_comp_self z a' X hv) φ)
  change S (wordSectorMap z a' X v ψ) = wordSectorMap z a' X v (adjoint (wordSectorMap z a' X v)
    (S (wordSectorMap z a' X v ψ)))
  rw [← hφ]
  exact e.symm

end Center

end CategoryTheory
