/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DeformationComplex
public import CftAnyons.Defs.PunctureOffDiagonal
public import CftAnyons.Defs.RefinementTower
public import CftAnyons.Results.Reconstruction.DefectIdentities

/-!
# The relative deformation complex of a refinement tower

The degree-one differential lands in the degree-two cochains. The two successive
compositions of differentials are given componentwise by the refinement defects,
so both vanish for an exact tower.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace
open ContinuousLinearMap Module

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

private theorem punctureOffDiagonal_idem {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P : ι → E →L[ℂ] E) (P' : ι → F →L[ℂ] F)
    (hP : ∀ i, P i ∘L P i = P i) (hP' : ∀ i, P' i ∘L P' i = P' i)
    (hOrth : ∀ i j, i ≠ j → P' i ∘L P' j = 0) (Y : E →L[ℂ] F) :
    punctureOffDiagonal P P' (punctureOffDiagonal P P' Y) = punctureOffDiagonal P P' Y := by
  classical
  have hBlock (i : ι) : P' i ∘L punctureOffDiagonal P P' Y ∘L P i = 0 := by
    rw [← comp_assoc, punctureOffDiagonal, comp_sub, sub_comp, comp_finsetSum, finsetSum_comp,
      sub_eq_zero]
    symm
    change ∑ j, (P' i ∘L P' j) ∘L Y ∘L (P j ∘L P i) = P' i ∘L Y ∘L P i
    rw [Finset.sum_eq_single i]
    · rw [hP i, hP' i]
    · intro j _ hji
      rw [hOrth i j hji.symm, zero_comp]
    · simp
  change punctureOffDiagonal P P' Y - ∑ i, P' i ∘L punctureOffDiagonal P P' Y ∘L P i = _
  simp [hBlock]

/-- The degree-one differential has self-adjoint isometry components and off-block
puncture components.

`module: refinement-complex.member` -/
theorem RefinementTower.d1_mem_cochains2 {L : ℕ} {K : Fin (L + 1) → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι] {U B : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
    (T : RefinementTower L K ι U B) (c : U × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) :
    T.d1 c ∈ T.cochains2 := by
  intro l
  constructor
  · change IsSelfAdjoint ((T.emb l)† ∘L c.2 l + (c.2 l)† ∘L T.emb l)
    simp only [isSelfAdjoint_iff', map_add, adjoint_comp, adjoint_adjoint, add_comm]
  · exact punctureOffDiagonal_idem (T.proj l.castSucc) (T.proj l.succ)
      (T.proj_comp_proj l.castSucc) (T.proj_comp_proj l.succ)
      (T.proj_comp_proj_of_ne l.succ) (c.2 l)

/-- On degree-zero cochains, the composition of the first two differentials is
given by the time and coordinate changes of the refinement defect.

`module: refinement-complex.first` -/
theorem RefinementTower.d1_d0 {L : ℕ} {K : Fin (L + 1) → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι] {U B : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
    (T : RefinementTower L K ι U B) (c : ℝ × B × (∀ k : Fin (L + 1), K k →L[ℂ] K k))
    (hc : c ∈ T.cochains0) :
    T.d1 (T.d0 c) =
      (fun l ↦ c.1 • T.defect l + c.2.2 l.succ ∘L T.defect l - T.defect l ∘L c.2.2 l.castSucc,
        0, 0) := by
  have hResponse (k : Fin (L + 1)) : T.response k (T.d0 c).1 = c.1 • T.gen k := by
    change T.response k (c.1 • T.density + T.div c.2.1) = _
    rw [map_add, map_smul, T.response_density, T.response_div, add_zero]
  refine Prod.ext (funext fun l ↦ ?_) (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
  · change T.response l.succ (T.d0 c).1 ∘L T.emb l -
        T.emb l ∘L T.response l.castSucc (T.d0 c).1 +
        T.gen l.succ ∘L (T.d0 c).2 l - (T.d0 c).2 l ∘L T.gen l.castSucc = _
    rw [hResponse, hResponse]
    exact refinement_d1_d0_generator (T.gen l.castSucc) (T.gen l.succ) (T.emb l) c.1
      (c.2.2 l.castSucc) (c.2.2 l.succ) (hc l.castSucc).2.1 (hc l.succ).2.1
  · exact refinement_d1_d0_isometry (T.emb l) (T.adjoint_emb_comp_emb l)
      (c.2.2 l.castSucc) (c.2.2 l.succ) (hc l.castSucc).1 (hc l.succ).1
  · exact refinement_d1_d0_puncture (T.emb l) (T.proj l.castSucc) (T.proj l.succ)
      (T.proj_comp_proj l.castSucc) (T.sum_proj l.castSucc) (T.emb_comp_proj l)
      (c.2.2 l.castSucc) (c.2.2 l.succ) (hc l.castSucc).2.2 (hc l.succ).2.2

/-- The composition of the degree-one and degree-two differentials has only the
isometry component contributed by the refinement defect.

`module: refinement-complex.second` -/
theorem RefinementTower.d2_d1 {L : ℕ} {K : Fin (L + 1) → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι] {U B : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
    (T : RefinementTower L K ι U B) (c : U × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) :
    T.d2 (T.d1 c) = (fun l ↦ (T.defect l)† ∘L c.2 l - (c.2 l)† ∘L T.defect l, 0) := by
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
  · exact refinement_d2_d1_isometry (T.gen l.castSucc) (T.gen l.succ)
      (T.isSelfAdjoint_gen l.castSucc) (T.isSelfAdjoint_gen l.succ)
      (T.emb l) (T.adjoint_emb_comp_emb l) (T.response l.castSucc c.1) (T.response l.succ c.1)
      (T.isSelfAdjoint_response l.castSucc c.1) (T.isSelfAdjoint_response l.succ c.1) (c.2 l)
  · exact refinement_d2_d1_puncture (T.gen l.castSucc) (T.gen l.succ) (T.emb l)
      (T.proj l.castSucc) (T.proj l.succ) (T.proj_comp_proj l.castSucc)
      (T.sum_proj l.castSucc) (T.emb_comp_proj l)
      (T.gen_comp_proj l.castSucc) (T.gen_comp_proj l.succ)
      (T.response l.castSucc c.1) (T.response l.succ c.1)
      (T.response_comp_proj l.castSucc c.1) (T.response_comp_proj l.succ c.1) (c.2 l)

/-- For an exact tower, the first two differentials compose to zero on degree-zero cochains.

`module: refinement-complex.exact_first` -/
theorem RefinementTower.d1_d0_eq_zero_of_exact {L : ℕ} {K : Fin (L + 1) → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι] {U B : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
    (T : RefinementTower L K ι U B) (hE : ∀ l, T.defect l = 0)
    (c : ℝ × B × (∀ k : Fin (L + 1), K k →L[ℂ] K k)) (hc : c ∈ T.cochains0) :
    T.d1 (T.d0 c) = 0 := by
  rw [T.d1_d0 c hc]
  simp only [hE, smul_zero, comp_zero, zero_comp, add_zero, sub_zero]
  rfl

/-- For an exact tower, the degree-one and degree-two differentials compose to the zero map.

`module: refinement-complex.exact_second` -/
theorem RefinementTower.d2_comp_d1_eq_zero_of_exact {L : ℕ} {K : Fin (L + 1) → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι] {U B : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
    (T : RefinementTower L K ι U B) (hE : ∀ l, T.defect l = 0) : T.d2 ∘ₗ T.d1 = 0 := by
  apply LinearMap.ext
  intro c
  change T.d2 (T.d1 c) = 0
  rw [T.d2_d1 c]
  simp only [hE, map_zero, zero_comp, comp_zero, sub_zero]
  rfl

end CftAnyons
