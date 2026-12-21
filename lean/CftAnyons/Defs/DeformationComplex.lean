/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PunctureOffDiagonal
public import CftAnyons.Defs.RefinementTower
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Tactic.Abel

/-!
# Cochains and differentials of the relative deformation complex
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace
open ContinuousLinearMap Module

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    CompleteSpace H := FiniteDimensional.completeSpace ℂ H

private theorem adjoint_real_smul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (r : ℝ) (Y : E →L[ℂ] F) : (r • Y)† = r • Y† := by
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smulₛₗ, RCLike.conj_ofReal]

private theorem punctureOffDiagonal_add {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P : ι → E →L[ℂ] E) (P' : ι → F →L[ℂ] F) (X Y : E →L[ℂ] F) :
    punctureOffDiagonal P P' (X + Y) = punctureOffDiagonal P P' X + punctureOffDiagonal P P' Y := by
  simp only [punctureOffDiagonal, comp_add, add_comp, Finset.sum_add_distrib, add_sub_add_comm]

private theorem punctureOffDiagonal_smul {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P : ι → E →L[ℂ] E) (P' : ι → F →L[ℂ] F) (r : ℝ) (Y : E →L[ℂ] F) :
    punctureOffDiagonal P P' (r • Y) = r • punctureOffDiagonal P P' Y := by
  simp only [punctureOffDiagonal, comp_smul, smul_comp, smul_sub, Finset.smul_sum]

variable {L : ℕ} {K : Fin (L + 1) → Type*} [∀ k, NormedAddCommGroup (K k)]
  [∀ k, InnerProductSpace ℂ (K k)] [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι]
  {U B : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
  (T : RefinementTower L K ι U B)

/-- Degree-zero cochains encode a time rescaling, a divergence and skew-adjoint coordinate
changes commuting with the generators and puncture projections.

`db: deformation-cochains-0` -/
def RefinementTower.cochains0 : Submodule ℝ (ℝ × B × (∀ k : Fin (L + 1), K k →L[ℂ] K k)) where
  carrier := {c | ∀ k, (c.2.2 k)† = -c.2.2 k ∧ c.2.2 k ∘L T.gen k = T.gen k ∘L c.2.2 k ∧
    ∀ i, c.2.2 k ∘L T.proj k i = T.proj k i ∘L c.2.2 k}
  add_mem' := by
    intro a b ha hb k
    obtain ⟨ha_skew, ha_gen, ha_proj⟩ := ha k
    obtain ⟨hb_skew, hb_gen, hb_proj⟩ := hb k
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · simp only [Prod.snd_add, Pi.add_apply, map_add, ha_skew, hb_skew, neg_add]
    · simp only [Prod.snd_add, Pi.add_apply, add_comp, comp_add, ha_gen, hb_gen]
    · simp only [Prod.snd_add, Pi.add_apply, add_comp, comp_add, ha_proj i, hb_proj i]
  zero_mem' := by
    intro k
    simp
  smul_mem' := by
    intro r a ha k
    obtain ⟨ha_skew, ha_gen, ha_proj⟩ := ha k
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · simp only [Prod.smul_snd, Pi.smul_apply, adjoint_real_smul, ha_skew, smul_neg]
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_comp, comp_smul, ha_gen]
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_comp, comp_smul, ha_proj i]

/-- The degree-zero differential, giving the induced changes to the density and embeddings.

`db: deformation-d0` -/
def RefinementTower.d0 : (ℝ × B × (∀ k : Fin (L + 1), K k →L[ℂ] K k)) →ₗ[ℝ]
    (U × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) where
  toFun c := (c.1 • T.density + T.div c.2.1,
    fun l ↦ c.2.2 l.succ ∘L T.emb l - T.emb l ∘L c.2.2 l.castSucc)
  map_add' := by
    intro a b
    refine Prod.ext ?_ (funext fun l ↦ ?_)
    · simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]
      abel
    · simp only [Prod.snd_add, Pi.add_apply, add_comp, comp_add, add_sub_add_comm]
  map_smul' := by
    intro r a
    simp only [RingHom.id_apply]
    refine Prod.ext ?_ (funext fun l ↦ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, mul_smul, map_smul, smul_add, smul_eq_mul]
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_comp, comp_smul, smul_sub]

/-- The degree-one differential, giving the generator, isometry and puncture components of a
change to the density and embeddings.

`db: deformation-d1` -/
noncomputable def RefinementTower.d1 : (U × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) →ₗ[ℝ]
    ((∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ) × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.castSucc) ×
      (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) where
  toFun c := (fun l ↦ T.response l.succ c.1 ∘L T.emb l - T.emb l ∘L T.response l.castSucc c.1 +
      T.gen l.succ ∘L c.2 l - c.2 l ∘L T.gen l.castSucc,
    fun l ↦ (T.emb l)† ∘L c.2 l + (c.2 l)† ∘L T.emb l,
    fun l ↦ punctureOffDiagonal (T.proj l.castSucc) (T.proj l.succ) (c.2 l))
  map_add' := by
    intro a b
    refine Prod.ext (funext fun l ↦ ?_) (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_comp, comp_add]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_comp, comp_add]
      abel
    · simp only [Prod.snd_add, Pi.add_apply, punctureOffDiagonal_add]
  map_smul' := by
    intro r a
    simp only [RingHom.id_apply]
    refine Prod.ext (funext fun l ↦ ?_) (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_comp, comp_smul,
        smul_add, smul_sub]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, adjoint_real_smul, smul_comp,
        comp_smul, smul_add]
    · simp only [Prod.smul_snd, Pi.smul_apply, punctureOffDiagonal_smul]

/-- Degree-two cochains have self-adjoint isometry components and off-block puncture components.

`db: deformation-cochains-2` -/
def RefinementTower.cochains2 : Submodule ℝ ((∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ) ×
    (∀ l : Fin L, K l.castSucc →L[ℂ] K l.castSucc) ×
    (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) where
  carrier := {c | ∀ l, IsSelfAdjoint (c.2.1 l) ∧
    punctureOffDiagonal (T.proj l.castSucc) (T.proj l.succ) (c.2.2 l) = c.2.2 l}
  add_mem' := by
    intro a b ha hb l
    obtain ⟨ha_self, ha_off⟩ := ha l
    obtain ⟨hb_self, hb_off⟩ := hb l
    exact ⟨ha_self.add hb_self, by
      simp only [Prod.snd_add, Pi.add_apply, punctureOffDiagonal_add, ha_off, hb_off]⟩
  zero_mem' := by
    intro l
    simp [punctureOffDiagonal]
  smul_mem' := by
    intro r a ha l
    obtain ⟨ha_self, ha_off⟩ := ha l
    refine ⟨?_, ?_⟩
    · simp only [isSelfAdjoint_iff', Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, adjoint_real_smul,
        ha_self.adjoint_eq]
    · simp only [Prod.smul_snd, Pi.smul_apply, punctureOffDiagonal_smul, ha_off]

/-- The degree-two differential, giving the isometry and puncture compatibility conditions.

`db: deformation-d2` -/
noncomputable def RefinementTower.d2 : ((∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ) ×
    (∀ l : Fin L, K l.castSucc →L[ℂ] K l.castSucc) ×
    (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) →ₗ[ℝ]
    ((∀ l : Fin L, K l.castSucc →L[ℂ] K l.castSucc) ×
      (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) where
  toFun c := (fun l ↦ (T.emb l)† ∘L c.1 l - (c.1 l)† ∘L T.emb l -
      (T.gen l.castSucc ∘L c.2.1 l - c.2.1 l ∘L T.gen l.castSucc),
    fun l ↦ punctureOffDiagonal (T.proj l.castSucc) (T.proj l.succ) (c.1 l) -
      T.gen l.succ ∘L c.2.2 l + c.2.2 l ∘L T.gen l.castSucc)
  map_add' := by
    intro a b
    refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, comp_add, add_comp]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, punctureOffDiagonal_add, comp_add,
        add_comp]
      abel
  map_smul' := by
    intro r a
    simp only [RingHom.id_apply]
    refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, adjoint_real_smul, comp_smul,
        smul_comp, smul_sub]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, punctureOffDiagonal_smul, comp_smul,
        smul_comp, smul_sub, smul_add]

end CftAnyons
