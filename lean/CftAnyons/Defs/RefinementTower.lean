/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Refinement towers and their defects
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace
open ContinuousLinearMap Module

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- A tower of finite-dimensional spaces with generators, puncture projections, isometries
and real-linear density responses.

`db: refinement-tower` -/
structure RefinementTower (L : ℕ) (K : Fin (L + 1) → Type*)
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] (ι : Type*) [Fintype ι]
    (U B : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B] where
  /-- The generator at each level. -/
  gen : ∀ k, K k →L[ℂ] K k
  /-- Each generator is self-adjoint. -/
  isSelfAdjoint_gen : ∀ k, IsSelfAdjoint (gen k)
  /-- The embedding from a level to its successor. -/
  emb : ∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ
  /-- Each embedding is isometric. -/
  adjoint_emb_comp_emb : ∀ l, (emb l)† ∘L emb l = 1
  /-- The puncture projection at each level and label. -/
  proj : ∀ k, ι → K k →L[ℂ] K k
  /-- Each puncture projection is self-adjoint. -/
  isSelfAdjoint_proj : ∀ k i, IsSelfAdjoint (proj k i)
  /-- Each puncture projection is idempotent. -/
  proj_comp_proj : ∀ k i, proj k i ∘L proj k i = proj k i
  /-- Projections at distinct punctures have zero product. -/
  proj_comp_proj_of_ne : ∀ k i j, i ≠ j → proj k i ∘L proj k j = 0
  /-- The puncture projections at each level sum to the identity. -/
  sum_proj : ∀ k, ∑ i, proj k i = 1
  /-- The generator commutes with the puncture projections at its level. -/
  gen_comp_proj : ∀ k i, gen k ∘L proj k i = proj k i ∘L gen k
  /-- Each embedding intertwines the puncture projections. -/
  emb_comp_proj : ∀ l i, emb l ∘L proj l.castSucc i = proj l.succ i ∘L emb l
  /-- The real-linear response of the generator to a density change at each level. -/
  response : ∀ k, U →ₗ[ℝ] (K k →L[ℂ] K k)
  /-- Every density response is self-adjoint. -/
  isSelfAdjoint_response : ∀ k u, IsSelfAdjoint (response k u)
  /-- Every density response commutes with the puncture projections at its level. -/
  response_comp_proj : ∀ k u i, response k u ∘L proj k i = proj k i ∘L response k u
  /-- The density whose response gives the generators. -/
  density : U
  /-- The response at the distinguished density is the generator. -/
  response_density : ∀ k, response k density = gen k
  /-- The real-linear map taking an input in the divergence space to its density. -/
  div : B →ₗ[ℝ] U
  /-- The response to a divergence vanishes at every level. -/
  response_div : ∀ k b, response k (div b) = 0

variable {L : ℕ} {K : Fin (L + 1) → Type*} [∀ k, NormedAddCommGroup (K k)]
  [∀ k, InnerProductSpace ℂ (K k)] [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι]
  {U B : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
  (T : RefinementTower L K ι U B)

/-- The defect of a refinement step, given by the failure of its embedding to intertwine the
generators.

`db: refinement-defect` -/
def RefinementTower.defect (l : Fin L) : K l.castSucc →L[ℂ] K l.succ :=
  T.gen l.succ ∘L T.emb l - T.emb l ∘L T.gen l.castSucc

end CftAnyons
