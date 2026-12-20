# Lean drafts of definitions that are not yet in `lean/`

These drafts elaborate against the pinned Mathlib (checked by the advisor on 2026-12-20). They are the binding
form of the database entries named below, whose `lean_status` is `todo`. The Lean prover of the first module that
uses them writes them into `lean/CftAnyons/Defs/`, replaces every `sorry` (closure and linearity proofs only) and
changes nothing else. The orchestrator then sets the entries to `project`. Delete a draft from this file when its
definitions are merged.

## The relative deformation complex of a refinement tower (PR108 §6)

Entries: `puncture-off-diagonal`, `refinement-tower`, `refinement-defect`, `deformation-cochains-0`,
`deformation-d0`, `deformation-d1`, `deformation-cochains-2`, `deformation-d2`. Files: `Defs/PunctureOffDiagonal.lean`,
`Defs/RefinementTower.lean` (the structure and the defect), `Defs/DeformationComplex.lean` (the cochains and the
differentials). First user: `refinement-complex`. Reviewed against the source in
`modules/refinement-complex/review-1.md`.

```lean
import Mathlib

open scoped InnerProduct InnerProductSpace
open ContinuousLinearMap Module

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- The off-block part of an operator with respect to two families of puncture projections. -/
def punctureOffDiagonal {ι : Type*} [Fintype ι] {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P : ι → E →L[ℂ] E) (P' : ι → F →L[ℂ] F) (Y : E →L[ℂ] F) : E →L[ℂ] F :=
  Y - ∑ i, P' i ∘L Y ∘L P i

structure RefinementTower (L : ℕ) (K : Fin (L + 1) → Type*)
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] (ι : Type*) [Fintype ι]
    (U B : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B] where
  gen : ∀ k, K k →L[ℂ] K k
  isSelfAdjoint_gen : ∀ k, IsSelfAdjoint (gen k)
  emb : ∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ
  adjoint_emb_comp_emb : ∀ l, (emb l)† ∘L emb l = 1
  proj : ∀ k, ι → K k →L[ℂ] K k
  isSelfAdjoint_proj : ∀ k i, IsSelfAdjoint (proj k i)
  proj_comp_proj : ∀ k i, proj k i ∘L proj k i = proj k i
  proj_comp_proj_of_ne : ∀ k i j, i ≠ j → proj k i ∘L proj k j = 0
  sum_proj : ∀ k, ∑ i, proj k i = 1
  gen_comp_proj : ∀ k i, gen k ∘L proj k i = proj k i ∘L gen k
  emb_comp_proj : ∀ l i, emb l ∘L proj l.castSucc i = proj l.succ i ∘L emb l
  response : ∀ k, U →ₗ[ℝ] (K k →L[ℂ] K k)
  isSelfAdjoint_response : ∀ k u, IsSelfAdjoint (response k u)
  response_comp_proj : ∀ k u i, response k u ∘L proj k i = proj k i ∘L response k u
  density : U
  response_density : ∀ k, response k density = gen k
  div : B →ₗ[ℝ] U
  response_div : ∀ k b, response k (div b) = 0

variable {L : ℕ} {K : Fin (L + 1) → Type*} [∀ k, NormedAddCommGroup (K k)]
  [∀ k, InnerProductSpace ℂ (K k)] [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι]
  {U B : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
  (T : RefinementTower L K ι U B)

def RefinementTower.defect (l : Fin L) : K l.castSucc →L[ℂ] K l.succ :=
  T.gen l.succ ∘L T.emb l - T.emb l ∘L T.gen l.castSucc

def RefinementTower.cochains0 : Submodule ℝ (ℝ × B × (∀ k : Fin (L + 1), K k →L[ℂ] K k)) where
  carrier := {c | ∀ k, (c.2.2 k)† = -c.2.2 k ∧ c.2.2 k ∘L T.gen k = T.gen k ∘L c.2.2 k ∧
    ∀ i, c.2.2 k ∘L T.proj k i = T.proj k i ∘L c.2.2 k}
  add_mem' := sorry
  zero_mem' := sorry
  smul_mem' := sorry

def RefinementTower.d0 : (ℝ × B × (∀ k : Fin (L + 1), K k →L[ℂ] K k)) →ₗ[ℝ]
    (U × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) where
  toFun c := (c.1 • T.density + T.div c.2.1,
    fun l ↦ c.2.2 l.succ ∘L T.emb l - T.emb l ∘L c.2.2 l.castSucc)
  map_add' := sorry
  map_smul' := sorry

noncomputable def RefinementTower.d1 : (U × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) →ₗ[ℝ]
    ((∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ) × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.castSucc) ×
      (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) where
  toFun c := (fun l ↦ T.response l.succ c.1 ∘L T.emb l - T.emb l ∘L T.response l.castSucc c.1 +
      T.gen l.succ ∘L c.2 l - c.2 l ∘L T.gen l.castSucc,
    fun l ↦ (T.emb l)† ∘L c.2 l + (c.2 l)† ∘L T.emb l,
    fun l ↦ punctureOffDiagonal (T.proj l.castSucc) (T.proj l.succ) (c.2 l))
  map_add' := sorry
  map_smul' := sorry

def RefinementTower.cochains2 : Submodule ℝ ((∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ) ×
    (∀ l : Fin L, K l.castSucc →L[ℂ] K l.castSucc) × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) where
  carrier := {c | ∀ l, IsSelfAdjoint (c.2.1 l) ∧
    punctureOffDiagonal (T.proj l.castSucc) (T.proj l.succ) (c.2.2 l) = c.2.2 l}
  add_mem' := sorry
  zero_mem' := sorry
  smul_mem' := sorry

noncomputable def RefinementTower.d2 : ((∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ) ×
    (∀ l : Fin L, K l.castSucc →L[ℂ] K l.castSucc) × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) →ₗ[ℝ]
    ((∀ l : Fin L, K l.castSucc →L[ℂ] K l.castSucc) × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) where
  toFun c := (fun l ↦ (T.emb l)† ∘L c.1 l - (c.1 l)† ∘L T.emb l -
      (T.gen l.castSucc ∘L c.2.1 l - c.2.1 l ∘L T.gen l.castSucc),
    fun l ↦ punctureOffDiagonal (T.proj l.castSucc) (T.proj l.succ) (c.1 l) -
      T.gen l.succ ∘L c.2.2 l + c.2.2 l ∘L T.gen l.castSucc)
  map_add' := sorry
  map_smul' := sorry
```

## The spectral multiplier (PR114 §2)

Entry: `spectral-multiplier`. File: `Defs/SpectralMultiplier.lean`. First user: `spectral-multiplier`.

```lean
import Mathlib

open scoped InnerProduct InnerProductSpace ComplexConjugate
open ContinuousLinearMap Module

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    CompleteSpace H := FiniteDimensional.completeSpace ℂ H


noncomputable def spectralMultiplier {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ)
    (X : K' →L[ℂ] K) : K' →L[ℂ] K :=
  ∑ᶠ (a : ℝ) (b : ℝ), φ (a - b) • (cfc (fun x : ℝ ↦ if x = a then (1 : ℝ) else 0) D ∘L X ∘L
    cfc (fun x : ℝ ↦ if x = b then (1 : ℝ) else 0) D')
```
