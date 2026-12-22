/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords

/-! # Spin operators on an arc of bins -/

@[expose] public section

open scoped InnerProductSpace

noncomputable section

namespace CftAnyons

open Classical in
/-- The operator `A` on the bins `j, …, j + r - 1` modulo `n` and the identity on the others: its
matrix element between two words is that of `A` between their restrictions to these bins if they
agree at the other bins, and zero otherwise. Meant for `r ≤ n`. `db: spin-arc-operator` -/
def spinArc {n d r : ℕ} [NeZero n] (j : ℤ)
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :
    SpinWords n d →L[ℂ] SpinWords n d :=
  let pos (i : Fin r) : ZMod n := (j : ZMod n) + (i.val : ZMod n)
  ((EuclideanSpace.basisFun _ _).toBasis.constr ℂ fun w ↦
    ∑ w' : ZMod n → Fin d, (if ∀ i ∉ Set.range pos, w i = w' i then
        ⟪(EuclideanSpace.single (w' ∘ pos) 1 : EuclideanSpace ℂ (Fin r → Fin d)),
          A (EuclideanSpace.single (w ∘ pos) 1)⟫_ℂ else 0) •
      EuclideanSpace.single w' (1 : ℂ)).toContinuousLinearMap

open Classical in
/-- The spin arc operator on a word. `db: spin-arc-operator` -/
theorem spinArc_single {n d r : ℕ} [NeZero n] (j : ℤ)
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d))
    (w : ZMod n → Fin d) :
    let pos (i : Fin r) : ZMod n := (j : ZMod n) + (i.val : ZMod n)
    spinArc j A (EuclideanSpace.single w 1) =
      ∑ w' : ZMod n → Fin d, (if ∀ i ∉ Set.range pos, w i = w' i then
        ⟪(EuclideanSpace.single (w' ∘ pos) 1 : EuclideanSpace ℂ (Fin r → Fin d)),
          A (EuclideanSpace.single (w ∘ pos) 1)⟫_ℂ else 0) •
        EuclideanSpace.single w' (1 : ℂ) := by
  have key (F : (ZMod n → Fin d) → SpinWords n d) :
      ((EuclideanSpace.basisFun _ ℂ).toBasis.constr ℂ F).toContinuousLinearMap
        (EuclideanSpace.single w 1) = F w := by
    have h := (EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.constr_basis ℂ F w
    rwa [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
  exact key _

open Classical in
/-- The matrix elements of the spin arc operator. `db: spin-arc-operator` -/
theorem inner_spinArc_single {n d r : ℕ} [NeZero n] (j : ℤ)
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d))
    (w' w : ZMod n → Fin d) :
    let pos (i : Fin r) : ZMod n := (j : ZMod n) + (i.val : ZMod n)
    ⟪(EuclideanSpace.single w' 1 : SpinWords n d), spinArc j A (EuclideanSpace.single w 1)⟫_ℂ =
      if ∀ i ∉ Set.range pos, w i = w' i then
        ⟪(EuclideanSpace.single (w' ∘ pos) 1 : EuclideanSpace ℂ (Fin r → Fin d)),
          A (EuclideanSpace.single (w ∘ pos) 1)⟫_ℂ else 0 := by
  intro pos
  have key (F : (ZMod n → Fin d) → ℂ) :
      ⟪(EuclideanSpace.single w' 1 : SpinWords n d),
        ∑ c, F c • EuclideanSpace.single c (1 : ℂ)⟫_ℂ = F w' := by
    simp [inner_sum, inner_smul_right, EuclideanSpace.inner_single_left]
  exact (congrArg _ (spinArc_single j A w)).trans (key _)

end CftAnyons
