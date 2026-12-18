/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The word shift

The cyclic right shift of `n` spins, each with orthonormal basis `α`, acting on the space of complex
functions on words `Fin n → α`.

## Main definitions

* `CftAnyons.wordShift`: the word shift.

## Main results

* `CftAnyons.wordShift_single`: the word shift sends the basis vector of a word to that of the
  shifted word.
-/

@[expose] public section

namespace CftAnyons

/-- The word shift `S_n`: the unitary on functions of words `w : Fin n → α` that sends the basis
vector of `w` to that of `w ∘ (finRotate n).symm`, the cyclic right shift of `w`.
`db: word-shift` -/
noncomputable def wordShift (n : ℕ) (α : Type*) [Fintype α] :
    EuclideanSpace ℂ (Fin n → α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → α) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ((finRotate n).arrowCongr (Equiv.refl α))

/-- The word shift sends the basis vector of a word `w` to that of its cyclic right shift
`w ∘ (finRotate n).symm`, whose letter at `t + 1` is `w t`. `db: word-shift` -/
theorem wordShift_single {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (w : Fin n → α) :
    wordShift n α (EuclideanSpace.single w 1) =
      EuclideanSpace.single (w ∘ (finRotate n).symm) 1 := by
  rw [wordShift, LinearIsometryEquiv.piLpCongrLeft_single]
  rfl

end CftAnyons
