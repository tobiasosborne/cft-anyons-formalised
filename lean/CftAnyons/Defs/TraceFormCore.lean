/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitaryFusion.Trace
public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The inner product of the trace form

For a pairing of `X` with `X'` in a unitary fusion category, the trace form is an inner product on
`X ⟶ Y`. It depends on the pairing. So it is explicit data, a `def` that is never an instance, and
the morphism space gets no norm from this file.

## Main definitions

* `CategoryTheory.ExactPairing.traceFormCore`: the trace form as an `InnerProductSpace.Core`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ExactPairing

open MonoidalCategory
open scoped DaggerCategory ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C] {X Y : C}

/-- The trace form is Hermitian. `db: trace-form` -/
theorem star_traceForm (X' : C) [ExactPairing X X'] (f g : X ⟶ Y) :
    star (traceForm X' f g) = traceForm X' g f := by
  simp [traceForm, trace, ← unitScalar_dagger]

/-- The trace form is additive in the first argument. `db: trace-form` -/
theorem traceForm_add_left (X' : C) [ExactPairing X X'] (f g k : X ⟶ Y) :
    traceForm X' (f + g) k = traceForm X' f k + traceForm X' g k := by
  simp [traceForm, trace]

/-- The trace form is conjugate linear in the first argument. `db: trace-form` -/
theorem traceForm_smul_left (X' : C) [ExactPairing X X'] (c : ℂ) (f g : X ⟶ Y) :
    traceForm X' (c • f) g = star c * traceForm X' f g := by
  simp [traceForm, trace]

/-- The trace form of a pairing as an inner product on `X ⟶ Y`. It depends on the pairing and is
never an instance. `db: trace-form-space` -/
@[instance_reducible]
noncomputable def traceFormCore {X : C} (Y X' : C) [ExactPairing X X'] :
    InnerProductSpace.Core ℂ (X ⟶ Y) where
  inner := traceForm X'
  conj_inner_symm f g := star_traceForm X' g f
  re_inner_nonneg f := (Complex.nonneg_iff.1 (traceForm_self_nonneg X' f)).1
  add_left := traceForm_add_left X'
  smul_left f g c := traceForm_smul_left X' c f g
  definite _ := (traceForm_self_eq_zero_iff X').1

end CategoryTheory.ExactPairing
