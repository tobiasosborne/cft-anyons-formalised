/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# The quadratic form of a clock

A clock has a main path between two insertions `i : F → M` and `j : G → M`, and a branch of heads
in `F`. Its quadratic form is the sum of the squared lengths of all edges.

## Main definitions

* `CftAnyons.clockForm`: the quadratic form.

## Main results

* `CftAnyons.clockForm_succ_zero`, `CftAnyons.clockForm_succ_succ`: the form with its first and
  last edges split off, without and with a branch.
-/

@[expose] public section

namespace CftAnyons

variable {F M G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The clock form. The main path visits `δ • i f, u 0, …, u (n - 1), j g`, which gives `n + 1`
edges, and the branch visits `δ • f, w 0, …, w (m - 1)`, which gives `m` edges. The form is the sum
of the squared lengths of all edges. Edge number `y` of the main path leads from entry `y` of
`δ • i f, u 0, …, u (n - 1)` to entry `y` of `u 0, …, u (n - 1), j g`, and edge number `k` of the
branch leads from entry `k` of `δ • f, w 0, …, w (m - 1)` to `w k`. `db: clock-form` -/
noncomputable def clockForm (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M) (δ : ℝ) {n m : ℕ}
    (f : F) (u : Fin n → M) (g : G) (w : Fin m → F) : ℝ :=
  ∑ y : Fin (n + 1), ‖(Fin.snoc u (j g) : Fin (n + 1) → M) y -
      (Fin.cons (δ • i f) u : Fin (n + 1) → M) y‖ ^ 2 +
    ∑ k : Fin m, ‖w k - (Fin.cons (δ • f) w : Fin (m + 1) → F) k.castSucc‖ ^ 2

variable (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M) (δ : ℝ) {n m : ℕ} (f : F) (g : G)

/-- The clock form is nonnegative. `db: clock-form` -/
theorem clockForm_nonneg (u : Fin n → M) (w : Fin m → F) : 0 ≤ clockForm i j δ f u g w :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The main path has two insertion edges and the edges between consecutive entries of `u`. -/
private theorem mainPath_sum (u : Fin (n + 1) → M) :
    (∑ y : Fin (n + 2), ‖(Fin.snoc u (j g) : Fin (n + 2) → M) y -
      (Fin.cons (δ • i f) u : Fin (n + 2) → M) y‖ ^ 2) =
      ‖u 0 - δ • i f‖ ^ 2 + ∑ y : Fin n, ‖u y.succ - u y.castSucc‖ ^ 2 +
        ‖u (Fin.last n) - j g‖ ^ 2 := by
  have h (y : Fin n) : (Fin.snoc u (j g) : Fin (n + 2) → M) y.castSucc.succ = u y.succ := by
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
  have h0 : (Fin.snoc u (j g) : Fin (n + 2) → M) 0 = u 0 :=
    Fin.snoc_castSucc (α := fun _ ↦ M) (i := 0) ..
  have hl : (Fin.snoc u (j g) : Fin (n + 2) → M) (Fin.last n).succ = j g :=
    Fin.snoc_last (α := fun _ ↦ M) ..
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, norm_sub_rev (u (Fin.last n)), ← add_assoc]
  simp only [h, h0, hl, Fin.cons_zero, Fin.cons_succ]

/-- The clock form without a branch. `db: clock-form` -/
theorem clockForm_succ_zero (u : Fin (n + 1) → M) (w : Fin 0 → F) :
    clockForm i j δ f u g w =
      ‖u 0 - δ • i f‖ ^ 2 + ∑ y : Fin n, ‖u y.succ - u y.castSucc‖ ^ 2 +
        ‖u (Fin.last n) - j g‖ ^ 2 := by
  rw [clockForm, mainPath_sum, Fin.sum_univ_zero, add_zero]

/-- The clock form with a branch. `db: clock-form` -/
theorem clockForm_succ_succ (u : Fin (n + 1) → M) (w : Fin (m + 1) → F) :
    clockForm i j δ f u g w =
      ‖u 0 - δ • i f‖ ^ 2 + ∑ y : Fin n, ‖u y.succ - u y.castSucc‖ ^ 2 +
        ‖u (Fin.last n) - j g‖ ^ 2 +
      ‖w 0 - δ • f‖ ^ 2 + ∑ k : Fin m, ‖w k.succ - w k.castSucc‖ ^ 2 := by
  rw [clockForm, mainPath_sum, Fin.sum_univ_succ, ← add_assoc]
  rfl

end CftAnyons
