/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockPath
public import CftAnyons.Defs.ClockSelector
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Charts and canonical vectors on clock paths -/

@[expose] public section

open scoped TensorProduct
open Module

namespace CftAnyons

noncomputable section

variable {Q : Type*} {n : ℕ} [Fintype Q] [DecidableEq Q]
variable {F : (Fin n → ClockLetter Q n) → Type*} [∀ w, NormedAddCommGroup (F w)]
  [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
  [∀ e, InnerProductSpace ℂ (M e)] [∀ e, CompleteSpace (M e)]

/-- The path chart of candidate `q`: the legal words with one mark of `q` are identified with the
spaces of the clock form, tensored with the spin space `S`, and every row along the path is the
corresponding edge of the clock form. `db: clock-path-chart` -/
structure ClockPathChart (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e) (q : Q)
    (F₀ M₀ G₀ S : Type*) [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
    [NormedAddCommGroup M₀] [InnerProductSpace ℂ M₀]
    [NormedAddCommGroup G₀] [InnerProductSpace ℂ G₀]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (i₀ : F₀ →ₗᵢ[ℂ] M₀) (j₀ : G₀ →ₗᵢ[ℂ] M₀) (m : ℕ) (hm : m ≤ n - 1)
    (Y : Fin m → Submodule ℂ S) where
  /-- The branch is absent or reaches the last site. -/
  length : m = 0 ∨ m = n - 1
  /-- The branch spin spaces are nested in decreasing order. -/
  antitone : Antitone Y
  /-- The coordinates on the idle word space. -/
  idle (j : Fin n) : F (clockPathWord q j .idle) ≃ₗᵢ[ℂ] F₀ ⊗[ℂ] S
  /-- The coordinates on the sweep word spaces. -/
  sweep (j : Fin n) (y : Fin (n - 1)) : F (clockPathWord q j (.sweep y)) ≃ₗᵢ[ℂ] M₀ ⊗[ℂ] S
  /-- The coordinates on the finished word space. -/
  done (j : Fin n) : F (clockPathWord q j .done) ≃ₗᵢ[ℂ] G₀ ⊗[ℂ] S
  /-- The coordinates on a branch word space. -/
  branch (j : Fin n) (k : Fin m) :
    F (clockPathWord q j (.branch (Fin.castLE hm k))) ≃ₗᵢ[ℂ] ((Y k).subtype.lTensor F₀).range
  /-- The branch spaces vanish when the branch is absent. -/
  absent (j : Fin n) (k : Fin (n - 1)) : m = 0 → Subsingleton (F (clockPathWord q j (.branch k)))
  /-- The row norm at the start of the sweep. -/
  row_start (j : Fin n) (y : Fin (n - 1)) (hy : y.val = 0) (e : MoveEdge Q n)
    (h₁ : e.src = clockPathWord q j .idle) (h₂ : e.tgt = clockPathWord q j (.sweep y))
    (x : PiLp 2 F) :
    ‖moveRow δ α β e x‖ =
      ‖sweep j y (x (clockPathWord q j (.sweep y))) -
        (δ : ℂ) • i₀.rTensor S (idle j (x (clockPathWord q j .idle)))‖
  /-- The row norm along the sweep. -/
  row_sweep (j : Fin n) (y y' : Fin (n - 1)) (hy : y'.val = y.val + 1) (e : MoveEdge Q n)
    (h₁ : e.src = clockPathWord q j (.sweep y)) (h₂ : e.tgt = clockPathWord q j (.sweep y'))
    (x : PiLp 2 F) :
    ‖moveRow δ α β e x‖ =
      ‖sweep j y' (x (clockPathWord q j (.sweep y'))) -
        sweep j y (x (clockPathWord q j (.sweep y)))‖
  /-- The row norm at the finish of the sweep. -/
  row_done (j : Fin n) (y : Fin (n - 1)) (hy : y.val + 2 = n) (e : MoveEdge Q n)
    (h₁ : e.src = clockPathWord q j .done) (h₂ : e.tgt = clockPathWord q j (.sweep y))
    (x : PiLp 2 F) :
    ‖moveRow δ α β e x‖ =
      ‖sweep j y (x (clockPathWord q j (.sweep y))) -
        j₀.rTensor S (done j (x (clockPathWord q j .done)))‖
  /-- The row norm at the start of the branch. -/
  row_branch (j : Fin n) (k : Fin m) (hk : k.val = 0) (e : MoveEdge Q n)
    (h₁ : e.src = clockPathWord q j .idle)
    (h₂ : e.tgt = clockPathWord q j (.branch (Fin.castLE hm k)))
    (x : PiLp 2 F) :
    ‖moveRow δ α β e x‖ =
      ‖((branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k))))) : F₀ ⊗[ℂ] S) -
        (δ : ℂ) • idle j (x (clockPathWord q j .idle))‖
  /-- The row norm along the branch. -/
  row_extend (j : Fin n) (k k' : Fin m) (hk : k'.val = k.val + 1) (e : MoveEdge Q n)
    (h₁ : e.src = clockPathWord q j (.branch (Fin.castLE hm k)))
    (h₂ : e.tgt = clockPathWord q j (.branch (Fin.castLE hm k')))
    (x : PiLp 2 F) :
    ‖moveRow δ α β e x‖ =
      ‖((branch j k' (x (clockPathWord q j (.branch (Fin.castLE hm k'))))) : F₀ ⊗[ℂ] S) -
        ((branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k))))) : F₀ ⊗[ℂ] S)‖
  /-- Rows entering absent branch spaces are zero. -/
  row_absent (j : Fin n) (k : Fin (n - 1)) (hm0 : m = 0) (e : MoveEdge Q n)
    (h₂ : e.tgt = clockPathWord q j (.branch k)) : moveRow δ α β e = 0

namespace ClockPathChart

variable {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e} {q : Q}
  {F₀ M₀ G₀ S : Type*} [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
  [NormedAddCommGroup M₀] [InnerProductSpace ℂ M₀]
    [NormedAddCommGroup G₀] [InnerProductSpace ℂ G₀]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {i₀ : F₀ →ₗᵢ[ℂ] M₀} {j₀ : G₀ →ₗᵢ[ℂ] M₀} {m : ℕ} {hm : m ≤ n - 1} {Y : Fin m → Submodule ℂ S}

/-- The normalised kernel vector of the clock at site `j` with spin `v`, for a central pair
`(f₀, g₀)` with `j₀ g₀ = i₀ f₀`. `db: clock-kernel-vector` -/
def kernelVec (c : ClockPathChart δ α β q F₀ M₀ G₀ S i₀ j₀ m hm Y) (f₀ : F₀) (g₀ : G₀) (j : Fin n)
    (v : ↥(⨅ k, Y k)) : PiLp 2 F :=
  ((((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) • (
    PiLp.single 2 (clockPathWord q j .idle) ((c.idle j).symm (f₀ ⊗ₜ (v : S))) +
    ∑ y, (δ : ℂ) • PiLp.single 2 (clockPathWord q j (.sweep y))
      ((c.sweep j y).symm (i₀ f₀ ⊗ₜ (v : S))) +
    (δ : ℂ) • PiLp.single 2 (clockPathWord q j .done) ((c.done j).symm (g₀ ⊗ₜ (v : S))) +
    ∑ k, (δ : ℂ) • PiLp.single 2 (clockPathWord q j (.branch (Fin.castLE hm k)))
      ((c.branch j k).symm ⟨(Y k).subtype.lTensor F₀ (f₀ ⊗ₜ ⟨(v : S), (iInf_le Y k) v.2⟩),
        LinearMap.mem_range_self _ _⟩))

/-- The coherent idle embedding `v ↦ n^{-1/2} ∑_j p^j |j, f₀ ⊗ v⟩` of L10 (3).
`db: coherent-idle-embedding` -/
def idleEmbedding [FiniteDimensional ℂ F₀] [FiniteDimensional ℂ S]
    (c : ClockPathChart δ α β q F₀ M₀ G₀ S i₀ j₀ m hm Y) (f₀ : F₀) (p : ℂ) :
    ↥(⨅ k, Y k) →L[ℂ] PiLp 2 F :=
  ∑ j : Fin n, ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)) •
    ((PiLp.continuousLinearEquiv 2 ℂ F).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ F (clockPathWord q j .idle) ∘L
      (c.idle j).symm.toLinearIsometry.toContinuousLinearMap ∘L
      LinearMap.toContinuousLinearMap ((TensorProduct.mk ℂ F₀ S f₀) ∘ₗ (⨅ k, Y k).subtype))

end ClockPathChart

end

end CftAnyons
