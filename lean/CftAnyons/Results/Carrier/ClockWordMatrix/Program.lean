/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate

/-! # The program of the clock on a word fibre -/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace CftAnyons.UnitChart

noncomputable section

variable {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))

private theorem programSite_head (t : Fin (n * R)) {a : ClockLetter Unit (n * R)} {i : ℕ}
    {hi : 1 ≤ i} {hn : i + 1 ≤ n * R} (ha : a = .G () i hi hn) (h : i + 1 = n * R)
    (hl : n * R = payloadLength a) (x y : Payload n R V a) :
    programSite K t ![⟨a, x⟩] ![⟨a, y⟩] =
      ((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
        ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
            (EuclideanSpace.single (fun l ↦ y.1 (Fin.cast hl l)) 1),
          K ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
            (EuclideanSpace.single (fun l ↦ x.1 (Fin.cast hl l)) 1))⟫_ℂ := by
  subst ha
  simp only [programSite, Matrix.cons_val_zero]
  rw [dite_eq_left h, dite_eq_left h]

/-- The one-site matrix of the program vanishes unless both letters are the final collecting head.
`module: clock-word-matrix.program` -/
theorem programSite_eq_zero (t : Fin (n * R)) (a b : Letter n R V)
    (h : ∀ i hi hn, i + 1 = n * R → a.1 = .G () i hi hn → b.1 ≠ .G () i hi hn) :
    programSite K t ![a] ![b] = 0 := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  simp only [programSite, Matrix.cons_val_zero]
  split
  next _ i hi hn x' _ l hl hln y' h₁ h₂ =>
    split_ifs with h₃ h₄
    · obtain rfl : i = l := by omega
      simp only [Sigma.mk.injEq] at h₁ h₂
      exact absurd h₂.1 (h i hi hn h₃ h₁.1)
    · rfl
    · rfl
  · rfl

private theorem constr_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ι → Prop)
    [∀ x y, Decidable (P x y)] (m : ι → ι → ℂ)
    (x y : ι) :
    (((EuclideanSpace.basisFun ι ℂ).toBasis.constr ℂ fun x ↦ ∑ y, if P x y then
      m x y • EuclideanSpace.single y (1 : ℂ) else 0).toContinuousLinearMap
        (EuclideanSpace.single x 1)) y = if P x y then m x y else 0 := by
  rw [LinearMap.coe_toContinuousLinearMap', ← EuclideanSpace.basisFun_apply,
    ← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis, PiLp.sum_apply,
    Finset.sum_eq_single y]
  · split_ifs <;> simp
  · intro z _ hz
    split_ifs <;> simp [hz.symm]
  · simp

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- The matrix of the program on a word fibre is a sum over sites of the one-site matrix
`programSite`. `module: clock-word-matrix.program` -/
theorem program_single_apply (v : Fin (n * R) → ClockLetter Unit (n * R))
    (x y : ∀ i, Payload n R V (v i)) :
    (program (((n * R : ℕ) : ℝ) ^ 2)⁻¹ K v (EuclideanSpace.single x 1)) y =
      ∑ t, if ∀ l, l ≠ t → x l = y l then
        programSite K t ![⟨v t, x t⟩] ![⟨v t, y t⟩] else 0 := by
  rw [program]
  dsimp only
  rw [smul_apply, sum_apply, PiLp.smul_apply, PiLp.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split
  next q i hi hn ha =>
    by_cases hN : i + 1 = n * R
    · rw [dite_eq_left hN]
      have hl : n * R = payloadLength (v t) := by simp [ha, payloadLength, hN]
      refine (congrArg (_ * ·) (constr_single_apply _ _ x y)).trans ?_
      rw [mul_ite, mul_zero]
      refine ite_congr rfl (fun _ ↦ ?_) fun _ ↦ rfl
      rw [programSite_head K t ha hN hl]
      simp only [clockNorm, Nat.cast_mul]
    · have hz : programSite K t ![⟨v t, x t⟩] ![⟨v t, y t⟩] = 0 :=
        programSite_eq_zero K t _ _ fun i' _ _ hi' h ↦ by
          cases ha.symm.trans h
          exact absurd hi' hN
      simp [dite_eq_right hN, hz]
  next a ha =>
    rw [programSite_eq_zero K t _ _ fun i hi hn _ h ↦ absurd h (ha _ i hi hn)]
    simp

end

end CftAnyons.UnitChart
