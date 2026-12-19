/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ReturnRegister
public import CftAnyons.Results.Limits.AlternatingRegister.Construction
import Mathlib.Algebra.BigOperators.Fin

/-! # The finite-dimensional alternating register -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons.ReturnRegister

private theorem word_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (K : ℕ → Submodule ℂ E) (U : ℕ → ℝ → E →L[ℂ] E) (φ : ℝ → ℂ)
    (hU : ∀ r t x, ‖U r t x‖ = ‖x‖)
    (hstep : ∀ r < n, ∀ t x, x ∈ K r →
      U r t x - φ t • x ∈ K (r + 1) ∧ ‖U r t x - φ t • x‖ ≤ ‖x‖)
    (k r : ℕ) (hk : r + k ≤ n) (τ : Fin k → ℝ) (x y : E) (hy : y ∈ K r) :
    ∃ z ∈ K (r + k),
      ‖(List.ofFn fun j ↦ U (r + (k - 1 - j.val)) (τ j)).prod x - z‖ ≤
        ‖x - y‖ + (∑ j, ‖φ (τ j)‖) * ‖y‖ := by
  induction k generalizing r x y with
  | zero => exact ⟨y, by simpa using hy, by simp⟩
  | succ k ih =>
    let t := τ (Fin.last k)
    let y' := U r t y - φ t • y
    have ⟨hy', hy'n⟩ := hstep r (by omega) t y hy
    obtain ⟨z, hz, he⟩ := ih (r + 1) (by omega) (fun j ↦ τ j.castSucc) (U r t x) y' hy'
    refine ⟨z, (show r + 1 + k = r + (k + 1) by omega) ▸ hz, ?_⟩
    rw [List.ofFn_succ', List.prod_concat, Fin.sum_univ_castSucc]
    have hlast : U (r + (k + 1 - 1 - (Fin.last k).val)) t = U r t := by
      simp
    rw [hlast, mul_apply_eq_comp]
    have hind : (fun j : Fin k ↦ U (r + (k + 1 - 1 - j.castSucc.val)) (τ j.castSucc)) =
        fun j ↦ U (r + 1 + (k - 1 - j.val)) (τ j.castSucc) := by
      funext j
      have hindex : r + (k + 1 - 1 - j.val) = r + 1 + (k - 1 - j.val) := by
        have hj := j.isLt
        omega
      exact congrArg (fun m ↦ U m (τ j.castSucc)) hindex
    rw [hind]
    refine he.trans ?_
    have hdiff : U r t x - y' = U r t (x - y) + φ t • y := by
      dsimp [y']
      rw [map_sub]
      abel
    calc
      _ ≤ (‖x - y‖ + ‖φ t‖ * ‖y‖) + (∑ j : Fin k, ‖φ (τ j.castSucc)‖) * ‖y‖ :=
        add_le_add (by
          rw [hdiff, ← hU r t (x - y), ← norm_smul]
          exact norm_add_le (U r t (x - y)) (φ t • y))
          (mul_le_mul_of_nonneg_left hy'n (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      _ = _ := by dsimp [t]; ring

/-- A finite weighted phase gives a return-suppressing register with the specified dimension bound.
`module: alternating-register.exists_register` -/
theorem exists_of_weights (a b : ℝ) (_ha : 0 < a) (hab : a ≤ b) (d : ℕ)
    (lam w : Fin d → ℝ) (hl : ∀ r, a ≤ lam r ∧ lam r ≤ b)
    (hw : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : ReturnRegister a b (fun t ↦ ∑ r, (w r : ℂ) * Complex.exp (Complex.I * t * lam r)) n,
      Module.finrank ℂ S.space ≤ (n + 1) * d ^ n := by
  classical
  cases d with
  | zero => simp at hw1
  | succ q =>
    obtain ⟨e, K, L, he, heK, horth, hsa, hL1, hb0, hb1, hamp, hnU, hstep⟩ :=
      AlternatingRegister.exists_generators a b hab q n hn lam w hl hw hw1
    let E := EuclideanSpace ℂ (List.Bounded (Fin q) n)
    let φ (t : ℝ) := ∑ r, (w r : ℂ) * Complex.exp (Complex.I * t * lam r)
    let U (r : ℕ) (t : ℝ) : E →L[ℂ] E := NormedSpace.exp ((Complex.I * t) • L ⟨r % 2, by omega⟩)
    let S : ReturnRegister a b φ n :=
      { space := E
        e := e
        norm_e := he
        L₀ := L 0
        L₁ := L 1
        selfAdjoint₀ := hsa 0
        selfAdjoint₁ := hsa 1
        bounds₀ := hb0
        annihilates_e := hL1
        bounds₁ := hb1
        amplitude := hamp
        word_bound := by
          intro k hk hkn τ
          obtain ⟨z, hz, herr⟩ := word_error K U φ (fun r t x ↦ hnU _ t x) hstep
            k 0 (by simpa using hkn) τ e e heK
          have hkpos : 0 < k := hk.pos
          have hcoeff : ⟪e, z⟫_ℂ = 0 := horth k hkpos z (by simpa using hz)
          have hcolor (j : Fin k) : L ⟨(0 + (k - 1 - j.val)) % 2, by omega⟩ =
              if Even j.val then L 0 else L 1 := by
            have hj := j.isLt
            have hk' := Nat.odd_iff.mp hk
            by_cases h : Even j.val
            · rw [ite_eq_left h]
              apply congrArg L
              apply Fin.ext
              change (0 + (k - 1 - j.val)) % 2 = 0
              have hj' := Nat.even_iff.mp h
              omega
            · rw [ite_eq_right h]
              apply congrArg L
              apply Fin.ext
              change (0 + (k - 1 - j.val)) % 2 = 1
              have hj' := mt Nat.even_iff.mpr h
              omega
          have hprod :
              (List.ofFn fun j ↦ NormedSpace.exp ((Complex.I * τ j) •
                if Even j.val then L 0 else L 1)).prod =
              (List.ofFn fun j ↦ U (0 + (k - 1 - j.val)) (τ j)).prod := by
            simp only [U, hcolor]
          rw [hprod]
          let v := (List.ofFn fun j ↦ U (0 + (k - 1 - j.val)) (τ j)).prod e
          change ‖⟪e, v⟫_ℂ‖ ≤ _
          rw [show ⟪e, v⟫_ℂ = ⟪e, v - z⟫_ℂ by simp [inner_sub_right, hcoeff]]
          exact (norm_inner_le_norm e (v - z)).trans (by simpa [he, v] using herr) }
    refine ⟨S, ?_⟩
    change Module.finrank ℂ (EuclideanSpace ℂ (List.Bounded (Fin q) n)) ≤ (n + 1) * (q + 1) ^ n
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun _ ℂ).toBasis, List.Bounded.card]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _ : Fin (n + 1), (q + 1) ^ n := by
        apply Finset.sum_le_sum
        intro j _
        exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos q) (Nat.le_of_lt_succ j.isLt))
      _ = _ := by simp

end CftAnyons.ReturnRegister
