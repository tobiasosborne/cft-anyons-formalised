/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.ProtectedBand.Returns

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The protected-band estimate for ordered words -/

@[expose] public section

open scoped TensorProduct InnerProductSpace
open ContinuousLinearMap TensorProduct NormedSpace

namespace CftAnyons.ReturnRegister

private theorem ordered_expand {R I : Type*} [Semiring R] [Fintype I] {d : ℕ}
    (f : Fin d → I → R) :
    (List.ofFn fun j ↦ ∑ i, f j i).prod = ∑ c : Fin d → I, (List.ofFn fun j ↦ f j (c j)).prod := by
  classical
  induction d with
  | zero => simp
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ I)
    rw [← Fintype.sum_equiv e (fun x ↦ (List.ofFn fun j ↦ f j (e x j)).prod) _ (by simp)]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [List.ofFn_succ, List.prod_cons, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ih, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _

private theorem telescope_word {R : Type*} [Monoid R] (G : ℝ → R)
    (hG : ∀ s t, G (s + t) = G s * G t) {d : ℕ} (A : Fin (d + 1) → R)
    (t : Fin (d + 1) → ℝ) :
    (List.ofFn fun j ↦ G (t j) * A j * G (-t j)).prod =
      G (t 0) * (A 0 * (List.ofFn fun j : Fin d ↦ G (t j.succ - t j.castSucc) * A j.succ).prod) *
        G (-t (Fin.last d)) := by
  induction d with
  | zero => simp [List.ofFn_succ, mul_assoc]
  | succ d ih =>
    have htail := ih (A ∘ Fin.succ) (t ∘ Fin.succ)
    simp only [Function.comp_apply] at htail
    rw [List.ofFn_succ, List.prod_cons, htail,
      List.ofFn_succ, List.prod_cons]
    have he : G (-t 0) * G (t (Fin.succ 0)) = G (t (Fin.succ 0) - t 0) := by
      rw [← hG, sub_eq_neg_add]
    simp only [Fin.succ_last, Fin.castSucc_zero, Fin.castSucc_succ]
    rw [mul_assoc (G (t 0)), mul_assoc (G (t 0)), mul_assoc (A 0),
      ← mul_assoc (G (-t 0)), ← mul_assoc (G (-t 0)), he]
    simp only [mul_assoc]

private theorem prod_mul_projection {R : Type*} [Monoid R] (P : R) (hP : P * P = P)
    {d : ℕ} (A : Fin d → R) (hA : ∀ j, P * A j = A j) :
    let B := (List.ofFn A).prod
    P * (B * P) = B * P ∧ (List.ofFn fun j ↦ A j * P).prod * P = B * P := by
  dsimp only
  induction d with
  | zero => simpa
  | succ d ih =>
    obtain ⟨hl, hr⟩ := ih (A ∘ Fin.succ) (fun j ↦ hA j.succ)
    simp only [List.ofFn_succ, List.prod_cons]
    constructor
    · simp [← mul_assoc, hA]
    · simp only [Function.comp_def] at hl hr
      simp only [mul_assoc, hr, hl]

private theorem norm_list_word_le {R : Type*} [NormedRing R] [NormOneClass R]
    {d : ℕ} (A : Fin d → R) (hA : ∀ j, ‖A j‖ ≤ 2) :
    ‖(List.ofFn A).prod‖ ≤ (2 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact norm_mul_le_of_le (hA 0) (ih (A ∘ Fin.succ) (fun j ↦ hA j.succ))

variable {a b : ℝ} {φ : ℝ → ℂ} {n : ℕ} (S : ReturnRegister a b φ n)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

local instance : CompleteSpace (E ⊗[ℂ] S.space) := FiniteDimensional.completeSpace ℂ _

local notation "Vₑ" =>
  (flip (TensorProduct.mkL ℂ E (ReturnRegister.space S))) (ReturnRegister.e S)
local notation "p" => Submodule.starProjection (ℂ ∙ ReturnRegister.e S)
local notation "Op" => E →L[ℂ] E
local notation "RegOp" => (ReturnRegister.space S) →L[ℂ] (ReturnRegister.space S)
local notation "FullOp" => (E ⊗[ℂ] (ReturnRegister.space S)) →L[ℂ] (E ⊗[ℂ] (ReturnRegister.space S))
local notation "U[" T "," t "]" => exp ((Complex.I * (↑(t : ℝ) : ℂ)) • T)

private theorem propagator_add {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [NormedAlgebra ℚ R] [CompleteSpace R] (T : R) (x y : ℝ) :
    U[T, x + y] = U[T, x] * U[T, y] := by
  rw [Complex.ofReal_add, mul_add, add_smul, exp_add_of_commute]
  exact ((Commute.refl T).smul_left _).smul_right _

-- heartbeats: elaborate both ordered expansions on finite-dimensional Hilbert spaces.
set_option maxHeartbeats 600000 in
-- Elaborating both finite expansions and their operator-norm estimates takes extra steps.
private theorem ordered_bound (P D : Op) (hP : IsStarProjection P) (hD : 0 ≤ D)
    (hPD : P * D * P = D) {d : ℕ} (hd : d ≤ n) (A : Fin (d + 1) → Op)
    (hA : ∀ j, ‖A j‖ ≤ 1) (t : Fin (d + 1) → ℝ) (q : ℝ)
    (hq : ∀ i j, i ≠ j → ‖φ (t i - t j)‖ ≤ q) :
    let K := S.hamiltonian P D
    let P₁ := mapL P (1 : RegOp)
    ‖((Vₑ).adjoint ∘L P₁ ∘L
      (List.ofFn fun j ↦ U[K, t j] * mapL (A j) (1 : RegOp) * U[K, -t j]).prod ∘L P₁ ∘L Vₑ) -
      P * (List.ofFn fun j ↦ U[D, t j] * (P * A j * P) * U[D, -t j]).prod * P‖ ≤
      6 ^ d * d * q := by
  classical
  dsimp only
  by_cases hE : Subsingleton E
  · have := hE
    have hq₀ : 0 ≤ (d : ℝ) * q := by
      cases d with
      | zero => simp
      | succ d =>
        have := (norm_nonneg _).trans (hq 0 1 (by simp))
        positivity
    rw [Subsingleton.elim (α := Op) (_ - _) 0, norm_zero, mul_assoc]
    positivity
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
  let : NormedAlgebra ℚ Op := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ FullOp := .restrictScalars ℚ ℂ _
  let K := S.hamiltonian P D
  let s (j : Fin d) := t j.succ - t j.castSucc
  let left := P * U[D, t 0] * A 0
  let right := P * U[D, -t (Fin.last d)]
  let C := (Vₑ).adjoint ∘L mapL P (1 : RegOp) ∘L
      (List.ofFn fun j ↦ U[K, t j] * mapL (A j) (1 : RegOp) * U[K, -t j]).prod ∘L
      mapL P (1 : RegOp) ∘L Vₑ
  let F := P * (List.ofFn fun j ↦ U[D, t j] * (P * A j * P) * U[D, -t j]).prod * P
  change ‖C - F‖ ≤ _
  have hc (z : ℝ) : Commute P (U[D, z]) :=
    ((show Commute P D from (mul_hamiltonian_data_eq hP hPD).1.trans
      (mul_hamiltonian_data_eq hP hPD).2.symm).smul_right _).exp_right
  have hpp := hP.isIdempotentElem.eq
  let T (j : Fin d) (i : Fin 3) : Op :=
    if i = 0 then 1 - P else if i = 1 then P else P * U[D, s j] - P
  let M (j : Fin d) (i : Fin 3) : RegOp :=
    if i = 2 then p else U[if i = 0 then S.L₀ else S.L₁, s j]
  let Data (c : Fin d → Fin 3) :=
    left * (List.ofFn fun j ↦ T j (c j) * A j.succ).prod * right
  let amp (c : Fin d → Fin 3) : ℂ :=
    ⟪S.e, (List.ofFn fun j ↦ M j (c j)).prod S.e⟫_ℂ
  let keep (c : Fin d → Fin 3) : ℂ := if ∃ j, c j = 0 then 0 else 1
  have hC : C = ∑ c, amp c • Data c := by
    have hU (j : Fin d) :
        U[K, s j] * mapL (A j.succ) (1 : RegOp) =
          ∑ i : Fin 3, mapL (T j i * A j.succ) (M j i) := by
      rw [S.exp_hamiltonian_three_terms P D hP hPD, add_mul, add_mul]
      simp [Fin.sum_univ_succ, T, M, ← mapL_mul, add_assoc]
    let L : FullOp →L[ℂ] Op :=
      compL ℂ E (E ⊗[ℂ] S.space) E (Vₑ).adjoint ∘L
        (compL ℂ E (E ⊗[ℂ] S.space) (E ⊗[ℂ] S.space)).flip Vₑ
    have hs :
        C = left * L ((List.ofFn fun j : Fin d ↦ U[K, s j] * mapL (A j.succ) (1 : RegOp)).prod) *
          right := by
      dsimp only [C]
      rw [telescope_word (fun x ↦ U[K, x]) (propagator_add K)]
      let W := (List.ofFn fun j : Fin d ↦ U[K, s j] * mapL (A j.succ) (1 : RegOp)).prod
      have hV (z : E ⊗[ℂ] S.space) :
          (Vₑ).adjoint (mapL (A 0) (1 : RegOp) z) = A 0 ((Vₑ).adjoint z) := by
        have h : (Vₑ).adjoint ∘L mapL (A 0) (1 : RegOp) = A 0 ∘L (Vₑ).adjoint := by
          apply ContinuousLinearMap.coe_inj.mp
          apply TensorProduct.ext'
          intro y w
          change (Vₑ).adjoint (mapL (A 0) (1 : RegOp) (y ⊗ₜ[ℂ] w)) =
            A 0 ((Vₑ).adjoint (y ⊗ₜ[ℂ] w))
          simp [S.adjoint_band_inclusion_tmul]
        exact DFunLike.congr_fun h z
      have hleft (z : E ⊗[ℂ] S.space) :
          (Vₑ).adjoint (mapL P (1 : RegOp) (U[K, t 0] z)) =
            (P * U[D, t 0]) ((Vₑ).adjoint z) :=
        DFunLike.congr_fun (S.adjoint_band_inclusion_comp_exp P D hP hPD _) z
      have hright (x : E) :
          U[K, -t (Fin.last d)] (mapL P (1 : RegOp) (Vₑ x)) = Vₑ (right x) :=
        DFunLike.congr_fun (S.exp_comp_band_inclusion P D hP hPD _) x
      ext x
      change (Vₑ).adjoint (mapL P (1 : RegOp) (U[K, t 0] (mapL (A 0) (1 : RegOp)
        (W (U[K, -t (Fin.last d)] (mapL P (1 : RegOp) (Vₑ x))))))) = (left * L W * right) x
      rw [hright, hleft, hV]
      rfl
    rw [hs]
    simp_rw [hU, ordered_expand]
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    have hprod :
        (List.ofFn fun j ↦ mapL (T j (c j) * A j.succ) (M j (c j))).prod =
        mapL (List.ofFn fun j ↦ T j (c j) * A j.succ).prod
          (List.ofFn fun j ↦ M j (c j)).prod := by
      simpa only [List.map_ofFn, Function.comp_def] using
        (List.ofFn (fun j : Fin d ↦ j)).prod_hom₂
          (mapL : Op → RegOp → FullOp) (fun _ _ _ _ ↦ mapL_mul ..) mapL_one_one
          (fun j ↦ T j (c j) * A j.succ) (fun j ↦ M j (c j))
    rw [hprod]
    change left * ((Vₑ).adjoint ∘L _ ∘L Vₑ) * right = _
    rw [S.adjoint_band_inclusion_comp_mapL, mul_smul_comm, smul_mul_assoc]
  have hF : F = ∑ c, keep c • Data c := by
    let B (j : Fin d) := (P * U[D, s j]) * A j.succ
    have hB (j : Fin d) : P * B j = B j := by simp [B, ← mul_assoc, hpp]
    have hsum (j : Fin d) :
        B j = ∑ i : Fin 3, if i = 0 then 0 else T j i * A j.succ := by
      simp [Fin.sum_univ_succ, T, B, ← add_mul, add_comm P]
    have hre : F = left * (List.ofFn B).prod * right := by
      dsimp only [F]
      rw [telescope_word (fun x ↦ U[D, x]) (propagator_add D)]
      have hcoe (j : Fin d) : U[D, s j] * (P * A j.succ * P) = B j * P := by
        change U[D, s j] * (P * A j.succ * P) = (P * U[D, s j] * A j.succ) * P
        rw [← mul_assoc, ← mul_assoc, ← (hc (s j)).eq]
      change P * (U[D, t 0] * ((P * A 0 * P) *
        (List.ofFn fun j : Fin d ↦ U[D, s j] * (P * A j.succ * P)).prod) *
        U[D, -t (Fin.last d)]) * P = _
      rw [show (fun j : Fin d ↦ U[D, s j] * (P * A j.succ * P)) =
        (fun j ↦ B j * P) from funext hcoe]
      have hlast : U[D, -t (Fin.last d)] * P = right := (hc _).eq.symm
      have hpr : P * right = right := by simp [right, ← mul_assoc, hpp]
      obtain ⟨hl, hr⟩ := prod_mul_projection P hpp B hB
      have htail : P * ((List.ofFn fun j ↦ B j * P).prod * right) =
          (List.ofFn B).prod * right := by
        calc
          _ = (P * ((List.ofFn fun j ↦ B j * P).prod * P)) * right := by
            simp only [mul_assoc, hpr]
          _ = _ := by rw [hr, hl, mul_assoc, hpr]
      have hstart (Z : Op) : P * (U[D, t 0] * (P * Z)) = P * (U[D, t 0] * Z) := by
        have hmul : P * (U[D, t 0] * P) = P * U[D, t 0] := by
          rw [← (hc (t 0)).eq, ← mul_assoc P P, hpp]
        calc
          _ = (P * (U[D, t 0] * P)) * Z := by simp only [mul_assoc]
          _ = _ := by rw [hmul, mul_assoc]
      simp only [left, mul_assoc, hlast, htail, hstart]
    rw [hre]
    have hexp := ordered_expand (fun (j : Fin d) (i : Fin 3) ↦
      if i = 0 then 0 else T j i * A j.succ)
    simp_rw [← hsum] at hexp
    rw [hexp, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hz : ∃ j, c j = 0
    · obtain ⟨j, hj⟩ := hz
      have hh : (0 : Op) ∈ List.ofFn (fun i ↦
          if c i = 0 then 0 else T i (c i) * A i.succ) := by
        exact List.mem_ofFn.mpr ⟨j, by simp [hj]⟩
      simp [keep, show ∃ j, c j = 0 from ⟨j, hj⟩, List.prod_eq_zero hh]
    · push Not at hz
      simp [keep, hz, Data]
  rw [hC, hF, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, ‖amp c • Data c - keep c • Data c‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d → Fin 3, (d * q) * 2 ^ d := by
      apply Finset.sum_le_sum
      intro c _
      rw [← sub_smul, norm_smul]
      have hdata (j : Fin d) : ‖T j (c j)‖ ≤ 2 := by
        unfold T
        split_ifs
        · exact hP.one_sub.norm_le.trans (by norm_num)
        · exact hP.norm_le.trans (by norm_num)
        · exact (norm_sub_le _ _).trans (by
            have hh := norm_mul_le_of_le hP.norm_le
              (norm_propagator_le_one (IsSelfAdjoint.of_nonneg hD) (s j))
            linarith [hP.norm_le])
      have hleft : ‖left‖ ≤ 1 := by
        exact (norm_mul_le_of_le (norm_mul_le_of_le hP.norm_le
          (norm_propagator_le_one (IsSelfAdjoint.of_nonneg hD) _)) (hA 0)).trans (by norm_num)
      have hright : ‖right‖ ≤ 1 := by
        exact (norm_mul_le_of_le hP.norm_le
          (norm_propagator_le_one (IsSelfAdjoint.of_nonneg hD) _)).trans (by norm_num)
      have hdatum : ‖Data c‖ ≤ 2 ^ d := by
        have hprod := norm_list_word_le (fun j ↦ T j (c j) * A j.succ) (fun j ↦
          (norm_mul_le_of_le (hdata j) (hA j.succ)).trans (by norm_num))
        simpa [Data] using norm_mul_le_of_le (norm_mul_le_of_le hleft hprod) hright
      have hamp : ‖amp c - keep c‖ ≤ d * q := by
        simpa only [amp, keep, M, s, Complex.ofReal_sub] using
          S.norm_return_coefficient_sub_le hd t q hq c
      exact mul_le_mul hamp hdatum (norm_nonneg _) ((norm_nonneg _).trans hamp)
    _ = _ := by
      simp only [Finset.sum_const, Fintype.card_pi, Finset.prod_const, Fintype.card_fin,
        Finset.card_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]
      ring

/-- An ordered word of spectator probes differs from the compressed data word by the stated
return-suppression bound. `module: protected-band.words` -/
theorem norm_compression_word_sub_le (_ha : 0 < a) (_hab : a ≤ b)
    (P D : Op) (hP : IsStarProjection P) (hD : 0 ≤ D) (hPD : P * D * P = D)
    {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + 1) (A : Fin m → Op) (hA : ∀ j, ‖A j‖ ≤ 1)
    (t : Fin m → ℝ) (q : ℝ) (hq : ∀ i j, i ≠ j → ‖φ (t i - t j)‖ ≤ q) :
    let K := S.hamiltonian P D
    let V := (TensorProduct.mkL ℂ E S.space).flip S.e
    let P₁ := mapL P (1 : RegOp)
    ‖(V.adjoint ∘L P₁ ∘L
      (List.ofFn fun j ↦ U[K, t j] * mapL (A j) (1 : RegOp) * U[K, -t j]).prod ∘L P₁ ∘L V) -
      P * (List.ofFn fun j ↦ U[D, t j] * (P * A j * P) * U[D, -t j]).prod * P‖ ≤
      6 ^ (m - 1) * ((m - 1 : ℕ) : ℝ) * q := by
  cases m with
  | zero => omega
  | succ d => simpa using ordered_bound S P D hP hD hPD (by omega) A hA t q hq

end CftAnyons.ReturnRegister
