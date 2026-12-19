/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.ProtectedBand.Common

import Mathlib.Data.List.ChainOfFn

/-! # Return amplitudes for arbitrary choices of register factors -/

@[expose] public section

open scoped InnerProductSpace
open ContinuousLinearMap NormedSpace

namespace CftAnyons.ReturnRegister

variable {a b : ℝ} {φ : ℝ → ℂ} {n : ℕ} (S : ReturnRegister a b φ n)

local notation "RegOp" => (ReturnRegister.space S) →L[ℂ] (ReturnRegister.space S)
local notation "p" => Submodule.starProjection (ℂ ∙ ReturnRegister.e S)
local notation "U[" T "," t "]" => exp ((Complex.I * (t : ℂ)) • T)

private theorem exp_add_time {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : H →L[ℂ] H) (s t : ℝ) : U[L, s + t] = U[L, s] * U[L, t] := by
  let : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  rw [mul_add, add_smul, exp_add_of_commute]
  exact ((Commute.refl L).smul_left _).smul_right _

/-- The operator norm of the unitary propagator of a self-adjoint operator is at most one.
`db: operator-exponential` -/
theorem norm_propagator_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {L : H →L[ℂ] H} (hL : IsSelfAdjoint L) (t : ℝ) : ‖U[L, t]‖ ≤ 1 := by
  let : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  have hs : Complex.I * (t : ℂ) ∈ skewAdjoint ℂ := by rw [skewAdjoint.mem_iff]; simp
  have hu := exp_mem_unitary_of_mem_skewAdjoint (hL.smul_mem_skewAdjoint hs)
  exact opNorm_le_bound _ zero_le_one fun x ↦ by rw [norm_map_of_mem_unitary hu, one_mul]

private noncomputable def factor (c : Fin 3) (t : ℝ) : RegOp :=
  if c = 2 then p else U[if c = 0 then S.L₀ else S.L₁, t]

private theorem norm_factor_le_one (c : Fin 3) (t : ℝ) : ‖S.factor c t‖ ≤ 1 := by
  unfold factor
  split_ifs
  · exact Submodule.starProjection_norm_le _
  · exact norm_propagator_le_one S.selfAdjoint₀ _
  · exact norm_propagator_le_one S.selfAdjoint₁ _

private abbrev Interval (m : ℕ) := Fin 3 × Fin m × Fin m

private noncomputable def intervalFactor {m : ℕ} (t : Fin m → ℝ) (i : Interval m) : RegOp :=
  S.factor i.1 (t i.2.2 - t i.2.1)

private noncomputable def returnAmplitude {m : ℕ} (t : Fin m → ℝ) (l : List (Interval m)) : ℂ :=
  ⟪S.e, (l.map (S.intervalFactor t)).prod S.e⟫_ℂ

private theorem returnAmplitude_le_one {m : ℕ} (t : Fin m → ℝ) (l : List (Interval m)) :
    ‖S.returnAmplitude t l‖ ≤ 1 := by
  have h (z : S.space) : ‖(l.map (S.intervalFactor t)).prod z‖ ≤ ‖z‖ := by
    induction l generalizing z with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, mul_def, comp_apply]
      exact ((S.intervalFactor t i).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (S.norm_factor_le_one i.1 _)).trans (ih z))
  exact (norm_inner_le_norm _ _).trans (by simpa only [S.norm_e, one_mul] using h S.e)

private theorem factor_apply_e {c : Fin 3} (hc : c ≠ 0) (t : ℝ) : S.factor c t S.e = S.e := by
  unfold factor
  split_ifs with h
  · exact Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self S.e)
  · exact S.exp_register_one_apply_e _

private theorem factor_left_inner {c : Fin 3} (hc : c ≠ 0) (t : ℝ) (z : S.space) :
    ⟪S.e, S.factor c t z⟫_ℂ = ⟪S.e, z⟫_ℂ := by
  let : NormedAlgebra ℚ RegOp := .restrictScalars ℚ ℂ _
  unfold factor
  split_ifs with h
  · rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self S.e)]
  · rw [← adjoint_inner_left, ← star_eq_adjoint, star_exp, star_smul, S.selfAdjoint₁.star_eq,
      S.exp_register_one_apply_e]

private theorem returnAmplitude_append_projection {m : ℕ} (t : Fin m → ℝ)
    (l r : List (Interval m)) (i : Interval m) (hi : i.1 = 2) :
    S.returnAmplitude t (l ++ i :: r) = S.returnAmplitude t l * S.returnAmplitude t r := by
  simp only [returnAmplitude, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    mul_def, comp_apply, intervalFactor, factor, hi, ↓reduceIte,
    Submodule.starProjection_unit_singleton _ S.norm_e, map_smul, inner_smul_right]
  exact mul_comm _ _

private theorem intervalFactor_merge {m : ℕ} (t : Fin m → ℝ) (x y : Interval m)
    (hc : x.1 = y.1) (hp : x.1 ≠ 2) (hxy : x.2.2 = y.2.1) :
    S.intervalFactor t x * S.intervalFactor t y = S.intervalFactor t (x.1, x.2.1, y.2.2) := by
  simp only [intervalFactor, factor, ← hc, hp, ite_false, ← exp_add_time]
  have hh : t x.2.2 - t x.2.1 + (t y.2.2 - t y.2.1) = t y.2.2 - t x.2.1 := by
    rw [hxy]
    ring
  simpa only [Complex.ofReal_add] using
    congrArg (fun z : ℝ ↦ U[if x.1 = 0 then S.L₀ else S.L₁, z]) hh

private theorem alternating_return_bound {m d : ℕ} (t : Fin m → ℝ) (q : ℝ)
    (hq : ∀ i j, i ≠ j → ‖φ (t i - t j)‖ ≤ q) (hq₀ : 0 ≤ q) (hd : d ≤ n)
    (l : List (Interval m)) (hl : l.length ≤ d)
    (ht : ∀ x ∈ l, x.2.1 < x.2.2) (hnil : l ≠ [])
    (hfirst : (l.head hnil).1 = 0) (hlast : (l.getLast hnil).1 = 0)
    (hp : ∀ x ∈ l, x.1 ≠ 2) (hc : l.IsChain (fun x y ↦ x.1 ≠ y.1)) :
    ‖S.returnAmplitude t l‖ ≤ d * q := by
  have parity (i : ℕ) (hi : i < l.length) : l[i].1 = 0 ↔ Even i := by
    induction i with
    | zero => simpa [List.head_eq_getElem hnil] using hfirst
    | succ i ih =>
      have h := List.isChain_iff_getElem.mp hc i hi
      have hx := hp l[i] (List.getElem_mem (by omega))
      have hy := hp l[i + 1] (List.getElem_mem hi)
      have hs : l[i + 1].1 = 0 ↔ l[i].1 ≠ 0 := by
        have hxy : l[i].1.val ≠ l[i + 1].1.val := fun e ↦ h (Fin.ext e)
        simp only [← Fin.val_inj] at hx hy ⊢
        have := l[i].1.isLt
        have := l[i + 1].1.isLt
        omega
      exact hs.trans ((not_congr (ih (by omega))).trans (by
        rw [Nat.even_iff, Nat.even_iff]
        omega))
  have ho : Odd l.length := by
    have hh := (parity (l.length - 1) (by have := List.length_pos_iff.mpr hnil; omega)).mp
      (by simpa [List.getLast_eq_getElem hnil] using hlast)
    rw [Nat.even_iff] at hh
    rw [Nat.odd_iff]
    have : 0 < l.length := List.length_pos_iff.mpr hnil
    omega
  let τ (i : Fin l.length) := t l[i.val].2.2 - t l[i.val].2.1
  have hlprod :
      (l.map (S.intervalFactor t)).prod =
        (List.ofFn fun j : Fin l.length ↦
          U[if Even j.val then S.L₀ else S.L₁, τ j]).prod := by
    congr 1
    rw [← List.ofFn_getElem_eq_map]
    congr 1
    funext j
    simp [intervalFactor, factor, hp _ (List.getElem_mem j.isLt), parity j j.isLt, τ]
  unfold returnAmplitude
  rw [hlprod]
  calc
    _ ≤ ∑ j : Fin l.length, ‖φ (τ j)‖ := S.word_bound _ ho (hl.trans hd) τ
    _ ≤ ∑ _ : Fin l.length, q := by
      exact Finset.sum_le_sum fun i _ ↦ hq _ _ (ne_of_gt (ht _ (List.getElem_mem i.isLt)))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hq₀

private theorem return_bound_intervals {m d : ℕ} (t : Fin m → ℝ) (q : ℝ)
    (hq : ∀ i j, i ≠ j → ‖φ (t i - t j)‖ ≤ q) (hq₀ : 0 ≤ q) (hd : d ≤ n)
    (l : List (Interval m)) (hl : l.length ≤ d) (ht : ∀ x ∈ l, x.2.1 < x.2.2)
    (hlink : l.IsChain (fun x y ↦ x.2.2 = y.2.1))
    (hzero : ∃ x ∈ l, x.1 = 0) : ‖S.returnAmplitude t l‖ ≤ d * q := by
  classical
  generalize hk : l.length = k
  induction k using Nat.strong_induction_on generalizing l with
  | ind k ih =>
    have hnil : l ≠ [] := by rintro rfl; simp at hzero
    have recur (r : List (Interval m)) (hlen : r.length < l.length)
        (ht' : ∀ x ∈ r, x.2.1 < x.2.2) (hk' : r.IsChain fun x y ↦ x.2.2 = y.2.1)
        (hz : ∃ x ∈ r, x.1 = 0) : ‖S.returnAmplitude t r‖ ≤ d * q :=
      ih _ (hk ▸ hlen) r (hlen.le.trans hl) ht' hk' hz rfl
    by_cases hproj : ∃ x ∈ l, x.1 = 2
    · obtain ⟨i, hi, hip⟩ := hproj
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hi
      rw [S.returnAmplitude_append_projection t u v i hip, norm_mul]
      have hsplit : (∃ x ∈ u, x.1 = 0) ∨ ∃ x ∈ v, x.1 = 0 := by
        obtain ⟨x, hx, hx0⟩ := hzero
        rcases List.mem_append.mp hx with hx | hx
        · exact Or.inl ⟨x, hx, hx0⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp [hip] at hx0
          · exact Or.inr ⟨x, hx, hx0⟩
      rcases hsplit with hu | hv
      · exact (mul_le_of_le_one_right (norm_nonneg _) (S.returnAmplitude_le_one t v)).trans
          (recur u (by simp) (fun x hx ↦ ht x (List.mem_append_left _ hx)) hlink.left_of_append hu)
      · exact (mul_le_of_le_one_left (norm_nonneg _) (S.returnAmplitude_le_one t u)).trans
          (recur v (by simp; omega)
            (fun x hx ↦ ht x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
            hlink.right_of_append.tail hv)
    push Not at hproj
    by_cases hfirst : (l.head hnil).1 = 0
    swap
    · cases l with
      | nil => contradiction
      | cons i r =>
        have hi : i.1 ≠ 0 := hfirst
        rw [show S.returnAmplitude t (i :: r) = S.returnAmplitude t r by
          simp only [returnAmplitude, List.map_cons, List.prod_cons,
            mul_def, comp_apply, intervalFactor,
            S.factor_left_inner hi]]
        apply recur r (by simp) (fun x hx ↦ ht x (List.mem_cons_of_mem _ hx)) hlink.tail
        obtain ⟨x, hx, hx0⟩ := hzero
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (hi hx0).elim
        · exact ⟨x, hx, hx0⟩
    by_cases hlast : (l.getLast hnil).1 = 0
    swap
    · let i := l.getLast hnil
      have hsplit := List.dropLast_append_getLast hnil
      rw [← hsplit]
      rw [show S.returnAmplitude t (l.dropLast ++ [i]) = S.returnAmplitude t l.dropLast by
        simp only [returnAmplitude, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_singleton, mul_def, comp_apply, intervalFactor]
        rw [S.factor_apply_e (show i.1 ≠ 0 from hlast)]]
      have hn : 0 < l.length := List.length_pos_iff.mpr hnil
      apply recur l.dropLast (by simp [List.length_dropLast]; omega)
        (fun x hx ↦ ht x (List.dropLast_subset _ hx)) hlink.dropLast
      obtain ⟨x, hx, hx0⟩ := hzero
      rw [← hsplit] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨x, hx, hx0⟩
      · simp only [List.mem_singleton] at hx
        exact (hlast (hx ▸ hx0)).elim
    by_cases hc : l.IsChain (fun x y ↦ x.1 ≠ y.1)
    · exact S.alternating_return_bound t q hq hq₀ hd l hl ht hnil hfirst hlast hproj hc
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc
    push Not at hc
    obtain ⟨x, y, u, v, rfl, hxy⟩ := hc
    let i : Interval m := (x.1, x.2.1, y.2.2)
    have hsplit := List.isChain_append_cons_cons.mp hlink
    have hi : i.2.1 < i.2.2 := (ht x (by simp)).trans_le
      (hsplit.2.1 ▸ (ht y (by simp)).le)
    have hlink' : (u ++ i :: v).IsChain (fun x y ↦ x.2.2 = y.2.1) := by
      apply List.isChain_split.mpr
      refine ⟨?_, ?_⟩
      · simpa [List.isChain_append, i] using hsplit.1
      · simpa [List.isChain_cons, i] using hsplit.2.2
    have heq : S.returnAmplitude t (u ++ x :: y :: v) =
        S.returnAmplitude t (u ++ i :: v) := by
      simp only [returnAmplitude, List.map_append, List.map_cons, List.prod_append,
        List.prod_cons, ← mul_assoc, intervalFactor_merge S t x y hxy (hproj x (by simp))
          hsplit.2.1, i]
    rw [heq]
    refine recur _ (by simp) ?_ hlink' ?_
    · simpa only [List.mem_append, List.mem_cons] using
        (show ∀ z, z ∈ u ∨ z = i ∨ z ∈ v → z.2.1 < z.2.2 by
          rintro z (hz | rfl | hz)
          · exact ht z (by simp [hz])
          · exact hi
          · exact ht z (by simp [hz]))
    · obtain ⟨z, hz, hz0⟩ := hzero
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with hz | rfl | rfl | hz
      · exact ⟨z, by simp [hz], hz0⟩
      · exact ⟨i, by simp, hz0⟩
      · exact ⟨i, by simp, hxy.trans hz0⟩
      · exact ⟨z, by simp [hz], hz0⟩

/-- The register coefficient of any ordered choice of propagators and line projections is one
if all factors fix the register vector. If a colour-zero factor occurs, the coefficient is
bounded by the length times the uniform phase bound. `module: protected-band.words` -/
theorem norm_return_coefficient_sub_le {d : ℕ} (hd : d ≤ n)
    (t : Fin (d + 1) → ℝ) (q : ℝ) (hq : ∀ i j, i ≠ j → ‖φ (t i - t j)‖ ≤ q)
    (c : Fin d → Fin 3) :
    ‖⟪S.e, (List.ofFn fun j ↦
      if c j = 2 then p else
        U[if c j = 0 then S.L₀ else S.L₁, t j.succ - t j.castSucc]).prod S.e⟫_ℂ -
      (if ∃ j, c j = 0 then 0 else 1)‖ ≤ d * q := by
  classical
  let l := List.ofFn fun j : Fin d ↦ (c j, j.castSucc, j.succ)
  have hform : S.returnAmplitude t l = ⟪S.e, (List.ofFn fun j ↦
      if c j = 2 then p else U[if c j = 0 then S.L₀ else S.L₁,
        t j.succ - t j.castSucc]).prod S.e⟫_ℂ := by
    have hh : S.intervalFactor t ∘ (fun j : Fin d ↦ (c j, j.castSucc, j.succ)) =
        (fun j ↦ if c j = 2 then p else
          U[if c j = 0 then S.L₀ else S.L₁, t j.succ - t j.castSucc]) := by
      funext j
      simp only [Function.comp_apply, intervalFactor, factor, Complex.ofReal_sub]
    rw [returnAmplitude]
    dsimp only [l]
    rw [List.map_ofFn, hh]
  rw [← hform]
  by_cases hc : ∃ j, c j = 0
  · rw [ite_eq_left hc, sub_zero]
    have hq₀ : 0 ≤ q := by
      obtain ⟨j, _⟩ := hc
      exact (norm_nonneg _).trans (hq j.succ j.castSucc (by simp [Fin.ne_iff_vne]))
    apply S.return_bound_intervals t q hq hq₀ hd l (by simp [l])
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact Fin.castSucc_lt_succ
    · rw [List.isChain_ofFn]
      intros
      rfl
    · obtain ⟨j, hj⟩ := hc
      exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩
  · rw [ite_eq_right hc]
    have he : S.returnAmplitude t l = 1 := by
      have hp : ∀ x ∈ l, x.1 ≠ 0 := by
        intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact fun h ↦ hc ⟨j, h⟩
      have hfix (r : List (Interval (d + 1))) (hr : ∀ x ∈ r, x.1 ≠ 0) :
          (r.map (S.intervalFactor t)).prod S.e = S.e := by
        induction r with
        | nil => simp
        | cons i r ih =>
          simp only [List.map_cons, List.prod_cons, mul_def,
            comp_apply, ih (by grind), intervalFactor]
          exact S.factor_apply_e (hr i (by simp)) _
      rw [returnAmplitude, hfix l hp, inner_self_eq_norm_sq_to_K, S.norm_e]
      simp
    rw [he, sub_self, norm_zero]
    cases d with
    | zero => simp
    | succ d =>
      have hq₀ := (norm_nonneg _).trans (hq (0 : Fin (d + 2)) 1 (by simp))
      positivity

end CftAnyons.ReturnRegister
