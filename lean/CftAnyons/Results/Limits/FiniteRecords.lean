/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.AlternatingRegister
public import CftAnyons.Results.Limits.ProtectedBand
public import CftAnyons.Results.Limits.SpreadingPhase

/-! # Alternating registers in the large-length limit -/

@[expose] public section

open Filter ContinuousLinearMap TensorProduct NormedSpace
open scoped TensorProduct Topology

namespace CftAnyons

private theorem le_exp_eighth (l : ℕ) (hl : 32 ≤ l) : (l : ℝ) ≤ Real.exp (l / 8) := by
  induction l, hl using Nat.le_induction with
  | base =>
    have h := Real.sum_le_exp_of_nonneg (x := 4) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h ⊢
    linarith
  | succ l hl ih =>
    have hl' : (32 : ℝ) ≤ l := by exact_mod_cast hl
    rw [Nat.cast_succ, add_div, Real.exp_add]
    calc
      (l : ℝ) + 1 ≤ l * (1 / 8 + 1) := by linarith
      _ ≤ Real.exp (l / 8) * Real.exp (1 / 8) :=
        mul_le_mul ih (Real.add_one_le_exp _) (by norm_num) (Real.exp_pos _).le

private theorem exists_returnRegister_with_bounds (l : ℕ) (hl : 32 ≤ l) :
    ∃ φ : ℝ → ℂ,
      (∃ S : ReturnRegister ((l : ℝ) ^ 4) (Real.exp l) φ l,
        (Module.finrank ℂ S.space : ℝ) ≤ Real.exp (3 * (l : ℝ) ^ 2)) ∧
      (∀ ε t : ℝ, 0 < ε → ε ≤ |t| → ‖φ t‖ ≤ (|t| + 4 / ε) / (l : ℝ)) ∧
      (∀ t : ℝ, |(φ t).im| ≤ (|t| + 6) / (l : ℝ)) := by
  let a := (l : ℝ) ^ 4
  let b := Real.exp l
  let d := ⌈Real.exp (2 * (l : ℝ))⌉₊
  have hl' : (32 : ℝ) ≤ l := by exact_mod_cast hl
  have hlpos : (0 : ℝ) < l := by linarith
  have ha : 0 < a := pow_pos hlpos 4
  have ha₁ : 1 ≤ a := one_le_pow₀ (by linarith)
  have ha_exp : a ≤ Real.exp ((l : ℝ) / 2) := by
    calc
      a ≤ Real.exp ((l : ℝ) / 8) ^ 4 :=
        pow_le_pow_left₀ hlpos.le (le_exp_eighth l hl) 4
      _ = Real.exp ((l : ℝ) / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hab : a < b := ha_exp.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hlog : (l : ℝ) / 2 ≤ Real.log (b / a) := by
    have h := (Real.log_le_iff_le_exp ha).mpr ha_exp
    rw [Real.log_div (Real.exp_pos _).ne' ha.ne', Real.log_exp]
    linarith
  have hb₁ : 1 ≤ b := Real.one_le_exp hlpos.le
  have hb_sq : b ^ 2 = Real.exp (2 * (l : ℝ)) := by
    rw [← Real.exp_nat_mul]
    norm_num [b]
  have hdlo : b ^ 2 ≤ (d : ℝ) := hb_sq ▸ Nat.le_ceil _
  have hdhi : (d : ℝ) ≤ 2 * b ^ 2 := by
    have h : (d : ℝ) ≤ b ^ 2 + 1 := by
      rw [hb_sq]
      exact (Nat.ceil_lt_add_one (Real.exp_pos (2 * (l : ℝ))).le).le
    have hb₂ : 1 ≤ b ^ 2 := one_le_pow₀ hb₁
    linarith
  have hdpos : (0 : ℝ) < d := (pow_pos (Real.exp_pos _) 2).trans_le hdlo
  have hd : 1 ≤ d := by exact_mod_cast hdpos
  obtain ⟨lam, w, hlam, hw, hsum, hnorm, him⟩ := exists_spreading_phase a b ha hab d hd
  let φ (t : ℝ) := ∑ r, (w r : ℂ) * Complex.exp (Complex.I * t * lam r)
  have hmesh (t : ℝ) : |t| * (b - a) / (d : ℝ) ≤ |t| / (l : ℝ) := by
    have hlb : (l : ℝ) ≤ b := (by linarith : (l : ℝ) ≤ l + 1).trans (Real.add_one_le_exp _)
    have hba : b - a ≤ b := sub_le_self _ ha.le
    have h : (b - a) / (d : ℝ) ≤ 1 / (l : ℝ) := by
      apply (div_le_div_iff₀ hdpos hlpos).2
      rw [one_mul]
      exact (mul_le_mul hba hlb hlpos.le (Real.exp_pos _).le).trans
        (by simpa only [pow_two] using hdlo)
    calc
      _ = |t| * ((b - a) / (d : ℝ)) := mul_div_assoc ..
      _ ≤ |t| * (1 / (l : ℝ)) := mul_le_mul_of_nonneg_left h (abs_nonneg t)
      _ = _ := by rw [← mul_div_assoc, mul_one]
  refine ⟨φ, ?_, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := ReturnRegister.exists_of_weights a b ha hab.le d lam w hlam
      (fun r ↦ (hw r).le) hsum l (by omega)
    refine ⟨S, ?_⟩
    have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hd_exp : (d : ℝ) ≤ Real.exp (1 + 2 * (l : ℝ)) := by
      rw [Real.exp_add, ← hb_sq]
      exact hdhi.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg b))
    calc
      (Module.finrank ℂ S.space : ℝ) ≤ ((l : ℝ) + 1) * (d : ℝ) ^ l := by exact_mod_cast hS
      _ ≤ Real.exp l * Real.exp (1 + 2 * (l : ℝ)) ^ l :=
        mul_le_mul (Real.add_one_le_exp _) (pow_le_pow_left₀ hdpos.le hd_exp _) (by positivity)
          (Real.exp_pos _).le
      _ = Real.exp ((l : ℝ) + l * (1 + 2 * (l : ℝ))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp (3 * (l : ℝ) ^ 2) := Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg hlpos.le (show 0 ≤ (l : ℝ) - 2 by linarith)])
  · intro ε t hε ht
    have ht₀ : t ≠ 0 := abs_pos.mp (hε.trans_le ht)
    have hdenom : ε * ((l : ℝ) / 2) ≤ a * |t| * Real.log (b / a) :=
      mul_le_mul (le_trans ht (by simpa using
        mul_le_mul_of_nonneg_right ha₁ (abs_nonneg t))) hlog (by positivity) (by positivity)
    have herr := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num)
      (mul_pos hε (by positivity)) hdenom
    calc
      ‖φ t‖ ≤ |t| * (b - a) / (d : ℝ) + 2 / (a * |t| * Real.log (b / a)) := hnorm t ht₀
      _ ≤ |t| / (l : ℝ) + 2 / (ε * ((l : ℝ) / 2)) := add_le_add (hmesh t) herr
      _ = _ := by field_simp; ring
  · intro t
    have herr := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 3 by norm_num)
      (half_pos hlpos) hlog
    calc
      |(φ t).im| ≤ |t| * (b - a) / (d : ℝ) + 3 / Real.log (b / a) := him t
      _ ≤ |t| / (l : ℝ) + 3 / ((l : ℝ) / 2) := add_le_add (hmesh t) herr
      _ = _ := by field_simp; ring

private theorem div_natCast_le_of_ceil_le {l : ℕ} (hl : 0 < l) {x δ : ℝ}
    (hδ : 0 < δ) (hx : ⌈x / δ⌉₊ ≤ l) : x / (l : ℝ) ≤ δ := by
  exact (div_le_iff₀ (Nat.cast_pos.mpr hl)).2 (by
    simpa only [mul_comm] using (div_le_iff₀ hδ).1 (Nat.ceil_le.mp hx))

/-- A sequence of finite registers with exponential dimension bounds and uniform phase decay.
`module: finite-records.registers` -/
theorem exists_returnRegister_seq :
    ∃ (C : ℝ) (l₀ : ℕ) (φ : ℕ → ℝ → ℂ),
      (∀ l ≥ l₀, ∃ S : ReturnRegister ((l : ℝ) ^ 4) (Real.exp l) (φ l) l,
        (Module.finrank ℂ S.space : ℝ) ≤ Real.exp (C * (l : ℝ) ^ 2)) ∧
      (∀ ε T : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ l₁ : ℕ, ∀ l ≥ l₁, ∀ t : ℝ,
        ε ≤ |t| → |t| ≤ T → ‖φ l t‖ ≤ δ) ∧
      (∀ T δ : ℝ, 0 < δ → ∃ l₁ : ℕ, ∀ l ≥ l₁, ∀ t : ℝ, |t| ≤ T → |(φ l t).im| ≤ δ) := by
  classical
  choose phase hreg hnorm him using exists_returnRegister_with_bounds
  let φ (l : ℕ) : ℝ → ℂ := if h : 32 ≤ l then phase l h else 0
  have hφ (l : ℕ) (hl : 32 ≤ l) : φ l = phase l hl := dite_eq_left hl
  refine ⟨3, 32, φ, ?_, ?_, ?_⟩
  · intro l hl
    rw [hφ l hl]
    exact hreg l hl
  · intro ε T hε δ hδ
    refine ⟨max 32 ⌈(max T 0 + 4 / ε) / δ⌉₊, ?_⟩
    intro l hl t htε htT
    have h := (max_le_iff.mp hl).1
    rw [hφ l h]
    calc
      _ ≤ (|t| + 4 / ε) / (l : ℝ) := hnorm l h ε t hε htε
      _ ≤ (max T 0 + 4 / ε) / (l : ℝ) := by gcongr; exact htT.trans (le_max_left _ _)
      _ ≤ δ := div_natCast_le_of_ceil_le (by omega) hδ (max_le_iff.mp hl).2
  · intro T δ hδ
    refine ⟨max 32 ⌈(max T 0 + 6) / δ⌉₊, ?_⟩
    intro l hl t htT
    have h := (max_le_iff.mp hl).1
    rw [hφ l h]
    calc
      _ ≤ (|t| + 6) / (l : ℝ) := him l h t
      _ ≤ (max T 0 + 6) / (l : ℝ) := by gcongr; exact htT.trans (le_max_left _ _)
      _ ≤ δ := div_natCast_le_of_ceil_le (by omega) hδ (max_le_iff.mp hl).2

universe u

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

local notation "U[" K "," t "]" => exp ((Complex.I * (↑(t : ℝ) : ℂ)) • K)

-- Keep the named hypotheses of the protected-band theorem in the quantified statement.
set_option linter.unusedVariables false in
/-- The compressed word converges uniformly to the band word for fixed word length and
pairwise time gaps in the specified window. `module: finite-records.words` -/
theorem eventually_norm_compression_word_sub_le
    (φ : ℕ → ℝ → ℂ)
    (hφ : ∀ ε T : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ l₁ : ℕ, ∀ l ≥ l₁, ∀ t : ℝ,
      ε ≤ |t| → |t| ≤ T → ‖φ l t‖ ≤ δ)
    (m : ℕ) (hm : 1 ≤ m) (ε T : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ l₁ : ℕ, ∀ l ≥ l₁, ∀ (a b : ℝ) (S : ReturnRegister a b (φ l) l)
      (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (P D : E →L[ℂ] E) (hP : IsStarProjection P) (hD : 0 ≤ D) (hPD : P * D * P = D)
      (A : Fin m → (E →L[ℂ] E)) (hA : ∀ j, ‖A j‖ ≤ 1) (t : Fin m → ℝ),
      (∀ i j, i ≠ j → ε ≤ |t i - t j| ∧ |t i - t j| ≤ T) →
      let K := S.hamiltonian P D
      let V := (TensorProduct.mkL ℂ E S.space).flip S.e
      let P₁ := mapL P (1 : S.space →L[ℂ] S.space)
      ‖(V.adjoint ∘L P₁ ∘L
        (List.ofFn fun j ↦ U[K, t j] * mapL (A j) (1 : S.space →L[ℂ] S.space) *
          U[K, -t j]).prod ∘L P₁ ∘L V) -
        P * (List.ofFn fun j ↦ U[D, t j] * (P * A j * P) * U[D, -t j]).prod * P‖ ≤ δ := by
  let c : ℝ := 6 ^ (m - 1) * (max (m - 1) 1 : ℕ)
  have hc : 0 < c := by
    have h : 0 < max (m - 1) 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    exact mul_pos (by positivity) (Nat.cast_pos.mpr h)
  let q := δ / c
  obtain ⟨k, hk⟩ := hφ ε T hε q (div_pos hδ hc)
  refine ⟨max k (m - 1), ?_⟩
  intro l hl a b S E _ _ _ P D hP hD hPD A hA t hgap
  have hlen : m ≤ l + 1 := by have := (max_le_iff.mp hl).2; omega
  have hq : ∀ i j, i ≠ j → ‖φ l (t i - t j)‖ ≤ q := fun i j hij ↦
    hk l (le_max_left _ _ |>.trans hl) (t i - t j) (hgap i j hij).1 (hgap i j hij).2
  refine (S.norm_compression_word_sub_le P D hP hD hPD hm hlen A hA t q hq).trans ?_
  calc
    _ ≤ c * q := by
      have h : ((m - 1 : ℕ) : ℝ) ≤ (max (m - 1) 1 : ℕ) := by exact_mod_cast le_max_left _ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
        (div_pos hδ hc).le
    _ = δ := mul_div_cancel₀ _ hc.ne'

private theorem eventually_dimension_heat_le (C β : ℝ) (hβ : 0 < β) (N : ℕ → ℕ)
    (hN : Tendsto (fun l ↦ Real.log (N l) / (l : ℝ) ^ 4) atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ l₁ : ℕ, ∀ l ≥ l₁,
      (N l : ℝ) * Real.exp (C * (l : ℝ) ^ 2) * Real.exp (-β * (l : ℝ) ^ 4) ≤ δ := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.1 hN).2 (β / 4) (by positivity))
  refine ⟨max k (max 1 (max ⌈4 * max C 0 / β⌉₊ ⌈2 / (β * δ)⌉₊)), ?_⟩
  intro l hl
  simp only [max_le_iff] at hl
  obtain ⟨hlk, hl₁, hlC, hlδ⟩ := hl
  have hl₁' : (1 : ℝ) ≤ l := by exact_mod_cast hl₁
  have hlpos : (0 : ℝ) < l := zero_lt_one.trans_le hl₁'
  have hNexp : (N l : ℝ) ≤ Real.exp (β * (l : ℝ) ^ 4 / 4) := by
    apply Real.le_exp_of_log_le
    have h := (div_lt_iff₀ (pow_pos hlpos 4)).1 (hk l hlk)
    linarith
  have hCexp : C * (l : ℝ) ^ 2 ≤ β * (l : ℝ) ^ 4 / 4 := by
    have h : 4 * max C 0 / β ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlC)
    have hmul := (div_le_iff₀ hβ).1 h
    have hpow := mul_le_mul_of_nonneg_left (le_self_pow₀ hl₁' (by decide : 2 ≠ 0)) hβ.le
    have hC : C ≤ β * (l : ℝ) ^ 2 / 4 := by linarith [le_max_left C 0]
    calc
      _ ≤ (β * (l : ℝ) ^ 2 / 4) * (l : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = _ := by ring
  have hdecay : Real.exp (-(β * (l : ℝ) ^ 4 / 2)) ≤ δ := by
    have h : 2 / (β * δ) ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlδ)
    have hmul := (div_le_iff₀ (mul_pos hβ hδ)).1 (h.trans
      (le_self_pow₀ hl₁' (by decide : 4 ≠ 0)))
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hδ, ← one_div]
    refine ((div_le_iff₀ hδ).2 ?_).trans (Real.add_one_le_exp _)
    linarith
  calc
    _ ≤ Real.exp (β * (l : ℝ) ^ 4 / 4) * Real.exp (β * (l : ℝ) ^ 4 / 4) *
        Real.exp (-β * (l : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hNexp (Real.exp_le_exp.mpr hCexp) (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = Real.exp (-(β * (l : ℝ) ^ 4 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ δ := hdecay

-- Keep the named hypotheses of the protected-band theorem in the quantified statement.
set_option linter.unusedVariables false in
/-- The complementary heat trace tends uniformly to zero under the stated dimension bounds.
`module: finite-records.heat` -/
theorem eventually_heat_trace_compl_le
    (C β : ℝ) (hβ : 0 < β) (N : ℕ → ℕ)
    (hN : Tendsto (fun l ↦ Real.log (N l) / (l : ℝ) ^ 4) atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ l₁ : ℕ, ∀ l ≥ l₁, ∀ (b : ℝ) (φ : ℝ → ℂ) (n : ℕ)
      (S : ReturnRegister ((l : ℝ) ^ 4) b φ n),
      (Module.finrank ℂ S.space : ℝ) ≤ Real.exp (C * (l : ℝ) ^ 2) →
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        (P D : E →L[ℂ] E) (hP : IsStarProjection P) (hD : 0 ≤ D) (hPD : P * D * P = D),
      Module.finrank ℂ E = N l →
      let K := S.hamiltonian P D
      let V := (TensorProduct.mkL ℂ E S.space).flip S.e
      let R : (E ⊗[ℂ] S.space) →L[ℂ] (E ⊗[ℂ] S.space) := 1 - (V ∘L P ∘L V.adjoint)
      (LinearMap.trace ℂ (E ⊗[ℂ] S.space) (↑(R * exp (SMul.smul (-β) K)))).re ≤ δ := by
  obtain ⟨l₁, hbound⟩ := eventually_dimension_heat_le C β hβ N hN δ hδ
  refine ⟨l₁, ?_⟩
  intro l hl b φ n S hS E _ _ _ P D hP hD hPD hdim
  refine ((S.hamiltonian_band P D hP hD hPD).2.2.2 β hβ.le).trans ?_
  rw [hdim]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
    (Real.exp_pos _).le).trans (hbound l hl)

end CftAnyons
