/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BankLayout
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum

/-! # Bijection, offsets and filled pairs of the bank layout -/

@[expose] public section

namespace CftAnyons

private theorem bankCoarseCell_strictMono {a b : ℕ} (hab : a < b) :
    StrictMono (bankCoarseCell a b) := by
  intro i j hij
  have hD : (0 : ℚ) ≤ b - a := sub_nonneg.mpr (by exact_mod_cast hab.le)
  have hc : (i : ℚ) ≤ j := by exact_mod_cast hij.le
  unfold bankCoarseCell
  have := Int.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc hD) (show (0 : ℚ) ≤ a by positivity))
  omega

private theorem bankDetailCell_strictMono {a b : ℕ} (hab : a < b) :
    StrictMono (bankDetailCell a b) := by
  intro i j hij
  have hD : (0 : ℚ) ≤ b - a := sub_nonneg.mpr (by exact_mod_cast hab.le)
  have hc : (i : ℚ) ≤ j := by exact_mod_cast hij.le
  unfold bankDetailCell
  have := Int.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (show (0 : ℚ) ≤ a by positivity)) hD)
  omega

private theorem bankCoarseCell_ne_detailCell {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (i l : ℤ) : bankCoarseCell a b i ≠ bankDetailCell a b l := by
  intro h
  let k := bankDetailCell a b l
  obtain ⟨hc₀, hc₁⟩ := bankCoarseCell_offset (b := b) ha i
  obtain ⟨hd₀, hd₁⟩ := bankDetailCell_offset (a := a) hab l
  rw [h] at hc₀ hc₁
  have ha' : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  have hb' : (0 : ℚ) < b := ha'.trans hab'
  have hD := sub_pos.mpr hab'
  have hc₀' : (b : ℚ) * i ≤ k * a := (div_le_iff₀ ha').mp (by linarith only [hc₀])
  have hc₁' : ((k : ℚ) - 1) * a < b * i := (lt_div_iff₀ ha').mp (by linarith only [hc₁])
  have hd₀' : (b : ℚ) * l < k * (b - a) := (div_lt_iff₀ hD).mp (by linarith only [hd₀])
  have hd₁' : ((k : ℚ) - 1) * (b - a) ≤ b * l :=
    (le_div_iff₀ hD).mp (by linarith only [hd₁])
  have hlo : (k : ℚ) - 1 < i + l :=
    (mul_lt_mul_iff_right₀ hb').mp (by linarith only [hc₁', hd₁'])
  have hhi : (i : ℚ) + l < k :=
    (mul_lt_mul_iff_right₀ hb').mp (by linarith only [hc₀', hd₀'])
  have hlo' : k - 1 < i + l := by exact_mod_cast hlo
  have hhi' : i + l < k := by exact_mod_cast hhi
  omega

private theorem bankCoarseSite_strictMono {a b : ℕ} (hab : a < b) :
    StrictMono (bankCoarseSite a b) := by
  intro x y hxy
  unfold bankCoarseSite
  obtain he | hl : x / 4 = y / 4 ∨ x / 4 < y / 4 := by omega
  · rw [he]
    omega
  · have := bankCoarseCell_strictMono hab hl
    omega

private theorem bankDetailSite_strictMono {a b : ℕ} (hab : a < b) (δ : Fin 2) :
    StrictMono (bankDetailSite a b δ) := by
  intro x y hxy
  unfold bankDetailSite
  obtain he | hl : x / 2 = y / 2 ∨ x / 2 < y / 2 := by omega
  · rw [he]
    omega
  · have := bankDetailCell_strictMono hab hl
    omega

private theorem bankCoarseSite_ne_detailSite {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (δ : Fin 2) (x u : ℤ) : bankCoarseSite a b x ≠ bankDetailSite a b δ u := by
  intro h
  have := δ.isLt
  unfold bankCoarseSite bankDetailSite at h
  exact bankCoarseCell_ne_detailCell ha hab (x / 4) (u / 2) (by omega)

private theorem bankFilledSite_ne_vacantSite (a b : ℕ) (u v : ℤ) :
    bankDetailSite a b 0 u ≠ bankDetailSite a b 1 v := by
  simp only [bankDetailSite, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero,
    mul_one, add_zero]
  omega

/-- The layout is a bijection from the three streams of one period onto the fine sites.
`module: bank-layout.bijection` -/
theorem bankLayout_bijective (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    Function.Bijective (bankLayout a b ha hab) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  intro x y h
  have hval := congrArg (fun z : Fin (4 * b) ↦ ((z : ℕ) : ℤ)) h
  rcases x with (x | x | x) <;> rcases y with (y | y | y) <;>
    simp only [bankLayout_inl, bankLayout_inr_inl, bankLayout_inr_inr] at hval
  all_goals first
    | have := (bankCoarseSite_strictMono hab).injective hval
      congr
      exact Fin.ext (by exact_mod_cast this)
    | have := (bankDetailSite_strictMono hab _).injective hval
      congr
      exact Fin.ext (by exact_mod_cast this)
    | exact (bankCoarseSite_ne_detailSite ha hab _ _ _ hval).elim
    | exact (bankCoarseSite_ne_detailSite ha hab _ _ _ hval.symm).elim
    | exact (bankFilledSite_ne_vacantSite a b _ _ hval).elim
    | exact (bankFilledSite_ne_vacantSite a b _ _ hval.symm).elim

private theorem coarse_offset {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) {C : ℚ}
    (hC : b / (a : ℚ) ≤ C) (x : ℤ) :
    let e := (bankCoarseSite a b x : ℚ) - (4 * b : ℚ) * x / (4 * a);
    -3 * (C - 1) ≤ e ∧ e < 4 ∧ |e| ≤ 4 * C := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  have hR : 1 < b / (a : ℚ) := (lt_div_iff₀ ha').mpr (by simpa using hab')
  have hx : (x : ℚ) = 4 * ((x / 4 : ℤ) : ℚ) + ((x % 4 : ℤ) : ℚ) := by
    exact_mod_cast (show x = 4 * (x / 4) + x % 4 by omega)
  have hr₀ : (0 : ℚ) ≤ ((x % 4 : ℤ) : ℚ) := by exact_mod_cast (show 0 ≤ x % 4 by omega)
  have hr₁ : ((x % 4 : ℤ) : ℚ) ≤ 3 := by exact_mod_cast (show x % 4 ≤ 3 by omega)
  obtain ⟨hc₀, hc₁⟩ := bankCoarseCell_offset (b := b) ha (x / 4)
  have he : (bankCoarseSite a b x : ℚ) - (4 * b : ℚ) * x / (4 * a) =
      4 * ((bankCoarseCell a b (x / 4) : ℚ) - b * ((x / 4 : ℤ) : ℚ) / a) +
        ((x % 4 : ℤ) : ℚ) * (1 - b / a) := by
    push_cast [bankCoarseSite]
    rw [hx]
    ring
  have hlow := mul_le_mul hr₁ (show b / (a : ℚ) - 1 ≤ C - 1 by linarith)
    (by linarith only [hR]) (show (0 : ℚ) ≤ 3 by norm_num)
  have hhigh := mul_nonpos_of_nonneg_of_nonpos hr₀ (show 1 - b / (a : ℚ) ≤ 0 by linarith)
  dsimp only
  rw [he]
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

private theorem detail_offset {a b : ℕ} (hab : a < b) {δ : ℚ} (hδ : 0 < δ)
    (hR : 1 + δ ≤ b / (a : ℚ)) (ha : 1 ≤ a) (ε : Fin 2) (u : ℤ) :
    |(bankDetailSite a b ε u : ℚ) - (4 * b : ℚ) * u / (2 * (b - a))| ≤
      6 + 2 * (1 + δ) / δ := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  have hD := sub_pos.mpr hab'
  have hS : 1 < b / ((b : ℚ) - a) := (lt_div_iff₀ hD).mpr (by linarith)
  have hbound : b / ((b : ℚ) - a) ≤ (1 + δ) / δ := by
    rw [div_le_div_iff₀ hD hδ]
    have := (le_div_iff₀ ha').mp hR
    linarith
  have hu : (u : ℚ) = 2 * ((u / 2 : ℤ) : ℚ) + ((u % 2 : ℤ) : ℚ) := by
    exact_mod_cast (show u = 2 * (u / 2) + u % 2 by omega)
  have hr₀ : (0 : ℚ) ≤ ((u % 2 : ℤ) : ℚ) := by exact_mod_cast (show 0 ≤ u % 2 by omega)
  have hr₁ : ((u % 2 : ℤ) : ℚ) ≤ 1 := by exact_mod_cast (show u % 2 ≤ 1 by omega)
  have hε₀ : (0 : ℚ) ≤ (ε : ℕ) := by positivity
  have hε₁ : ((ε : ℕ) : ℚ) ≤ 1 := by exact_mod_cast (show (ε : ℕ) ≤ 1 by omega)
  obtain ⟨hd₀, hd₁⟩ := bankDetailCell_offset (a := a) hab (u / 2)
  have he : (bankDetailSite a b ε u : ℚ) - (4 * b : ℚ) * u / (2 * (b - a)) =
      4 * ((bankDetailCell a b (u / 2) : ℚ) - b * ((u / 2 : ℤ) : ℚ) / (b - a)) +
        2 * ((ε : ℕ) : ℚ) + ((u % 2 : ℤ) : ℚ) * (1 - 2 * (b / (b - a))) := by
    push_cast [bankDetailSite]
    rw [hu]
    field_simp [hD.ne']; ring
  have hr := show 0 ≤ 2 * (b / ((b : ℚ) - a)) - 1 by linarith
  have hlow := mul_le_mul_of_nonneg_right hr₁ hr
  have hhigh := mul_nonpos_of_nonneg_of_nonpos hr₀
    (show 1 - 2 * (b / ((b : ℚ) - a)) ≤ 0 by linarith)
  rw [he, abs_le, mul_div_assoc]
  have hδ' : 0 ≤ (1 + δ) / δ := by positivity
  simp only [one_mul] at hlow
  constructor <;> linarith only [hd₀, hd₁, hε₀, hε₁, hlow, hhigh, hbound, hδ']

/-- Cell and integer-slot offsets of the layout. Cell bounds hold on the entire integer line.
`module: bank-layout.offsets` -/
theorem bankLayout_offsets (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    (∀ i : ℤ, 0 ≤ (bankCoarseCell a b i : ℚ) - b * i / a ∧
      (bankCoarseCell a b i : ℚ) - b * i / a < 1) ∧
    (∀ l : ℤ, 0 < (bankDetailCell a b l : ℚ) - b * l / ((b : ℚ) - a) ∧
      (bankDetailCell a b l : ℚ) - b * l / ((b : ℚ) - a) ≤ 1) ∧
    (∀ C : ℚ, b / (a : ℚ) ≤ C → ∀ x : ℤ,
      let e := (bankCoarseSite a b x : ℚ) - (4 * b : ℚ) * x / (4 * a);
      -3 * (C - 1) ≤ e ∧ e < 4 ∧ |e| ≤ 4 * C) ∧
    (∀ δ : ℚ, 0 < δ → 1 + δ ≤ b / (a : ℚ) → ∀ (ε : Fin 2) (u : ℤ),
      |(bankDetailSite a b ε u : ℚ) - (4 * b : ℚ) * u / (2 * (b - a))| ≤
        6 + 2 * (1 + δ) / δ) :=
  ⟨bankCoarseCell_offset ha, bankDetailCell_offset hab, fun _ ↦ coarse_offset ha hab,
    fun _ hδ hR ↦ detail_offset hab hδ hR ha⟩

/-- The filled pairs occupy adjacent sites, and the filled site map is strictly increasing.
`module: bank-layout.adjacent_pairs` -/
theorem bankLayout_filled_adjacent (a b : ℕ) (hab : a < b) :
    (∀ l : ℤ, bankDetailSite a b 0 (2 * l) = 4 * bankDetailCell a b l ∧
      bankDetailSite a b 0 (2 * l + 1) = 4 * bankDetailCell a b l + 1 ∧
      bankDetailSite a b 0 (2 * l + 1) = bankDetailSite a b 0 (2 * l) + 1) ∧
    StrictMono (bankDetailSite a b 0) := by
  refine ⟨?_, bankDetailSite_strictMono hab 0⟩
  intro l
  have h₀ : 2 * l / 2 = l := by omega
  have h₁ : (2 * l + 1) / 2 = l := by omega
  simp only [bankDetailSite, h₀, h₁, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
  have he : 2 * l % 2 = 0 := by omega
  have ho : (2 * l + 1) % 2 = 1 := by omega
  simp [he, ho]

end CftAnyons
