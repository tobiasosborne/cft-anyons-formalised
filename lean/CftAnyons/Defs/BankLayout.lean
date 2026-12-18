/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith

/-! # The merged layout of the bank's three slot streams -/

@[expose] public section

namespace CftAnyons

/-- The coarse cell with index `i` in the bank layout. `db: bank-layout` -/
def bankCoarseCell (a b : ℕ) (i : ℤ) : ℤ :=
  i + ⌈((b : ℚ) - a) * i / a⌉

/-- The detail cell with index `l` in the bank layout. `db: bank-layout` -/
def bankDetailCell (a b : ℕ) (l : ℤ) : ℤ :=
  l + ⌊(a : ℚ) * l / ((b : ℚ) - a)⌋ + 1

/-- The site of a coarse slot on the integer line. `db: bank-layout` -/
def bankCoarseSite (a b : ℕ) (x : ℤ) : ℤ :=
  4 * bankCoarseCell a b (x / 4) + x % 4

/-- The site of a detail slot on the integer line. Ring zero is filled and ring one vacant.
`db: bank-layout` -/
def bankDetailSite (a b : ℕ) (δ : Fin 2) (u : ℤ) : ℤ :=
  4 * bankDetailCell a b (u / 2) + 2 * (δ : ℕ) + u % 2

/-- Coarse cell offsets on the integer line. `db: bank-layout` -/
theorem bankCoarseCell_offset {a b : ℕ} (ha : 1 ≤ a) (i : ℤ) :
    0 ≤ (bankCoarseCell a b i : ℚ) - b * i / a ∧
      (bankCoarseCell a b i : ℚ) - b * i / a < 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  simp only [bankCoarseCell, Int.cast_add]
  have h : (b : ℚ) * i / a = i + (b - a) * i / a := by
    field_simp
    ring
  rw [h]
  constructor
  · have := Int.le_ceil (((b : ℚ) - a) * i / a)
    linarith
  · have := Int.ceil_lt_add_one (((b : ℚ) - a) * i / a)
    linarith

/-- Detail cell offsets on the integer line. `db: bank-layout` -/
theorem bankDetailCell_offset {a b : ℕ} (hab : a < b) (l : ℤ) :
    0 < (bankDetailCell a b l : ℚ) - b * l / ((b : ℚ) - a) ∧
      (bankDetailCell a b l : ℚ) - b * l / ((b : ℚ) - a) ≤ 1 := by
  have hD : (b : ℚ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  simp only [bankDetailCell, Int.cast_add, Int.cast_one]
  have h : (b : ℚ) * l / (b - a) = l + a * l / (b - a) := by
    field_simp
    ring
  rw [h]
  constructor
  · have := Int.lt_floor_add_one ((a : ℚ) * l / (b - a))
    linarith
  · have := Int.floor_le ((a : ℚ) * l / (b - a))
    linarith

/-- Translating a coarse slot by whole periods translates its site by the same number of fine
periods. `db: bank-layout` -/
theorem bankCoarseSite_add_period {a b : ℕ} (ha : 1 ≤ a) (x m : ℤ) :
    bankCoarseSite a b (x + 4 * a * m) = bankCoarseSite a b x + 4 * b * m := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  unfold bankCoarseSite
  rw [show (4 : ℤ) * a * m = 4 * (a * m) by ring,
    Int.add_mul_ediv_left _ _ (by decide), Int.add_mul_emod_self_left]
  simp only [bankCoarseCell, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [show ((b : ℚ) - a) * ((x / 4 : ℤ) + (a : ℚ) * m) / a =
    ((b : ℚ) - a) * (x / 4 : ℤ) / a + ((((b : ℤ) - a) * m : ℤ) : ℚ) by
      push_cast
      field_simp, Int.ceil_add_intCast]
  ring

/-- Translating a detail slot by whole periods translates its site by the same number of fine
periods. `db: bank-layout` -/
theorem bankDetailSite_add_period {a b : ℕ} (hab : a < b) (δ : Fin 2) (u m : ℤ) :
    bankDetailSite a b δ (u + 2 * (b - a) * m) = bankDetailSite a b δ u + 4 * b * m := by
  have hD : (b : ℚ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  unfold bankDetailSite
  rw [show (2 : ℤ) * (b - a) * m = 2 * ((b - a) * m) by ring,
    Int.add_mul_ediv_left _ _ (by decide), Int.add_mul_emod_self_left]
  simp only [bankDetailCell, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  rw [show (a : ℚ) * ((u / 2 : ℤ) + ((b : ℚ) - a) * m) / (b - a) =
    (a : ℚ) * (u / 2 : ℤ) / (b - a) + (((a : ℤ) * m : ℤ) : ℚ) by
      push_cast
      field_simp, Int.floor_add_intCast]
  ring

private theorem coarseSite_mem {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (x : Fin (4 * a)) : 0 ≤ bankCoarseSite a b x ∧ bankCoarseSite a b x < (4 * b : ℕ) := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb' : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  let i : ℤ := (x : ℕ) / (4 : ℤ)
  have hi₀ : 0 ≤ i := by dsimp [i]; omega
  have hi₁ : i + 1 ≤ (a : ℤ) := by have := x.isLt; dsimp [i]; omega
  have h₀ : 0 ≤ (b : ℚ) * i / a := by positivity
  have h₁ : (b : ℚ) * i / a ≤ b - 1 := by
    rw [div_le_iff₀ ha']
    have hi : (i : ℚ) + 1 ≤ a := by exact_mod_cast hi₁
    have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab.le
    nlinarith [mul_le_mul_of_nonneg_left hi hb'.le]
  obtain ⟨hl, hu⟩ := bankCoarseCell_offset (b := b) ha i
  have hcell₀ : 0 ≤ bankCoarseCell a b i := by
    exact_mod_cast (show (0 : ℚ) ≤ (bankCoarseCell a b i : ℚ) by linarith)
  have hcell₁ : bankCoarseCell a b i < (b : ℤ) := by
    exact_mod_cast (show (bankCoarseCell a b i : ℚ) < b by linarith)
  change 0 ≤ 4 * bankCoarseCell a b i + _ ∧ 4 * bankCoarseCell a b i + _ < _
  omega

private theorem detailSite_mem {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (δ : Fin 2) (u : Fin (2 * (b - a))) :
    0 ≤ bankDetailSite a b δ u ∧ bankDetailSite a b δ u < (4 * b : ℕ) := by
  have hba : (b - a : ℕ) + a = b := Nat.sub_add_cancel hab.le
  have hD : (0 : ℚ) < b - a := sub_pos.mpr (by exact_mod_cast hab)
  let l : ℤ := (u : ℕ) / (2 : ℤ)
  have hl₀ : 0 ≤ l := by dsimp [l]; omega
  have hl₁ : l + 1 ≤ ((b - a : ℕ) : ℤ) := by have := u.isLt; dsimp [l]; omega
  have h₀ : 0 ≤ (b : ℚ) * l / (b - a) := by positivity
  have h₁ : (b : ℚ) * l / (b - a) < b - 1 := by
    rw [div_lt_iff₀ hD]
    have hl : (l : ℚ) + 1 ≤ b - a := by
      exact_mod_cast (show l + 1 ≤ (b : ℤ) - a by omega)
    have ha' : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
    nlinarith [mul_le_mul_of_nonneg_left hl (show (0 : ℚ) ≤ b by positivity)]
  obtain ⟨hl, hu⟩ := bankDetailCell_offset (a := a) hab l
  have hcell₀ : 0 ≤ bankDetailCell a b l := by
    exact_mod_cast (show (0 : ℚ) ≤ (bankDetailCell a b l : ℚ) by linarith)
  have hcell₁ : bankDetailCell a b l < (b : ℤ) := by
    exact_mod_cast (show (bankDetailCell a b l : ℚ) < b by linarith)
  have := δ.isLt
  change 0 ≤ 4 * bankDetailCell a b l + 2 * (δ : ℕ) + _ ∧
    4 * bankDetailCell a b l + 2 * (δ : ℕ) + _ < _
  omega

/-- Place the coarse, filled and vacant slots of one period on the fine ring, in that order of
summands. `db: bank-layout` -/
def bankLayout (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    Fin (4 * a) ⊕ Fin (2 * (b - a)) ⊕ Fin (2 * (b - a)) → Fin (4 * b)
  | .inl x => ⟨(bankCoarseSite a b x).toNat, by have := coarseSite_mem ha hab x; omega⟩
  | .inr (.inl u) =>
    ⟨(bankDetailSite a b 0 u).toNat, by have := detailSite_mem ha hab 0 u; omega⟩
  | .inr (.inr u) =>
    ⟨(bankDetailSite a b 1 u).toNat, by have := detailSite_mem ha hab 1 u; omega⟩

/-- The coarse site in one period agrees with the site on the integer line. `db: bank-layout` -/
theorem bankLayout_inl {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (x : Fin (4 * a)) :
    ((bankLayout a b ha hab (.inl x) : ℕ) : ℤ) = bankCoarseSite a b x :=
  Int.toNat_of_nonneg (coarseSite_mem ha hab x).1

/-- The filled site in one period agrees with the site on the integer line. `db: bank-layout` -/
theorem bankLayout_inr_inl {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (u : Fin (2 * (b - a))) :
    ((bankLayout a b ha hab (.inr (.inl u)) : ℕ) : ℤ) = bankDetailSite a b 0 u :=
  Int.toNat_of_nonneg (detailSite_mem ha hab 0 u).1

/-- The vacant site in one period agrees with the site on the integer line. `db: bank-layout` -/
theorem bankLayout_inr_inr {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (u : Fin (2 * (b - a))) :
    ((bankLayout a b ha hab (.inr (.inr u)) : ℕ) : ℤ) = bankDetailSite a b 1 u :=
  Int.toNat_of_nonneg (detailSite_mem ha hab 1 u).1

end CftAnyons
