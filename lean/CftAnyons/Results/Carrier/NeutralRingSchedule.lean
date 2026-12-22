/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.SparseClock
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.UnitWord
public import CftAnyons.Results.Carrier.SparsePrefixes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

/-!
# Block lengths and unit copies for the neutral rings of a finite spin tower

Words of orthonormal copies of the unit are orthonormal copies in the tensor power, and regrouping
a word of words gives the concatenated word. So a unit site of exponent `a` has `2 ^ q` orthonormal
copies of the unit in its power `q * a`. The clock letters of length `N` with their payloads number
at most `4 * N ^ 3`, so blocks of logarithmic length have room for all of them.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

/-- The regrouping of a power of blocks is unitary.
`module: neutral-ring-schedule.reassociate` -/
theorem blockPowerIso_isUnitary {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] [DaggerMonoidal C] (Y : C) (m N : ℕ) :
    (blockPowerIso Y m N).IsUnitary := by
  induction N with
  | zero =>
    have eqToIso_isUnitary {X Z : C} (h : X = Z) : (eqToIso h).IsUnitary := by
      subst h
      exact Iso.IsUnitary.refl X
    exact eqToIso_isUnitary _
  | succ N ih =>
    exact (ih.whiskerLeft _).trans (tensorPowIso_isUnitary Y _)

/-- Words of orthonormal copies of the unit are orthonormal copies of the unit in the tensor power.
`module: neutral-ring-schedule.words` -/
theorem IsUnitCopies.unitWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {X : C} {ι : Type*}
    {b : ι → (𝟙_ C ⟶ X)} (hb : IsUnitCopies b) (M : ℕ) :
    IsUnitCopies (CategoryTheory.unitWord b M) := by
  induction M with
  | zero => exact ⟨fun _ ↦ by simp [tensorPow_zero], fun w x h ↦ (h (Subsingleton.elim w x)).elim⟩
  | succ M ih =>
    have key (w x : Fin (M + 1) → ι) :
        CategoryTheory.unitWord b (M + 1) w ≫ (CategoryTheory.unitWord b (M + 1) x)† =
          (λ_ (𝟙_ C)).inv ≫ ((b (w 0) ≫ (b (x 0))†) ⊗ₘ
            (CategoryTheory.unitWord b M (Fin.tail w) ≫
              (CategoryTheory.unitWord b M (Fin.tail x))†)) ≫ (λ_ (𝟙_ C)).hom := by
      rw [unitWord_succ, unitWord_succ]
      change ((λ_ (𝟙_ C)).inv ≫ (b (w 0) ⊗ₘ CategoryTheory.unitWord b M (Fin.tail w))) ≫
        ((λ_ (𝟙_ C)).inv ≫ (b (x 0) ⊗ₘ CategoryTheory.unitWord b M (Fin.tail x)))† = _
      simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_leftUnitor_inv,
        DaggerCategory.dagger_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc]
    refine ⟨fun w ↦ by simp [key, hb.1, ih.1], fun w x h ↦ ?_⟩
    rw [key]
    by_cases h0 : w 0 = x 0
    · have ht : Fin.tail w ≠ Fin.tail x := fun ht ↦ h (by
        rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail x, h0, ht])
      simp [ih.2 _ _ ht]
    · simp [hb.2 _ _ h0]

private theorem append_divNat_modNat {ι : Type*} {m N : ℕ} (h : m + N * m = (N + 1) * m)
    (w : Fin (N + 1) → Fin m → ι) :
    Fin.append (w 0) (fun i : Fin (N * m) ↦ Fin.tail w i.divNat i.modNat) ∘ Fin.cast h.symm =
      fun i ↦ w i.divNat i.modNat := by
  funext i
  obtain ⟨j, rfl⟩ := (finCongr h).surjective i
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    have := j.isLt
    simp [h0] at this
  induction j using Fin.addCases with
  | left j =>
    have hd : (finCongr h (Fin.castAdd (N * m) j)).divNat = 0 :=
      Fin.ext (by simp [Fin.coe_divNat, Nat.div_eq_of_lt j.isLt])
    have hr : (finCongr h (Fin.castAdd (N * m) j)).modNat = j :=
      Fin.ext (by simp [Fin.coe_modNat, Nat.mod_eq_of_lt j.isLt])
    rw [hd, hr]
    exact Fin.append_left _ _ j
  | right j =>
    have hd : (finCongr h (Fin.natAdd m j)).divNat = j.divNat.succ :=
      Fin.ext (by simp [Fin.coe_divNat, Nat.add_div_left _ hm])
    have hr : (finCongr h (Fin.natAdd m j)).modNat = j.modNat :=
      Fin.ext (by simp [Fin.coe_modNat])
    rw [hd, hr]
    exact Fin.append_right _ _ j

/-- Regrouping a word whose letters are words gives the word of the concatenation.
`module: neutral-ring-schedule.flatten` -/
theorem unitWord_unitWord_comp_blockPowerIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {Y : C} {ι : Type*} (b : ι → (𝟙_ C ⟶ Y)) (m N : ℕ) (w : Fin N → Fin m → ι) :
    unitWord (unitWord b m) N w ≫ (blockPowerIso Y m N).hom =
      unitWord b (N * m) (fun i ↦ w i.divNat i.modNat) := by
  induction N with
  | zero =>
    have key {M : ℕ} (h : 0 = M) (x : Fin M → ι) :
        𝟙 (𝟙_ C) ≫ eqToHom (congrArg (tensorPow Y) h) = unitWord b M x := by
      subst h
      exact Category.id_comp _
    exact key (Nat.zero_mul m).symm _
  | succ N ih =>
    have h : m + N * m = (N + 1) * m := by rw [Nat.succ_mul, Nat.add_comm]
    rw [← append_divNat_modNat h, ← unitWord_append b h, ← ih, unitWord_succ,
      blockPowerIso_succ Y m N h]
    change ((λ_ (𝟙_ C)).inv ≫ (unitWord b m (w 0) ⊗ₘ unitWord (unitWord b m) N (Fin.tail w))) ≫
      (tensorPow Y m ◁ (blockPowerIso Y m N).hom ≫ (tensorPowIso Y h).hom) = _
    rw [Category.assoc, tensorHom_def, tensorHom_def, whiskerLeft_comp]
    simp only [Category.assoc]

end CategoryTheory

namespace CftAnyons

open UnitChart

/-- The clock letters of length `n * R` with their payloads number at most `4 * (n * R) ^ 3`.
`module: neutral-ring-schedule.letters` -/
theorem card_sigma_payload_le {n R : ℕ} {V : Type*} [Fintype V] (hn : 2 ≤ n) (hR : 2 ≤ R)
    (hV : Fintype.card V ^ n ≤ n * R) :
    Fintype.card (Σ a : ClockLetter Unit (n * R), UnitChart.Payload n R V a) ≤
      4 * (n * R) ^ 3 := by
  have hN : 4 ≤ n * R := Nat.mul_le_mul hn hR
  have hcard : Fintype.card V ≤ n * R := (Nat.le_self_pow (by omega) _).trans hV
  have he (i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 ≤ n * R) :
      Nonempty (Payload n R V (.G () i hi hi') ↪ Fin ((n * R) ^ 2)) := by
    have h := (card_sparsePrefixes_le (V := V) (by omega : 1 ≤ n) hi').2 hV
    let f : Payload n R V (.G () i hi hi') ↪
        {p : Fin (i + 1) → Option V //
          ∃ (s : Fin R) (x : Fin n → V), p = sparseWord s x ∘ Fin.castLE hi'} :=
      ⟨fun x ↦ ⟨x.1, by obtain ⟨s, u, h⟩ := x.2; exact ⟨s, u, funext h⟩⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective f f.injective).trans h
  let e i hi hi' := (he i hi hi').some
  let code : (Σ a : ClockLetter Unit (n * R), Payload n R V a) →
      (Fin 6 × (Fin 1 → Option V)) ⊕ Fin (n * R) ⊕ (Fin (n * R) × Fin ((n * R) ^ 2))
    | ⟨.B0 _, x⟩ => .inl (0, x.1)
    | ⟨.A _, x⟩ => .inl (1, x.1)
    | ⟨.B1 _, x⟩ => .inl (2, x.1)
    | ⟨.R, x⟩ => .inl (3, x.1)
    | ⟨.L _, x⟩ => .inl (4, x.1)
    | ⟨.H _, x⟩ => .inl (5, x.1)
    | ⟨.P _, _⟩ => .inr (.inl ⟨0, by omega⟩)
    | ⟨.D _ i _ _, _⟩ => .inr (.inl ⟨i, by omega⟩)
    | ⟨.G _ i hi hi', x⟩ => .inr (.inr (⟨i, by omega⟩, e i hi hi' x))
  have hcode : Function.Injective code := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    cases a <;> cases b <;>
      simp only [code, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, Fin.mk.injEq] at h
    case D.D =>
      subst h
      exact congrArg (Sigma.mk _) (Subtype.ext (funext fun t ↦ Fin.elim0 t))
    case G.G =>
      obtain ⟨rfl, h⟩ := h
      exact congrArg (Sigma.mk _) ((e _ _ _).injective h)
    all_goals first
      | exact absurd (Prod.mk.inj h).1 (by decide)
      | exact congrArg (Sigma.mk _) (Subtype.ext (Prod.mk.inj h).2)
      | exact congrArg (Sigma.mk _) (Subtype.ext (funext fun t ↦ Fin.elim0 t))
      | omega
  refine (Fintype.card_le_of_injective code hcode).trans ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_option, pow_one]
  nlinarith [Nat.mul_le_mul hN hN, Nat.mul_le_mul (Nat.mul_le_mul hN hN) (le_refl (n * R))]

end CftAnyons

namespace CategoryTheory

open MonoidalCategory CftAnyons
open scoped DaggerCategory

/-- Numbers of blocks with prescribed lower bounds such that each divides the next and the numbers
of all blocks do not decrease. A step of the output `module: neutral-ring-schedule.schedule`, which
also the schedule for letters with charge uses. -/
theorem exists_blocks (n d : ℕ → ℕ) (hn : ∀ k, 2 ≤ n k) (c : ℕ → ℝ) :
    ∃ R : ℕ → ℕ, ∀ k, 2 ≤ R k ∧ d k ^ n k ≤ n k * R k ∧ c k < (n k * R k : ℕ) ∧
      R k ∣ R (k + 1) ∧ n k * R k ≤ n (k + 1) * R (k + 1) := by
  let h (k : ℕ) : ℕ := 2 + d k ^ n k + ⌈c k⌉₊
  let R : ℕ → ℕ := Nat.rec (h 0) fun k r ↦ n k * r * h (k + 1)
  have hsucc (k : ℕ) : R (k + 1) = n k * R k * h (k + 1) := rfl
  have hh (k : ℕ) : 2 ≤ h k := by simp only [h]; omega
  have hpos (k : ℕ) : 0 < n k := by have := hn k; omega
  have hR (k : ℕ) : 0 < R k := by
    induction k with
    | zero => exact Nat.zero_lt_two.trans_le (hh 0)
    | succ k ih =>
      exact Nat.mul_pos (Nat.mul_pos (hpos k) ih) (Nat.zero_lt_two.trans_le (hh _))
  have hle (k : ℕ) : h k ≤ R k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (hpos k) (hR k))
  have hN (k : ℕ) : h k ≤ n k * R k := (hle k).trans (Nat.le_mul_of_pos_left _ (hpos k))
  refine ⟨R, fun k ↦ ⟨(hh k).trans (hle k), le_trans (by simp only [h]; omega) (hN k), ?_, ?_, ?_⟩⟩
  · refine (Nat.le_ceil (c k)).trans_lt (Nat.cast_lt.mpr (lt_of_lt_of_le ?_ (hN k)))
    simp only [h]
    omega
  · exact ⟨n k * h (k + 1), by rw [hsucc]; ring⟩
  · calc n k * R k ≤ R (k + 1) := Nat.le_mul_of_pos_right _ (Nat.zero_lt_two.trans_le (hh _))
      _ ≤ n (k + 1) * R (k + 1) := Nat.le_mul_of_pos_left _ (hpos _)

private theorem clog_four_mul_cube_le {N : ℕ} (hN : 0 < N) :
    (Nat.clog 2 (4 * N ^ 3) : ℝ) ≤ 3 / Real.log 2 * (1 + Real.log N) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcube : 1 < 4 * N ^ 3 := by have := Nat.pow_pos (n := 3) hN; omega
  have hpow := Nat.pow_pred_clog_lt_self 2 hcube
  have hpos : 0 < Nat.clog 2 (4 * N ^ 3) := Nat.clog_pos one_lt_two hcube
  have h : ((2 : ℝ) ^ (Nat.clog 2 (4 * N ^ 3) - 1)) < 4 * (N : ℝ) ^ 3 := by exact_mod_cast hpow
  have h' := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_pred hpos] at h'
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  have h2 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos two_pos (by norm_num : (2 : ℝ) ≠ 1)]
  push_cast at h'
  nlinarith

/-- The power `t * a` of a unit site of exponent `a` has `2 ^ t` orthonormal copies of the unit, the
regrouped binary words of length `t`. A step of the output
`module: neutral-ring-schedule.schedule`, which also the letters with charge use. -/
theorem Center.UnitSite.exists_isUnitCopies_of_card_le {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
    [IsUnitaryFusionCategory C] (s : UnitSite C) {t : ℕ} {I : Type*} [Fintype I]
    (hI : Fintype.card I ≤ 2 ^ t) :
    ∃ b : I → (𝟙_ C ⟶ tensorPow s.obj.1 (t * s.power)), IsUnitCopies b := by
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le (β := Fin t → Fin 2) (by simpa using hI)
  let g := blockPowerIso s.obj.1 s.power t
  have hg (x y : 𝟙_ C ⟶ tensorPow (tensorPow s.obj.1 s.power) t) :
      (x ≫ g.hom) ≫ (y ≫ g.hom)† = x ≫ y† := by
    rw [DaggerCategory.dagger_comp, (blockPowerIso_isUnitary s.obj.1 s.power t).dagger_hom]
    simp [g]
  have hw := s.isUnitCopies.unitWord t
  exact ⟨fun l ↦ unitWord s.copies t (φ l) ≫ g.hom, fun l ↦ (hg _ _).trans (hw.1 _),
    fun l l' h ↦ (hg _ _).trans (hw.2 _ _ (φ.injective.ne h))⟩

/-- For a finite spin tower with prescribed lower bounds there are numbers of blocks and block
lengths, logarithmic in the number of blocks, such that every block has room for one orthonormal
copy of the unit per clock letter with payload. `module: neutral-ring-schedule.schedule` -/
theorem Center.UnitSite.exists_schedule {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (s : UnitSite C)
    (n d : ℕ → ℕ) (hn : ∀ k, 2 ≤ n k) (c : ℕ → ℝ) :
    ∃ (R m : ℕ → ℕ) (L : ℝ), 0 < L ∧
      (∀ k, 2 ≤ R k ∧ d k ^ n k ≤ n k * R k ∧ c k < (n k * R k : ℕ) ∧
        0 < m k ∧ (m k : ℝ) ≤ L * (1 + Real.log (n k * R k : ℕ)) ∧
        R k ∣ R (k + 1) ∧ m k * R k < 2 * m (k + 1) * R (k + 1)) ∧
      ∀ k, ∃ b : (Σ a : ClockLetter Unit (n k * R k), UnitChart.Payload (n k) (R k) (Fin (d k)) a) →
        (𝟙_ C ⟶ tensorPow s.obj.1 (m k)), IsUnitCopies b := by
  obtain ⟨R, hR⟩ := exists_blocks n d hn c
  have ha := s.power_pos
  have hN (k : ℕ) : 0 < n k * R k :=
    Nat.mul_pos (Nat.zero_lt_two.trans_le (hn k)) (Nat.zero_lt_two.trans_le (hR k).1)
  let q (k : ℕ) : ℕ := Nat.clog 2 (4 * (n k * R k) ^ 3)
  have hq (k : ℕ) : 0 < q k :=
    Nat.clog_pos one_lt_two (by have := Nat.pow_pos (n := 3) (hN k); omega)
  have hqm (k : ℕ) : q k ≤ q (k + 1) :=
    Nat.clog_mono_right 2 (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (hR k).2.2.2.2 3))
  refine ⟨R, fun k ↦ q k * s.power, 3 / Real.log 2 * s.power,
    mul_pos (div_pos three_pos (Real.log_pos one_lt_two)) (Nat.cast_pos.mpr ha),
    fun k ↦ ⟨(hR k).1, (hR k).2.1, (hR k).2.2.1, Nat.mul_pos (hq k) ha, ?_, (hR k).2.2.2.1, ?_⟩,
    fun k ↦ ?_⟩
  · rw [Nat.cast_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (clog_four_mul_cube_le (hN k)) (Nat.cast_nonneg _)
  · have hR' : 0 < R (k + 1) := Nat.zero_lt_two.trans_le (hR (k + 1)).1
    have h : q k * s.power * R k ≤ q (k + 1) * s.power * R (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (hqm k)) (Nat.le_of_dvd hR' (hR k).2.2.2.1)
    have h' : 0 < q (k + 1) * s.power * R (k + 1) := Nat.mul_pos (Nat.mul_pos (hq _) ha) hR'
    change q k * s.power * R k < 2 * (q (k + 1) * s.power) * R (k + 1)
    rw [mul_assoc 2]
    omega
  · exact s.exists_isUnitCopies_of_card_le <|
      (card_sigma_payload_le (hn k) (hR k).1 (by simpa using (hR k).2.1)).trans
        (Nat.le_pow_clog one_lt_two _)

end CategoryTheory
