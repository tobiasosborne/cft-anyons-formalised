/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcOperator
public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.FusionCategory
public import CftAnyons.Defs.MarkWord
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Results.Carrier.OneMarkRotation
public import CftAnyons.Results.Fusion.GroupWords
public import CftAnyons.Results.Fusion.RingLocality
public import CftAnyons.Results.Fusion.RingOfBlocks

/-!
# Regrouped words with a mark

A part of the module `charged-pair-step`. An endomorphism of one cell off the seam changes the
letter of this cell in a word with a mark. The insertion of vacancies at a repeated mask acts cell
by cell on a word with a mark, and a word of words with a mark is a word with a mark.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing

namespace CategoryTheory.Center

/-! ### An endomorphism of one cell -/

section Cell

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {b X : C}

/-- The endomorphism `U` in the cell `p` of a ring of `N` cells. -/
private def cellMap (U : X ⟶ X) : (N : ℕ) → Fin N → (tensorPow X N ⟶ tensorPow X N)
  | 0, p => p.elim0
  | N + 1, p => Fin.cases (U ▷ tensorPow X N) (fun p ↦ X ◁ cellMap U N p) p

private theorem unitWord_comp_cellMap (U : X ⟶ X) {N : ℕ} (p : Fin N) (h : Fin N → (𝟙_ C ⟶ X)) :
    unitWord id N h ≫ cellMap U N p = unitWord id N (Function.update h p (h p ≫ U)) := by
  induction N with
  | zero => exact p.elim0
  | succ N ih =>
    cases p using Fin.cases with
    | zero =>
      rw [unitWord_succ, unitWord_succ, Fin.tail_update_zero, Function.update_self]
      change ((λ_ _).inv ≫ (h 0 ⊗ₘ _)) ≫ U ▷ _ = _
      rw [Category.assoc, tensorHom_comp_whiskerRight]
      rfl
    | succ p =>
      rw [unitWord_succ, unitWord_succ, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero p).symm]
      change ((λ_ _).inv ≫ (h 0 ⊗ₘ _)) ≫ X ◁ cellMap U N p = _
      rw [Category.assoc, tensorHom_comp_whiskerLeft, ih]
      rfl

private theorem markWord_comp_cellMap (U : X ⟶ X) (k : b ⟶ X) {N : ℕ} (p a : Fin N)
    (h : Fin N → (𝟙_ C ⟶ X)) : markWord k id N a h ≫ cellMap U N p =
      markWord (if p = a then k ≫ U else k) id N a (Function.update h p (h p ≫ U)) := by
  induction N with
  | zero => exact p.elim0
  | succ N ih =>
    cases p using Fin.cases with
    | zero =>
      cases a using Fin.cases with
      | zero =>
        rw [ite_eq_left rfl, markWord_zero, markWord_zero, Fin.tail_update_zero]
        change ((ρ_ _).inv ≫ (k ⊗ₘ _)) ≫ U ▷ _ = _
        rw [Category.assoc, tensorHom_comp_whiskerRight]
      | succ a =>
        rw [ite_eq_right (Fin.succ_ne_zero a).symm, markWord_succ, markWord_succ,
          Fin.tail_update_zero, Function.update_self]
        change ((λ_ _).inv ≫ (h 0 ⊗ₘ _)) ≫ U ▷ _ = _
        rw [Category.assoc, tensorHom_comp_whiskerRight]
        rfl
    | succ p =>
      cases a using Fin.cases with
      | zero =>
        rw [ite_eq_right (Fin.succ_ne_zero p), markWord_zero, markWord_zero, Fin.tail_update_succ]
        refine Eq.trans ?_ (congrArg (fun f ↦ (ρ_ b).inv ≫ (k ⊗ₘ f))
          (unitWord_comp_cellMap U p (Fin.tail h)))
        change ((ρ_ _).inv ≫ (k ⊗ₘ _)) ≫ X ◁ cellMap U N p = _
        rw [Category.assoc, tensorHom_comp_whiskerLeft]
      | succ a =>
        rw [markWord_succ, markWord_succ, Fin.tail_update_succ,
          Function.update_of_ne (Fin.succ_ne_zero p).symm]
        simp only [Fin.succ_inj]
        refine Eq.trans ?_ (congrArg (fun f ↦ (λ_ b).inv ≫ (h 0 ⊗ₘ f)) (ih p a (Fin.tail h)))
        change ((λ_ _).inv ≫ (h 0 ⊗ₘ _)) ≫ X ◁ cellMap U N p = _
        rw [Category.assoc, tensorHom_comp_whiskerLeft]

private theorem head_eq_cellMap (U : X ⟶ X) (T : tensorPow X 1 ⟶ tensorPow X 1)
    (hT : T = U ▷ 𝟙_ C) {q N : ℕ} (h : 1 + q = N) (p : Fin N) (hp : p.val = 0) :
    T ▷ tensorPow X q ≫ (tensorPowIso X h).hom = (tensorPowIso X h).hom ≫ cellMap U N p := by
  subst hT
  obtain ⟨N, rfl⟩ : ∃ K, N = K + 1 := ⟨q, by omega⟩
  obtain rfl : N = q := by omega
  obtain rfl : p = 0 := Fin.ext hp
  rw [tensorPowIso_succ_hom X h (Nat.zero_add N), tensorPowIso_zero]
  change (U ▷ 𝟙_ C) ▷ tensorPow X N ≫ (α_ X (𝟙_ C) _).hom ≫ X ◁ (λ_ _).hom =
    ((α_ X (𝟙_ C) _).hom ≫ X ◁ (λ_ _).hom) ≫ U ▷ tensorPow X N
  simp

/-- The regrouped endomorphism `1 ⊗ U ⊗ 1` is the endomorphism of one cell. -/
private theorem regroup_eq_cellMap (U : X ⟶ X) (T : tensorPow X 1 ⟶ tensorPow X 1)
    (hT : T = U ▷ 𝟙_ C) {l q N : ℕ} (h : l + (1 + q) = N) (p : Fin N) (hp : p.val = l) :
    (tensorPowIso X h).inv ≫ tensorPow X l ◁ ((tensorPowIso X rfl).inv ≫ T ▷ tensorPow X q ≫
      (tensorPowIso X rfl).hom) ≫ (tensorPowIso X h).hom = cellMap U N p := by
  rw [Iso.inv_comp_eq]
  induction l generalizing N with
  | zero =>
    obtain rfl : N = 1 + q := by omega
    refine (congrArg (fun T ↦ 𝟙_ C ◁ T ≫ (tensorPowIso X h).hom)
      ((Iso.inv_comp_eq _).2 (head_eq_cellMap U T hT rfl p hp))).trans ?_
    rw [tensorPowIso_zero]
    change 𝟙_ C ◁ _ ≫ (λ_ _).hom = (λ_ _).hom ≫ _
    simp
  | succ l ih =>
    obtain ⟨N, rfl⟩ : ∃ K, N = K + 1 := ⟨l + (1 + q), by omega⟩
    have h' : l + (1 + q) = N := by omega
    obtain ⟨p, rfl⟩ : ∃ p', p = Fin.succ p' :=
      ⟨p.pred (fun e ↦ by simp [e] at hp), (Fin.succ_pred _ _).symm⟩
    have ih' := ih h' p (by simpa using hp)
    rw [tensorPowIso_succ_hom X h h']
    generalize (tensorPowIso X rfl).inv ≫ T ▷ tensorPow X q ≫ (tensorPowIso X rfl).hom = S at ih' ⊢
    change (X ⊗ tensorPow X l) ◁ S ≫ (α_ _ _ _).hom ≫ X ◁ (tensorPowIso X h').hom =
      ((α_ _ _ _).hom ≫ X ◁ (tensorPowIso X h').hom) ≫ X ◁ cellMap U N p
    rw [Category.assoc, ← whiskerLeft_comp, ← ih']
    simp

end Cell

/-- An endomorphism of one cell changes the letter of this cell in a word with a mark, whether the
letter is charged or not. -/
theorem arcOp_cell_comp_markWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C) (X X' : C)
    [ExactPairing X X'] {b : C} {r N : ℕ} (hr : 1 + r = N) (U : X ⟶ X) (p a : Fin N)
    (f : z.1 ⟶ b) (k : b ⟶ X) (h : Fin N → (𝟙_ C ⟶ X)) :
    arcOp z X X' hr p.val (U ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1) (f ≫ markWord k id N a h) =
      f ≫ markWord (if p = a then k ≫ U else k) id N a (Function.update h p (h p ≫ U)) := by
  have hq : p.val + (1 + (N - 1 - p.val)) = N := by have := p.isLt; omega
  refine (DFunLike.congr_fun (arcOp_natCast z X X' hr hq
    (U ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1)) _).trans ?_
  refine (congrArg ((f ≫ markWord k id N a h) ≫ ·) (regroup_eq_cellMap U _ rfl hq p rfl)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (markWord_comp_cellMap U k p a h))

/-! ### Regrouping and insertion -/

section Regroup

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {b Y : C}

/-- Words of a family with a mark are words of morphisms with a mark. -/
theorem markWord_id_comp {X : C} {κ : Type*} (c : b ⟶ X) (v : κ → (𝟙_ C ⟶ X)) {N : ℕ} (a : Fin N)
    (w : Fin N → κ) : markWord c id N a (fun p ↦ v (w p)) = markWord c v N a w := by
  induction N with
  | zero => exact a.elim0
  | succ N ih =>
    cases a using Fin.cases with
    | zero => exact congrArg (fun f ↦ (ρ_ b).inv ≫ (c ⊗ₘ f)) (unitWord_id_comp v N (Fin.tail w))
    | succ a => exact congrArg (fun f ↦ (λ_ b).inv ≫ (v (w 0) ⊗ₘ f)) (ih a (Fin.tail w))

/-- A regrouped word with the mark in the second part. -/
private theorem append_unit {t k n K : ℕ} (e : k + n = K) (e' : k * t + n * t = K * t)
    (c : b ⟶ tensorPow Y t) (j : Fin n) (u : Fin k → (𝟙_ C ⟶ tensorPow Y t))
    (r : Fin n → (𝟙_ C ⟶ tensorPow Y t)) :
    (λ_ b).inv ≫ ((unitWord id k u ≫ (blockPowerIso Y t k).hom) ⊗ₘ
        (markWord c id n j r ≫ (blockPowerIso Y t n).hom)) ≫ (tensorPowIso Y e').hom =
      markWord c id K (Fin.cast e (Fin.natAdd k j)) (Fin.append u r ∘ Fin.cast e.symm) ≫
        (blockPowerIso Y t K).hom := by
  rw [← markWord_append_unit c id e j u r]
  simp only [Category.assoc, tensorPowIso_comp_blockPowerIso Y t e e',
    tensorHom_comp_tensorHom_assoc]

/-- A regrouped word with the mark in the first part. -/
private theorem append_mark {t k n K : ℕ} (e : k + n = K) (e' : k * t + n * t = K * t)
    (c : b ⟶ tensorPow Y t) (j : Fin k) (u : Fin k → (𝟙_ C ⟶ tensorPow Y t))
    (r : Fin n → (𝟙_ C ⟶ tensorPow Y t)) :
    (ρ_ b).inv ≫ ((markWord c id k j u ≫ (blockPowerIso Y t k).hom) ⊗ₘ
        (unitWord id n r ≫ (blockPowerIso Y t n).hom)) ≫ (tensorPowIso Y e').hom =
      markWord c id K (Fin.cast e (Fin.castAdd n j)) (Fin.append u r ∘ Fin.cast e.symm) ≫
        (blockPowerIso Y t K).hom := by
  rw [← markWord_append_mark c id e j u r]
  simp only [Category.assoc, tensorPowIso_comp_blockPowerIso Y t e e',
    tensorHom_comp_tensorHom_assoc]

private theorem regroup_zero {t n : ℕ} (e : t + n * t = (n + 1) * t) (c : b ⟶ tensorPow Y t)
    (h : Fin (n + 1) → (𝟙_ C ⟶ tensorPow Y t)) :
    markWord c id (n + 1) 0 h ≫ (blockPowerIso Y t (n + 1)).hom = (ρ_ b).inv ≫
      (c ⊗ₘ (unitWord id n (Fin.tail h) ≫ (blockPowerIso Y t n).hom)) ≫ (tensorPowIso Y e).hom := by
  rw [markWord_zero, blockPowerIso_succ Y t n e, ← tensorHom_comp_whiskerLeft]
  exact (Category.assoc _ _ _).trans (congrArg ((ρ_ b).inv ≫ ·) (Category.assoc _ _ _).symm)

private theorem regroup_succ {t n : ℕ} (e : t + n * t = (n + 1) * t) (c : b ⟶ tensorPow Y t)
    (j : Fin n) (h : Fin (n + 1) → (𝟙_ C ⟶ tensorPow Y t)) :
    markWord c id (n + 1) j.succ h ≫ (blockPowerIso Y t (n + 1)).hom = (λ_ b).inv ≫
      (h 0 ⊗ₘ (markWord c id n j (Fin.tail h) ≫ (blockPowerIso Y t n).hom)) ≫
        (tensorPowIso Y e).hom := by
  rw [markWord_succ, blockPowerIso_succ Y t n e, ← tensorHom_comp_whiskerLeft]
  exact (Category.assoc _ _ _).trans (congrArg ((λ_ b).inv ≫ ·) (Category.assoc _ _ _).symm)

private theorem tensorPowIso_eqToHom {A B : C} {p q q' M M' : ℕ} (hq : q = q') (hM : M = M')
    (e : p + q = M) (e' : p + q' = M') (f : A ⟶ tensorPow Y p) (g : B ⟶ tensorPow Y q) :
    (f ⊗ₘ (g ≫ eqToHom (by rw [hq]))) ≫ (tensorPowIso Y e').hom =
      (f ⊗ₘ g) ≫ (tensorPowIso Y e).hom ≫ eqToHom (by rw [hM]) := by
  subst hq hM; simp

private theorem divNat_modNat_eq_append {α : Type*} {n q : ℕ} (e : q + n * q = (n + 1) * q)
    (h : Fin (n + 1) → Fin q → α) : (fun i : Fin ((n + 1) * q) ↦ h i.divNat i.modNat) =
      Fin.append (h 0) (fun i : Fin (n * q) ↦ h i.divNat.succ i.modNat) ∘ Fin.cast e.symm := by
  funext i
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.cast e j := ⟨Fin.cast e.symm i, by simp⟩
  rw [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · rw [Fin.append_left]
    exact congrArg₂ h (Fin.ext (Nat.div_eq_of_lt j.isLt)) (Fin.ext (Nat.mod_eq_of_lt j.isLt))
  · have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact absurd j.isLt (by simp))
    rw [Fin.append_right]
    exact congrArg₂ h (Fin.ext (Nat.add_div_left _ hq)) (Fin.ext (Nat.add_mod_left _ _))

/-- A word of words with one mark is a word with one mark. -/
theorem markWord_unitWord_blockPowerIso (s q : ℕ) (c : b ⟶ tensorPow Y s) (ε : Fin q) :
    ∀ (n : ℕ) (a : Fin n) (j : Fin (n * q)) (_ : j.val = a.val * q + ε.val)
      (h : Fin n → Fin q → (𝟙_ C ⟶ tensorPow Y s)),
      markWord (markWord c id q ε (h a) ≫ (blockPowerIso Y s q).hom) id n a
          (fun p ↦ unitWord id q (h p) ≫ (blockPowerIso Y s q).hom) ≫
            (blockPowerIso Y (q * s) n).hom =
        (markWord c id (n * q) j (fun i ↦ h i.divNat i.modNat) ≫ (blockPowerIso Y s (n * q)).hom) ≫
          eqToHom (by rw [Nat.mul_assoc]) := by
  intro n
  induction n with
  | zero => exact fun a ↦ a.elim0
  | succ n ih =>
    intro a j hj h
    have e1 : q * s + n * (q * s) = (n + 1) * (q * s) := by ring
    have e2 : q + n * q = (n + 1) * q := by ring
    have e3 : q * s + n * q * s = (n + 1) * q * s := by ring
    rw [divNat_modNat_eq_append e2]
    cases a using Fin.cases with
    | zero =>
      obtain rfl : j = Fin.cast e2 (Fin.castAdd (n * q) ε) := Fin.ext (by simpa using hj)
      rw [regroup_zero e1, ← append_mark e2 e3]
      have hw := unitWord_unitWord_blockPowerIso Y s q n fun p ↦ h p.succ
      change (ρ_ b).inv ≫ (_ ⊗ₘ (unitWord id n (fun p : Fin n ↦ unitWord id q (h p.succ) ≫ _) ≫
        _)) ≫ _ = _
      rw [hw, tensorPowIso_eqToHom (Nat.mul_assoc n q s) (Nat.mul_assoc (n + 1) q s) e3 e1]
      simp only [Category.assoc]
    | succ a =>
      have hlt : a.val * q + ε.val < n * q := by
        have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt a.isLt)
        rw [Nat.succ_mul] at this
        exact (Nat.add_lt_add_left ε.isLt _).trans_le this
      obtain rfl : j = Fin.cast e2 (Fin.natAdd q ⟨a.val * q + ε.val, hlt⟩) :=
        Fin.ext (by simp [hj, Nat.succ_mul]; ring)
      rw [regroup_succ e1, ← append_unit e2 e3]
      have hw := ih a ⟨a.val * q + ε.val, hlt⟩ rfl fun p ↦ h p.succ
      change (λ_ b).inv ≫ (_ ⊗ₘ (markWord _ id n a
        (fun p : Fin n ↦ unitWord id q (h p.succ) ≫ _) ≫ _)) ≫ _ = _
      rw [hw, tensorPowIso_eqToHom (Nat.mul_assoc n q s) (Nat.mul_assoc (n + 1) q s) e3 e1]
      simp only [Category.assoc]

/-- Insertion at the repeated mask acts cell by cell on a word with a mark. -/
theorem markWord_blockPowerIso_detailInsertion (i : 𝟙_ C ⟶ Y) {t c : ℕ} (u : List Bool)
    (hc : u.length = c) (ht : u.count true = t) (k : b ⟶ tensorPow Y t) : ∀ (n : ℕ)
    (hM : (List.replicate n u).flatten.length = n * c)
    (hN : (List.replicate n u).flatten.count true = n * t) (a : Fin n)
    (h : Fin n → (𝟙_ C ⟶ tensorPow Y t)),
    (markWord k id n a h ≫ (blockPowerIso Y t n).hom) ≫
        detailInsertion Y i (List.replicate n u).flatten hM hN =
      markWord (k ≫ detailInsertion Y i u hc ht) id n a
        (fun p ↦ h p ≫ detailInsertion Y i u hc ht) ≫ (blockPowerIso Y c n).hom := by
  intro n
  induction n with
  | zero => exact fun _ _ a ↦ a.elim0
  | succ n ih =>
    intro hM hN a h
    have eN : t + n * t = (n + 1) * t := by ring
    have eM : c + n * c = (n + 1) * c := by ring
    have hM₀ : (List.replicate n u).flatten.length = n * c := by simp [hc]
    have hN₀ : (List.replicate n u).flatten.count true = n * t := by simp [List.count_flatten, ht]
    have hi := detailInsertion_append Y i u (List.replicate n u).flatten hc ht hM₀ hN₀ hM hN eN eM
    cases a using Fin.cases with
    | zero =>
      rw [regroup_zero eN, regroup_zero eM, Category.assoc, Category.assoc]
      change _ ≫ _ ≫ (tensorPowIso Y eN).hom ≫
        detailInsertion Y i (u ++ (List.replicate n u).flatten) hM hN = _
      have hw := unitWord_blockPowerIso_detailInsertion Y i u hc ht hM₀ hN₀ rfl rfl (Fin.tail h)
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hw
      rw [hi, tensorHom_comp_tensorHom_assoc, hw]
      rfl
    | succ a =>
      rw [regroup_succ eN, regroup_succ eM, Category.assoc, Category.assoc]
      change _ ≫ _ ≫ (tensorPowIso Y eN).hom ≫
        detailInsertion Y i (u ++ (List.replicate n u).flatten) hM hN = _
      rw [hi, tensorHom_comp_tensorHom_assoc, ih hM₀ hN₀]
      rfl

end Regroup

end CategoryTheory.Center
