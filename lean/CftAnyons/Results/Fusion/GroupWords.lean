/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.UnitWord

/-! # Words of groups: regrouping and insertion of vacancies

A word of `n` maps from the unit into `Y^t` is regrouped to a map into `Y^(n * t)`. Regrouped words
are compatible with concatenation, with regrouping in two steps, and with the insertion of vacancies
at a repeated mask. -/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Regrouped words -/

/-- The word of `n` maps into `Y^t`, regrouped to `n * t` factors. -/
private abbrev groupWord {Y : C} {t n : ℕ} (h : Fin n → (𝟙_ C ⟶ tensorPow Y t)) :
    𝟙_ C ⟶ tensorPow Y (n * t) :=
  unitWord id n h ≫ (blockPowerIso Y t n).hom

private theorem groupWord_succ {Y : C} {t n : ℕ} (h : Fin (n + 1) → (𝟙_ C ⟶ tensorPow Y t))
    (e : t + n * t = (n + 1) * t) : groupWord h =
      (λ_ (𝟙_ C)).inv ≫ (h 0 ⊗ₘ groupWord (Fin.tail h)) ≫ (tensorPowIso Y e).hom := by
  rw [groupWord, unitWord_succ, blockPowerIso_succ Y t n e]
  change ((λ_ (𝟙_ C)).inv ≫ (h 0 ⊗ₘ unitWord id n (Fin.tail h))) ≫
    tensorPow Y t ◁ (blockPowerIso Y t n).hom ≫ (tensorPowIso Y e).hom = _
  rw [groupWord, ← tensorHom_comp_whiskerLeft]
  simp only [Category.assoc]

private theorem groupWord_append {Y : C} {t : ℕ} :
    ∀ {k n K : ℕ} (e : k + n = K) (e' : k * t + n * t = K * t)
    (u : Fin k → (𝟙_ C ⟶ tensorPow Y t)) (r : Fin n → (𝟙_ C ⟶ tensorPow Y t)),
    (λ_ (𝟙_ C)).inv ≫ (groupWord u ⊗ₘ groupWord r) ≫ (tensorPowIso Y e').hom =
      groupWord (Fin.append u r ∘ Fin.cast e.symm) := by
  intro k
  induction k with
  | zero =>
    intro n K e e' u r
    obtain rfl : K = n := by omega
    have h : Fin.append u r ∘ Fin.cast e.symm = r := by
      funext i
      exact (congrArg (Fin.append u r) (Fin.ext (by simp))).trans (Fin.append_right u r i)
    rw [h]
    have key : ∀ {z : ℕ} (hz : z = 0) (e'' : z + K * t = K * t) (f : 𝟙_ C ⟶ tensorPow Y z)
        (_ : f = eqToHom (by rw [hz]; rfl)) (g : 𝟙_ C ⟶ tensorPow Y (K * t)),
        (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (tensorPowIso Y e'').hom = g := by
      rintro z rfl e'' f rfl g
      rw [tensorPowIso_zero]
      change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ g) ≫ (λ_ _).hom = g
      simp
    exact key (Nat.zero_mul t) e' _ (by
      rw [groupWord, blockPowerIso_zero]; exact Category.id_comp _) _
  | succ k ih =>
    intro n K e e' u r
    obtain ⟨K, rfl⟩ : ∃ L, K = L + 1 := ⟨k + n, by omega⟩
    have e1 : k + n = K := by omega
    have e2 : k * t + n * t = K * t := by rw [← Nat.add_mul, e1]
    have h : Fin.append u r ∘ Fin.cast e.symm =
        Fin.cons (u 0) (Fin.append (Fin.tail u) r ∘ Fin.cast e1.symm) := by
      conv_lhs => rw [← Fin.cons_self_tail u, Fin.append_cons]
      funext i
      cases i using Fin.cases <;> rfl
    have a1 : t + k * t = (k + 1) * t := by ring
    have a2 : t + K * t = (K + 1) * t := by ring
    rw [h, groupWord_succ u a1, groupWord_succ _ a2, Fin.cons_zero, Fin.tail_cons, ← ih e1 e2]
    have as := tensorPowIso_assoc Y a1 e' e2 a2
    calc
      _ = (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (u 0 ⊗ₘ groupWord (Fin.tail u))) ⊗ₘ groupWord r) ≫
            (tensorPowIso Y a1).hom ▷ _ ≫ (tensorPowIso Y e').hom := by
        simp only [← Category.assoc, tensorHom_comp_whiskerRight]
      _ = _ := by rw [as]; monoidal

private theorem tensorPowIso_eqToHom {Y : C} {p q q' M M' : ℕ} (hq : q = q') (hM : M = M')
    (e : p + q = M) (e' : p + q' = M') (f : 𝟙_ C ⟶ tensorPow Y p) (g : 𝟙_ C ⟶ tensorPow Y q) :
    (f ⊗ₘ (g ≫ eqToHom (by rw [hq]))) ≫ (tensorPowIso Y e').hom =
      (f ⊗ₘ g) ≫ (tensorPowIso Y e).hom ≫ eqToHom (by rw [hM]) := by
  subst hq hM; simp

private theorem groupWord_groupWord (Y : C) (s a : ℕ) :
    ∀ (n : ℕ) (h : Fin n → Fin a → (𝟙_ C ⟶ tensorPow Y s)),
    groupWord (fun p ↦ groupWord (h p)) =
      groupWord (fun i : Fin (n * a) ↦ h i.divNat i.modNat) ≫ eqToHom (by rw [Nat.mul_assoc]) := by
  intro n
  induction n with
  | zero =>
    intro h
    have key : ∀ {t z : ℕ} (hz : z = 0) (w : Fin z → (𝟙_ C ⟶ tensorPow Y t)),
        groupWord w = eqToHom (by rw [hz, Nat.zero_mul]; rfl) := by
      rintro t z rfl w
      rw [groupWord, blockPowerIso_zero]; exact Category.id_comp _
    exact (key rfl _).trans (by rw [key (Nat.zero_mul a), eqToHom_trans])
  | succ n ih =>
    intro h
    have e1 : a * s + n * (a * s) = (n + 1) * (a * s) := by ring
    have e2 : a + n * a = (n + 1) * a := by ring
    have e3 : a * s + n * a * s = (n + 1) * a * s := by ring
    have hi : (fun i : Fin ((n + 1) * a) ↦ h i.divNat i.modNat) =
        Fin.append (h 0) (fun i : Fin (n * a) ↦ h i.divNat.succ i.modNat) ∘ Fin.cast e2.symm := by
      funext i
      obtain ⟨j, rfl⟩ : ∃ j, i = Fin.cast e2 j := ⟨Fin.cast e2.symm i, by simp⟩
      rw [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
      · rw [Fin.append_left]
        exact congrArg₂ h (Fin.ext (Nat.div_eq_of_lt j.isLt)) (Fin.ext (Nat.mod_eq_of_lt j.isLt))
      · have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact absurd j.isLt (by simp))
        rw [Fin.append_right]
        exact congrArg₂ h (Fin.ext (Nat.add_div_left _ ha)) (Fin.ext (Nat.add_mod_left _ _))
    rw [groupWord_succ _ e1, hi, ← groupWord_append e2 e3]
    have ih' := ih (fun p ↦ h p.succ)
    change (λ_ (𝟙_ C)).inv ≫
      (groupWord (h 0) ⊗ₘ groupWord (fun p : Fin n ↦ groupWord (h p.succ))) ≫ _ = _
    rw [ih', tensorPowIso_eqToHom (Nat.mul_assoc n a s) (Nat.mul_assoc (n + 1) a s) e3 e1]
    simp only [Category.assoc]

/-- Words of a family are words of morphisms.
`module: group-words.letters` -/
theorem unitWord_id_comp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X : C} {ι : Type*} (b : ι → (𝟙_ C ⟶ X)) (M : ℕ) (w : Fin M → ι) :
    unitWord id M (fun i ↦ b (w i)) = unitWord b M w := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [unitWord_succ, unitWord_succ]
    exact congrArg (fun f ↦ (λ_ (𝟙_ C)).inv ≫ (b (w 0) ⊗ₘ f)) (ih (Fin.tail w))

/-- The regrouped word of a concatenation is the product of the regrouped words.
`module: group-words.append` -/
theorem unitWord_append_blockPowerIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {Y : C} {t k n K : ℕ} (e : k + n = K) (e' : k * t + n * t = K * t)
    (u : Fin k → (𝟙_ C ⟶ tensorPow Y t)) (r : Fin n → (𝟙_ C ⟶ tensorPow Y t)) :
    (λ_ (𝟙_ C)).inv ≫ ((unitWord id k u ≫ (blockPowerIso Y t k).hom) ⊗ₘ
        (unitWord id n r ≫ (blockPowerIso Y t n).hom)) ≫ (tensorPowIso Y e').hom =
      unitWord id K (Fin.append u r ∘ Fin.cast e.symm) ≫ (blockPowerIso Y t K).hom :=
  groupWord_append e e' u r

/-- Regrouping in two steps agrees with regrouping in one step.
`module: group-words.regroup` -/
theorem unitWord_unitWord_blockPowerIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (Y : C) (s a n : ℕ) (h : Fin n → Fin a → (𝟙_ C ⟶ tensorPow Y s)) :
    unitWord id n (fun p ↦ unitWord id a (h p) ≫ (blockPowerIso Y s a).hom) ≫
        (blockPowerIso Y (a * s) n).hom =
      (unitWord id (n * a) (fun i ↦ h i.divNat i.modNat) ≫ (blockPowerIso Y s (n * a)).hom) ≫
        eqToHom (by rw [Nat.mul_assoc]) :=
  groupWord_groupWord Y s a n h

namespace Center

/-! ### Insertion of vacancies -/

omit [MonoidalCategory C] in
private theorem eqToHom_comp_eqToHom_comp {X Z W : C} (h : X = Z) (h' : Z = X) (f : X ⟶ W) :
    eqToHom h ≫ eqToHom h' ≫ f = f := by
  subst h; simp

private theorem coarse_step (Y : C) {A B D A' B' D' : C} {r : A ⊗ B ⟶ D} {r' : A' ⊗ B' ⟶ D'}
    {f : A ⟶ A'} {g : B ⟶ B'} {k : D ⟶ D'} (h : r ≫ k = (f ⊗ₘ g) ≫ r') :
    ((α_ Y A B).hom ≫ Y ◁ r) ≫ Y ◁ k = (Y ◁ f ⊗ₘ g) ≫ (α_ Y A' B').hom ≫ Y ◁ r' := by
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h]
  monoidal

private theorem detail_step {Y : C} (i : 𝟙_ C ⟶ Y) {A B D A' B' D' : C} {r : A ⊗ B ⟶ D}
    {r' : A' ⊗ B' ⟶ D'} {f : A ⟶ A'} {g : B ⟶ B'} {k : D ⟶ D'} (h : r ≫ k = (f ⊗ₘ g) ≫ r') :
    r ≫ (λ_ D).inv ≫ (i ⊗ₘ k) =
      (((λ_ A).inv ≫ (i ⊗ₘ f)) ⊗ₘ g) ≫ (α_ Y A' B').hom ≫ Y ◁ r' := by
  rw [leftUnitor_inv_naturality_assoc, whiskerLeft_comp_tensorHom, h]
  monoidal

private theorem detailInsertion_nil (Y : C) (i : 𝟙_ C ⟶ Y) (hM : ([] : List Bool).length = 0)
    (hN : ([] : List Bool).count true = 0) : detailInsertion Y i [] hM hN = 𝟙 (𝟙_ C) := by
  change 𝟙 _ ≫ 𝟙 (𝟙_ C) ≫ 𝟙 _ = 𝟙 (𝟙_ C)
  simp

private theorem detailInsertion_true (Y : C) (i : 𝟙_ C ⟶ Y) {u : List Bool} {M N : ℕ}
    (hM : u.length = M) (hN : u.count true = N) (hM' : (true :: u).length = M + 1)
    (hN' : (true :: u).count true = N + 1) :
    detailInsertion Y i (true :: u) hM' hN' = Y ◁ detailInsertion Y i u hM hN := by
  subst hM hN
  have h : detailInsertion Y i u rfl rfl = insertAux Y i u := by simp [detailInsertion]
  rw [h, detailInsertion, insertAux, eqToHom_refl, Category.comp_id]
  exact eqToHom_comp_eqToHom_comp _ _ _

private theorem detailInsertion_false (Y : C) (i : 𝟙_ C ⟶ Y) {u : List Bool} {M N : ℕ}
    (hM : u.length = M) (hN : u.count true = N) (hM' : (false :: u).length = M + 1)
    (hN' : (false :: u).count true = N) :
    detailInsertion Y i (false :: u) hM' hN' =
      (λ_ _).inv ≫ (i ⊗ₘ detailInsertion Y i u hM hN) := by
  subst hM hN
  have h : detailInsertion Y i u rfl rfl = insertAux Y i u := by simp [detailInsertion]
  rw [h, detailInsertion, insertAux, eqToHom_refl, Category.comp_id, tensorHom_def]
  exact eqToHom_comp_eqToHom_comp _ _ _

/-- Insertion at a concatenation of two masks is the product of the two insertions.
Auxiliary to `module: group-words.insertion`. -/
theorem detailInsertion_append (Y : C) (i : 𝟙_ C ⟶ Y) (u w : List Bool) {c t c' t' M N : ℕ}
    (hc : u.length = c) (ht : u.count true = t) (hc' : w.length = c') (ht' : w.count true = t')
    (hM : (u ++ w).length = M) (hN : (u ++ w).count true = N) (eN : t + t' = N)
    (eM : c + c' = M) :
    (tensorPowIso Y eN).hom ≫ detailInsertion Y i (u ++ w) hM hN =
      (detailInsertion Y i u hc ht ⊗ₘ detailInsertion Y i w hc' ht') ≫ (tensorPowIso Y eM).hom := by
  induction u generalizing c t M N with
  | nil =>
    obtain rfl : c = 0 := hc.symm
    obtain rfl : t = 0 := ht.symm
    obtain rfl : t' = N := by omega
    obtain rfl : c' = M := by omega
    rw [detailInsertion_nil, tensorPowIso_zero, tensorPowIso_zero]
    change (λ_ _).hom ≫ detailInsertion Y i w hc' ht' =
      (𝟙 (𝟙_ C) ⊗ₘ detailInsertion Y i w hc' ht') ≫ (λ_ _).hom
    rw [id_tensorHom, leftUnitor_naturality]
  | cons b u ih =>
    obtain ⟨c, rfl⟩ : ∃ k, c = k + 1 := ⟨u.length, by simpa using hc.symm⟩
    obtain ⟨M, rfl⟩ : ∃ k, M = k + 1 := ⟨c + c', by omega⟩
    have hc₀ : u.length = c := by simpa using hc
    have eM₀ : c + c' = M := by omega
    have hM₀ : (u ++ w).length = M := by simpa using hM
    cases b with
    | true =>
      obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨u.count true, by simpa using ht.symm⟩
      obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨t + t', by omega⟩
      have ht₀ : u.count true = t := by simpa using ht
      have eN₀ : t + t' = N := by omega
      have hN₀ : (u ++ w).count true = N := by simpa using hN
      have ih' := ih hc₀ ht₀ hM₀ hN₀ eN₀ eM₀
      rw [detailInsertion_true Y i hc₀ ht₀, tensorPowIso_succ_hom Y eM eM₀,
        tensorPowIso_succ_hom Y eN eN₀]
      change (_ ≫ _) ≫ detailInsertion Y i (true :: (u ++ w)) hM hN = _
      rw [detailInsertion_true Y i hM₀ hN₀]
      exact coarse_step Y ih'
    | false =>
      have ht₀ : u.count true = t := by simpa using ht
      have hN₀ : (u ++ w).count true = N := by simpa using hN
      have ih' := ih hc₀ ht₀ hM₀ hN₀ eN eM₀
      rw [detailInsertion_false Y i hc₀ ht₀, tensorPowIso_succ_hom Y eM eM₀]
      change _ ≫ detailInsertion Y i (false :: (u ++ w)) hM hN = _
      rw [detailInsertion_false Y i hM₀ hN₀]
      exact detail_step i ih'

private theorem groupWord_detailInsertion (Y : C) (i : 𝟙_ C ⟶ Y) {t c : ℕ} (u : List Bool)
    (hc : u.length = c) (ht : u.count true = t) : ∀ (n : ℕ)
    (hM : (List.replicate n u).flatten.length = n * c)
    (hN : (List.replicate n u).flatten.count true = n * t) (h : Fin n → (𝟙_ C ⟶ tensorPow Y t)),
    groupWord h ≫ detailInsertion Y i (List.replicate n u).flatten hM hN =
      groupWord fun p ↦ h p ≫ detailInsertion Y i u hc ht := by
  intro n
  induction n with
  | zero =>
    intro hM hN h
    have key : ∀ {a b : ℕ} (ha : a = 0) (hb : b = 0) (hM : ([] : List Bool).length = b)
        (hN : ([] : List Bool).count true = a), eqToHom (by rw [ha]; rfl) ≫
          detailInsertion Y i [] hM hN = (eqToHom (by rw [hb]; rfl) : 𝟙_ C ⟶ tensorPow Y b) := by
      rintro a b rfl rfl hM hN
      rw [detailInsertion_nil]; exact Category.comp_id _
    have hw {t : ℕ} (w : Fin 0 → (𝟙_ C ⟶ tensorPow Y t)) :
        groupWord w = eqToHom (by rw [Nat.zero_mul]; rfl) := by
      rw [groupWord, blockPowerIso_zero]; exact Category.id_comp _
    rw [hw, hw]
    exact key (Nat.zero_mul t) (Nat.zero_mul c) hM hN
  | succ n ih =>
    intro hM hN h
    have eN : t + n * t = (n + 1) * t := by ring
    have eM : c + n * c = (n + 1) * c := by ring
    have hM₀ : (List.replicate n u).flatten.length = n * c := by simp [hc]
    have hN₀ : (List.replicate n u).flatten.count true = n * t := by simp [List.count_flatten, ht]
    have hi := detailInsertion_append Y i u (List.replicate n u).flatten hc ht hM₀ hN₀ hM hN eN eM
    rw [groupWord_succ h eN, groupWord_succ _ eM, Category.assoc, Category.assoc]
    change _ ≫ _ ≫ (tensorPowIso Y eN).hom ≫
      detailInsertion Y i (u ++ (List.replicate n u).flatten) hM hN = _
    rw [hi, tensorHom_comp_tensorHom_assoc, ih hM₀ hN₀]
    rfl

/-- Insertion at the repeated mask acts group by group. `module: group-words.insertion` -/
theorem unitWord_blockPowerIso_detailInsertion {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (Y : C) (i : 𝟙_ C ⟶ Y) {t c n N M : ℕ} (u : List Bool) (hc : u.length = c)
    (ht : u.count true = t) (hM : (List.replicate n u).flatten.length = M)
    (hN : (List.replicate n u).flatten.count true = N) (eN : n * t = N) (eM : n * c = M)
    (h : Fin n → (𝟙_ C ⟶ tensorPow Y t)) :
    (unitWord id n h ≫ (blockPowerIso Y t n).hom) ≫ eqToHom (by rw [eN]) ≫
        detailInsertion Y i (List.replicate n u).flatten hM hN =
      (unitWord id n (fun p ↦ h p ≫ detailInsertion Y i u hc ht) ≫ (blockPowerIso Y c n).hom) ≫
        eqToHom (by rw [eM]) := by
  subst eN eM
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact groupWord_detailInsertion Y i u hc ht n hM hN h

end Center

end CategoryTheory
