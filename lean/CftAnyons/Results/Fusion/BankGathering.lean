/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.TensorPower

/-! # Gathering and local conjugation for slot words -/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory
open scoped DaggerCategory

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Transport

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
  [IsUnitaryFusionCategory C]

/-! The transports between the counts of a word cancel. The objects are variables here, so that no
rewriting happens inside the objects of the centre. -/

private theorem transport_left {A X Y : C} (h : A = X) (h' : X = A) (f : A ⟶ Y) (hY : Y = Y) :
    eqToHom h ≫ (eqToHom h' ≫ f) ≫ eqToHom hY = f := by
  subst h; simp

private theorem transport_right {A X Y Z : C} (hA : A = A) (a : A ⟶ X) (b : X ⟶ Y)
    (h : Y = Z) (h' : Z = Y) : eqToHom hA ≫ (a ≫ b ≫ eqToHom h) ≫ eqToHom h' = a ≫ b := by
  subst h; simp

private theorem transport_right' {A X Y Z W V : C} (hA : A = A) (a : A ⟶ X) (b : X ⟶ Y)
    (c : Y ⟶ Z) (d : Z ⟶ W) (h : W = V) (h' : V = W) :
    eqToHom hA ≫ (a ≫ b ≫ c ≫ d ≫ eqToHom h) ≫ eqToHom h' = a ≫ b ≫ c ≫ d := by
  subst h; simp

end Transport

/-- At the counts of the word itself, gathering is its recursion without transports.
`db: gathering-map` -/
theorem gather_eq_aux (D : (isUnitary C).FullSubcategory) (u : List Bool) :
    gather D u rfl rfl rfl = gatherAux D u := by
  simp [gather]

/-- Gathering a word that starts with a retained cell. `db: gathering-map` -/
theorem gather_cons_true (D : (isUnitary C).FullSubcategory) (u : List Bool)
    {M N K : ℕ} (hM : u.length = M) (hN : u.count true = N) (hK : u.count false = K) :
    gather D (true :: u) (M := M + 1) (N := N + 1) (K := K)
      (by simp [hM]) (by simp [hN]) (by simp [hK]) =
      D.obj.1 ◁ gather D u hM hN hK ≫ (α_ _ _ _).inv := by
  subst M N K
  rw [gather_eq_aux D u]
  exact transport_right _ _ _ _ _

/-- Gathering a word that starts with a detail cell. `db: gathering-map` -/
theorem gather_cons_false (D : (isUnitary C).FullSubcategory) (u : List Bool)
    {M N K : ℕ} (hM : u.length = M) (hN : u.count true = N) (hK : u.count false = K) :
    gather D (false :: u) (M := M + 1) (N := N) (K := K + 1)
      (by simp [hM]) (by simp [hN]) (by simp [hK]) =
      D.obj.1 ◁ gather D u hM hN hK ≫ (α_ _ _ _).inv ≫ (D.obj.2.β _).hom ▷ _ ≫
        (α_ _ _ _).hom := by
  subst M N K
  rw [gather_eq_aux D u]
  exact transport_right' _ _ _ _ _ _ _

section

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsUnitaryFusionCategory C]

private theorem dagger_eqToHom {X Y : C} (h : X = Y) : (eqToHom h)† = eqToHom h.symm := by
  subst Y
  simp only [eqToHom_refl, DaggerCategory.dagger_id]

private theorem unitary_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ≫ f† = 𝟙 _ ∧ f† ≫ f = 𝟙 _)
    (hg : g ≫ g† = 𝟙 _ ∧ g† ≫ g = 𝟙 _) :
    (f ≫ g) ≫ (f ≫ g)† = 𝟙 _ ∧ (f ≫ g)† ≫ (f ≫ g) = 𝟙 _ := by
  simp only [DaggerCategory.dagger_comp, Category.assoc,
    ← Category.assoc g g†, hg.1, Category.id_comp, hf.1,
    ← Category.assoc f† f, hf.2, hg.2, and_self]

private theorem unitary_of_iso {X Y : C} {f : X ≅ Y} (hf : f.IsUnitary) :
    f.hom ≫ f.hom† = 𝟙 _ ∧ f.hom† ≫ f.hom = 𝟙 _ := by
  simp only [hf.dagger_hom, Iso.hom_inv_id, Iso.inv_hom_id, and_self]

end

private theorem gatherAux_unitary (D : (isUnitary C).FullSubcategory) (u : List Bool) :
    gatherAux D u ≫ (gatherAux D u)† = 𝟙 _ ∧ (gatherAux D u)† ≫ gatherAux D u = 𝟙 _ := by
  induction u with
  | nil => exact unitary_of_iso (DaggerMonoidal.leftUnitor_isUnitary (𝟙_ C)).symm
  | cons b u ih =>
    have hw : (D.obj.1 ◁ gatherAux D u) ≫ (D.obj.1 ◁ gatherAux D u)† = 𝟙 _ ∧
        (D.obj.1 ◁ gatherAux D u)† ≫ (D.obj.1 ◁ gatherAux D u) = 𝟙 _ := by
      simp only [DaggerMonoidal.dagger_whiskerLeft, ← whiskerLeft_comp, ih.1, ih.2,
        whiskerLeft_id, and_self]
    have hc {X Y : C} (h : X = Y) :
        eqToHom h ≫ (eqToHom h)† = 𝟙 _ ∧ (eqToHom h)† ≫ eqToHom h = 𝟙 _ := by
      simp only [dagger_eqToHom, eqToHom_trans, eqToHom_refl, and_self]
    cases b
    · simp only [gatherAux]
      exact unitary_comp hw (unitary_comp
        (unitary_of_iso (DaggerMonoidal.associator_isUnitary _ _ _).symm)
        (unitary_comp (unitary_of_iso ((D.property _).whiskerRight _))
          (unitary_comp (unitary_of_iso (DaggerMonoidal.associator_isUnitary _ _ _)) (hc _))))
    · simp only [gatherAux]
      exact unitary_comp hw (unitary_comp
        (unitary_of_iso (DaggerMonoidal.associator_isUnitary _ _ _).symm) (hc _))

/-- The dagger of the gathering map is a two-sided inverse.
`module: bank-gathering.unitary` -/
theorem gather_unitary (D : (Center.isUnitary C).FullSubcategory) (u : List Bool) {M N K : ℕ}
    (hM : u.length = M) (hN : u.count true = N) (hK : u.count false = K) :
    gather D u hM hN hK ≫ (gather D u hM hN hK)† = 𝟙 _ ∧
      (gather D u hM hN hK)† ≫ gather D u hM hN hK = 𝟙 _ := by
  subst M N K
  simpa only [gather_eq_aux] using gatherAux_unitary D u

private theorem detailPowIso_zero (D : (isUnitary C).FullSubcategory) (k : ℕ) :
    (tensorPowIso D (Nat.zero_add k)).hom.hom.f = (λ_ (tensorPow D k).obj.1).hom := by
  rw [tensorPowIso_zero]
  rfl

private theorem detailPowIso_succ (D : (isUnitary C).FullSubcategory) {k l K : ℕ}
    (h : k + 1 + l = K + 1) (h' : k + l = K) :
    (tensorPowIso D h).hom.hom.f =
      (α_ D.obj.1 (tensorPow D k).obj.1 (tensorPow D l).obj.1).hom ≫
        D.obj.1 ◁ (tensorPowIso D h').hom.hom.f := rfl

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem slide_detail {Y L L' A A' B B' P Q : C}
    (e : HalfBraiding Y) (b : HalfBraiding B) (g : L ⟶ A ⊗ B) (g' : L' ⟶ A' ⊗ B')
    (r : A ⊗ A' ⟶ P) (s : B ⊗ B' ⟶ Q) :
    (α_ Y L L').hom ≫ Y ◁ ((g ⊗ₘ g') ⊗≫ A ◁ (b.β A').hom ▷ B' ⊗≫ (r ⊗ₘ s)) ⊗≫
      (e.β P).hom ▷ Q ⊗≫ 𝟙 (P ⊗ (Y ⊗ Q)) =
    ((Y ◁ g ⊗≫ (e.β A).hom ▷ B ⊗≫ 𝟙 (A ⊗ (Y ⊗ B))) ⊗ₘ g') ⊗≫
      A ◁ (Y ◁ (b.β A').hom ⊗≫ (e.β A').hom ▷ B) ▷ B' ⊗≫
        (r ⊗ₘ ((α_ Y B B').hom ≫ Y ◁ s)) := by
  have hg :
      ((Y ◁ g ⊗≫ (e.β A).hom ▷ B ⊗≫ 𝟙 (A ⊗ (Y ⊗ B))) ⊗ₘ g') =
        ((Y ◁ g) ⊗ₘ g') ≫
          ((α_ Y A B).inv ≫ (e.β A).hom ▷ B ≫ (α_ A Y B).hom) ▷ (A' ⊗ B') := by
    rw [tensorHom_comp_whiskerRight]
    congr 1
    monoidal
  calc
    (α_ Y L L').hom ≫ Y ◁ ((g ⊗ₘ g') ⊗≫ A ◁ (b.β A').hom ▷ B' ⊗≫ (r ⊗ₘ s)) ⊗≫
        (e.β P).hom ▷ Q ⊗≫ 𝟙 (P ⊗ (Y ⊗ Q)) =
      (α_ Y L L').hom ≫ Y ◁ (g ⊗ₘ g') ⊗≫ Y ◁ A ◁ (b.β A').hom ▷ B' ⊗≫
        ((Y ◁ r ≫ (e.β P).hom) ⊗ₘ s) ⊗≫ 𝟙 _ := by
      rw [tensorHom_def' r s, tensorHom_def' (Y ◁ r ≫ (e.β P).hom) s, comp_whiskerRight]
      monoidal
    _ = (α_ Y L L').hom ≫ Y ◁ (g ⊗ₘ g') ⊗≫ Y ◁ A ◁ (b.β A').hom ▷ B' ⊗≫
        (e.β (A ⊗ A')).hom ▷ (B ⊗ B') ⊗≫
        (r ⊗ₘ ((α_ Y B B').hom ≫ Y ◁ s)) := by
      rw [e.naturality, tensorHom_def ((e.β (A ⊗ A')).hom ≫ r ▷ Y) s, comp_whiskerRight,
        tensorHom_def r ((α_ Y B B').hom ≫ Y ◁ s)]
      monoidal
    _ = (α_ Y L L').hom ≫ Y ◁ (g ⊗ₘ g') ⊗≫ ((Y ⊗ A) ◁ (b.β A').hom ≫
        (e.β A).hom ▷ (A' ⊗ B)) ▷ B' ⊗≫
        A ◁ (e.β A').hom ▷ B ▷ B' ⊗≫ (r ⊗ₘ ((α_ Y B B').hom ≫ Y ◁ s)) := by
      rw [e.monoidal]
      monoidal
    _ = (α_ Y L L').hom ≫ Y ◁ (g ⊗ₘ g') ⊗≫ (((e.β A).hom ▷ (B ⊗ A')) ≫
        (A ⊗ Y) ◁ (b.β A').hom) ▷ B' ⊗≫
        A ◁ (e.β A').hom ▷ B ▷ B' ⊗≫ (r ⊗ₘ ((α_ Y B B').hom ≫ Y ◁ s)) := by
      rw [whisker_exchange (e.β A).hom (b.β A').hom]
    _ = ((Y ◁ g ⊗≫ (e.β A).hom ▷ B ⊗≫ 𝟙 (A ⊗ (Y ⊗ B))) ⊗ₘ g') ⊗≫
        A ◁ (Y ◁ (b.β A').hom ⊗≫ (e.β A').hom ▷ B) ▷ B' ⊗≫
          (r ⊗ₘ ((α_ Y B B').hom ≫ Y ◁ s)) := by
      rw [hg]
      monoidal

private theorem gather_split (D : (isUnitary C).FullSubcategory) (u v : List Bool)
    {m n k M N K : ℕ} (hm : u.length = m) (hn : u.count true = n) (hk : u.count false = k)
    (hM : m + v.length = M) (hN : n + v.count true = N) (hK : k + v.count false = K) :
    (tensorPowIso D.obj.1 hM).hom ≫
      gather D (u ++ v) (by simp [hm, hM]) (by simp [hn, hN]) (by simp [hk, hK]) =
    (gather D u hm hn hk ⊗ₘ gather D v rfl rfl rfl) ⊗≫
      tensorPow D.obj.1 n ◁
        ((tensorPow D k).obj.2.β (tensorPow D.obj.1 (v.count true))).hom ▷
          (tensorPow D (v.count false)).obj.1 ⊗≫
      ((tensorPowIso D.obj.1 hN).hom ⊗ₘ
        (𝟙 ((tensorPow D k).obj.1 ⊗ (tensorPow D (v.count false)).obj.1) ≫
          (tensorPowIso D hK).hom.hom.f)) := by
  induction u generalizing m n k M N K with
  | nil =>
    subst m n k
    obtain rfl : v.length = M := by simpa using hM
    obtain rfl : v.count true = N := by simpa using hN
    obtain rfl : v.count false = K := by simpa using hK
    simp only [List.length_nil, List.count_nil, List.nil_append, gather_eq_aux]
    erw [gather_eq_aux D [], gatherAux, detailPowIso_zero, tensorPowIso_zero, tensorPowIso_zero]
    have hb : ((tensorPow D 0).obj.2.β (tensorPow D.obj.1 (v.count true))).hom =
        (λ_ (tensorPow D.obj.1 (v.count true))).hom ≫ (ρ_ _).inv := rfl
    rw [hb]
    erw [Category.id_comp]
    monoidal
  | cons b u ih =>
    cases b
    · obtain rfl : u.length + 1 = m := hm
      obtain rfl : u.count true = n := by simpa using hn
      obtain rfl : u.count false + 1 = k := by simpa using hk
      obtain rfl : (u.length + v.length) + 1 = M := by omega
      obtain rfl : u.count true + v.count true = N := hN
      obtain rfl : (u.count false + v.count false) + 1 = K := by omega
      erw [gather_cons_false D (u ++ v) (List.length_append ..)
        (List.count_append ..) (List.count_append ..), gather_cons_false D u rfl rfl rfl,
        tensorPowIso_succ_hom _ hM rfl, detailPowIso_succ _ hK rfl]
      erw [Category.assoc, ← whiskerLeft_comp_assoc, ih rfl rfl rfl rfl rfl rfl]
      have hb : ((tensorPow D (u.count false + 1)).obj.2.β
          (tensorPow D.obj.1 (v.count true))).hom =
          (α_ _ _ _).hom ≫ D.obj.1 ◁ ((tensorPow D (u.count false)).obj.2.β _).hom ≫
            (α_ _ _ _).inv ≫ (D.obj.2.β _).hom ▷ (tensorPow D (u.count false)).obj.1 ≫
              (α_ _ _ _).hom := rfl
      rw [hb]
      erw [Category.id_comp]
      let g := gather D u rfl rfl rfl
      let g' := gather D v rfl rfl rfl
      let r := (tensorPowIso D.obj.1 (rfl : u.count true + v.count true = _)).hom
      let s := (tensorPowIso D (rfl : u.count false + v.count false = _)).hom.hom.f
      have hslide := slide_detail D.obj.2 (tensorPow D (u.count false)).obj.2 g g' r s
      refine Eq.trans ?_ (hslide.trans ?_)
      · dsimp only [g, g', r, s]
        monoidal
      · dsimp only [g, g', r, s]
        monoidal
    · obtain rfl : u.length + 1 = m := hm
      obtain rfl : u.count true + 1 = n := by simpa using hn
      obtain rfl : u.count false = k := by simpa using hk
      obtain rfl : (u.length + v.length) + 1 = M := by omega
      obtain rfl : (u.count true + v.count true) + 1 = N := by omega
      obtain rfl : u.count false + v.count false = K := hK
      erw [gather_cons_true D (u ++ v) (List.length_append ..)
        (List.count_append ..) (List.count_append ..), gather_cons_true D u rfl rfl rfl,
        tensorPowIso_succ_hom _ hM rfl, tensorPowIso_succ_hom _ hN rfl]
      erw [Category.assoc, ← whiskerLeft_comp_assoc, ih rfl rfl rfl rfl rfl rfl]
      monoidal

/-- Gathering a concatenation gathers its two blocks and then slides the first detail block
past the second retained block. `module: bank-gathering.slide` -/
theorem gather_append (D : (Center.isUnitary C).FullSubcategory) (u v : List Bool) {M N K : ℕ}
    (hM : u.length + v.length = M) (hN : u.count true + v.count true = N)
    (hK : u.count false + v.count false = K) :
    gather D (u ++ v) (by rw [List.length_append, hM]) (by rw [List.count_append, hN])
        (by rw [List.count_append, hK]) =
      (tensorPowIso D.obj.1 hM).inv ≫ (gather D u rfl rfl rfl ⊗ₘ gather D v rfl rfl rfl) ⊗≫
        tensorPow D.obj.1 (u.count true) ◁
          ((tensorPow D (u.count false)).obj.2.β (tensorPow D.obj.1 (v.count true))).hom ▷
            (tensorPow D (v.count false)).obj.1 ⊗≫
        ((tensorPowIso D.obj.1 hN).hom ⊗ₘ
          (𝟙 ((tensorPow D (u.count false)).obj.1 ⊗ (tensorPow D (v.count false)).obj.1) ≫
            (tensorPowIso D hK).hom.hom.f)) := by
  rw [← cancel_epi (tensorPowIso D.obj.1 hM).hom]
  simpa only [Iso.hom_inv_id_assoc] using gather_split D u v rfl rfl rfl hM hN hK

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem insert_eq_aux (Y : C) (i : 𝟙_ C ⟶ Y) (u : List Bool) :
    detailInsertion Y i u rfl rfl = insertAux Y i u := by
  simp [detailInsertion]

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem insert_cons_true (Y : C) (i : 𝟙_ C ⟶ Y)
    (u : List Bool) {M N : ℕ} (hM : u.length = M) (hN : u.count true = N) :
    detailInsertion Y i (true :: u) (M := M + 1) (N := N + 1)
      (by simp [hM]) (by simp [hN]) = Y ◁ detailInsertion Y i u hM hN := by
  subst M N
  rw [insert_eq_aux Y i u]
  exact transport_left _ _ _ _

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem insert_cons_false (Y : C) (i : 𝟙_ C ⟶ Y)
    (u : List Bool) {M N : ℕ} (hM : u.length = M) (hN : u.count true = N) :
    detailInsertion Y i (false :: u) (M := M + 1) (N := N)
      (by simp [hM]) (by simp [hN]) =
      (λ_ _).inv ≫ i ▷ _ ≫ Y ◁ detailInsertion Y i u hM hN := by
  subst M N
  rw [insert_eq_aux Y i u]
  exact transport_left _ _ _ _

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem vacancy_slide {Z : Center C} (i : 𝟙_ (Center C) ⟶ Z) {A B : C}
    (p : 𝟙_ C ⟶ B) :
    (λ_ A).inv ≫ i.f ▷ A ≫ Z.1 ◁ ((ρ_ A).inv ≫ A ◁ p) ⊗≫
      (Z.2.β A).hom ▷ B ⊗≫ 𝟙 (A ⊗ (Z.1 ⊗ B)) =
    (ρ_ A).inv ≫ A ◁ ((λ_ (𝟙_ C)).inv ≫ (i.f ⊗ₘ p)) := by
  let j : 𝟙_ C ⟶ Z.1 := i.f
  have hj : j ▷ A ≫ (Z.2.β A).hom = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ j := by
    exact (i.comm A).trans (Category.assoc _ _ _)
  calc
    _ = (λ_ A).inv ⊗≫ (j ▷ A) ▷ (𝟙_ C) ≫
        (Z.1 ⊗ A) ◁ p ≫ (Z.2.β A).hom ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = (λ_ A).inv ⊗≫ ((j ▷ A) ≫ (Z.2.β A).hom) ▷ (𝟙_ C) ⊗≫
        (A ⊗ Z.1) ◁ p ⊗≫ 𝟙 _ := by
      simp only [monoidalComp, Category.assoc, comp_whiskerRight]
      erw [whisker_exchange_assoc (Z.2.β A).hom p]
      monoidal
    _ = _ := by
      rw [hj]
      change _ = (ρ_ A).inv ≫ A ◁ ((λ_ (𝟙_ C)).inv ≫ (j ⊗ₘ p))
      rw [tensorHom_def j p]
      monoidal

/-- Gathering after detail insertion puts the vacancy power to the right of the retained slots.
`module: bank-gathering.vacuum_slice` -/
theorem detailInsertion_gather (D : (Center.isUnitary C).FullSubcategory)
    (i : 𝟙_ (Center C) ⟶ D.obj) (u : List Bool) {M N K : ℕ}
    (hM : u.length = M) (hN : u.count true = N) (hK : u.count false = K) :
    detailInsertion D.obj.1 i.f u hM hN ≫ gather D u hM hN hK =
      (ρ_ _).inv ≫ tensorPow D.obj.1 N ◁ (vacancyPow D i K).f := by
  induction u generalizing M N K with
  | nil =>
    subst M N K
    refine (congrArg₂ (· ≫ ·) (insert_eq_aux D.obj.1 i.f []) (gather_eq_aux D [])).trans ?_
    change 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ 𝟙 (𝟙_ C)
    monoidal
  | cons b u ih =>
    cases b
    · obtain rfl : u.length + 1 = M := hM
      obtain rfl : u.count true = N := by simpa using hN
      obtain rfl : u.count false + 1 = K := by simpa using hK
      erw [insert_cons_false D.obj.1 i.f u rfl rfl, gather_cons_false D u rfl rfl rfl]
      erw [Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc, ih rfl rfl rfl]
      let p := (vacancyPow D i (u.count false)).f
      refine Eq.trans ?_ ((vacancy_slide i p).trans ?_)
      · dsimp only [p]
        monoidal
      · erw [vacancyPow, comp_f, tensor_f, leftUnitor_inv_f]
        rfl
    · obtain rfl : u.length + 1 = M := hM
      obtain rfl : u.count true + 1 = N := by simpa using hN
      obtain rfl : u.count false = K := by simpa using hK
      erw [insert_cons_true D.obj.1 i.f u rfl rfl, gather_cons_true D u rfl rfl rfl,
        ← whiskerLeft_comp_assoc, ih rfl rfl rfl]
      monoidal

omit [Preadditive C] [Linear ℂ C] [IsUnitaryFusionCategory C] in
private theorem binary_conj {L L' A A' B B' M N K : C} (b : HalfBraiding B)
    (l : L ⊗ L' ≅ M) (r : A ⊗ A' ≅ N) (s : B ⊗ B' ⟶ K)
    (gu : L ⟶ A ⊗ B) (gv : L' ⟶ A' ⊗ B') (g : M ⟶ N ⊗ K)
    (hgu : gu† ≫ gu = 𝟙 _) (hgv : gv† ≫ gv = 𝟙 _) (hg : g ≫ g† = 𝟙 _)
    (hs : l.hom ≫ g = (gu ⊗ₘ gv) ⊗≫ A ◁ (b.β A').hom ▷ B' ⊗≫ (r.hom ⊗ₘ s))
    (S : A ⟶ A) (T : A' ⟶ A') :
    g ≫ (r.inv ≫ (S ⊗ₘ T) ≫ r.hom) ▷ K ≫ g† =
      l.inv ≫ ((gu ≫ S ▷ B ≫ gu†) ⊗ₘ (gv ≫ T ▷ B' ≫ gv†)) ≫ l.hom := by
  let c : (A ⊗ B) ⊗ (A' ⊗ B') ⟶ (A ⊗ A') ⊗ (B ⊗ B') :=
    𝟙 _ ⊗≫ A ◁ (b.β A').hom ▷ B' ⊗≫ 𝟙 _
  have split : l.hom ≫ g = (gu ⊗ₘ gv) ≫ c ≫ (r.hom ⊗ₘ s) := hs.trans (by dsimp [c]; monoidal)
  have hc : c ≫ (S ⊗ₘ T) ▷ (B ⊗ B') = ((S ▷ B) ⊗ₘ (T ▷ B')) ≫ c := by
    calc
      _ = 𝟙 ((A ⊗ B) ⊗ (A' ⊗ B')) ⊗≫
          (S ⊗ₘ ((b.β A').hom ≫ T ▷ B)) ▷ B' ⊗≫ 𝟙 _ := by
        dsimp only [c]
        rw [tensorHom_def' S ((b.β A').hom ≫ T ▷ B), comp_whiskerRight, tensorHom_def' S T]
        monoidal
      _ = _ := by
        rw [← b.naturality T, tensorHom_def S (B ◁ T ≫ (b.β A').hom)]
        dsimp only [c]
        rw [tensorHom_def (S ▷ B) (T ▷ B')]
        monoidal
  have hr : (r.hom ⊗ₘ s) ≫ (r.inv ≫ (S ⊗ₘ T) ≫ r.hom) ▷ K =
      (S ⊗ₘ T) ▷ (B ⊗ B') ≫ (r.hom ⊗ₘ s) := by
    rw [tensorHom_comp_whiskerRight, Iso.hom_inv_id_assoc, whiskerRight_comp_tensorHom]
  have h : (gu ≫ S ▷ B ≫ gu† ⊗ₘ gv ≫ T ▷ B' ≫ gv†) ≫ l.hom ≫ g =
      (gu ≫ S ▷ B ⊗ₘ gv ≫ T ▷ B') ≫ c ≫ (r.hom ⊗ₘ s) := by
    rw [split, tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, hgu, hgv, Category.comp_id]
  rw [← cancel_epi l.hom, ← Category.assoc l.hom g, split]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hr, reassoc_of% hc]
  rw [tensorHom_comp_tensorHom_assoc, ← reassoc_of% h]
  simp only [hg, Category.comp_id]

private theorem gather_conj_append (D : (isUnitary C).FullSubcategory) (u v : List Bool)
    {m n k M N K : ℕ} (hm : v.length = m) (hn : v.count true = n) (hk : v.count false = k)
    (hM : u.length + m = M) (hN : u.count true + n = N) (hK : u.count false + k = K)
    (S : tensorPow D.obj.1 (u.count true) ⟶ tensorPow D.obj.1 (u.count true))
    (T : tensorPow D.obj.1 n ⟶ tensorPow D.obj.1 n) :
    gather D (u ++ v) (by simp [hm, hM]) (by simp [hn, hN]) (by simp [hk, hK]) ≫
      ((tensorPowIso D.obj.1 hN).inv ≫ (S ⊗ₘ T) ≫ (tensorPowIso D.obj.1 hN).hom) ▷
        (tensorPow D K).obj.1 ≫
      (gather D (u ++ v) (by simp [hm, hM]) (by simp [hn, hN]) (by simp [hk, hK]))† =
    (tensorPowIso D.obj.1 hM).inv ≫
      ((gather D u rfl rfl rfl ≫ S ▷ (tensorPow D (u.count false)).obj.1 ≫
          (gather D u rfl rfl rfl)†) ⊗ₘ
        (gather D v hm hn hk ≫ T ▷ (tensorPow D k).obj.1 ≫
          (gather D v hm hn hk)†)) ≫ (tensorPowIso D.obj.1 hM).hom := by
  subst m n k
  apply binary_conj (tensorPow D (u.count false)).obj.2 _ _ (tensorPowIso D hK).hom.hom.f
  · exact (gather_unitary D u rfl rfl rfl).2
  · exact (gather_unitary D v rfl rfl rfl).2
  · exact (gather_unitary D (u ++ v) _ _ _).1
  · have hs := gather_split D u v rfl rfl rfl hM hN hK
    erw [Category.id_comp] at hs
    exact hs

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem whiskerLeft_conj (A : C) {B B' E : C} (q : B ≅ B') (r : A ⊗ B' ≅ E)
    (f : B ⟶ B) :
    (whiskerLeftIso A q ≪≫ r).inv ≫ A ◁ f ≫ (whiskerLeftIso A q ≪≫ r).hom =
      r.inv ≫ A ◁ (q.inv ≫ f ≫ q.hom) ≫ r.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    Category.assoc, whiskerLeft_comp]

/-- Pulling a padded retained-slot endomorphism back through gathering gives the padded
pullback on the middle word. `module: bank-gathering.padding` -/
theorem gather_conj_padding (D : (Center.isUnitary C).FullSubcategory) (u v x : List Bool)
    {M N K Mv Nv Kv : ℕ} (hM : u.length + v.length + x.length = M)
    (hN : u.count true + v.count true + x.count true = N)
    (hK : u.count false + v.count false + x.count false = K)
    (hMv : v.length = Mv) (hNv : v.count true = Nv) (hKv : v.count false = Kv)
    (T : tensorPow D.obj.1 Nv ⟶ tensorPow D.obj.1 Nv) :
    gather D (u ++ v ++ x) (by simp only [List.length_append, hM])
        (by simp only [List.count_append, hN]) (by simp only [List.count_append, hK]) ≫
      ((whiskerLeftIso (tensorPow D.obj.1 (u.count true))
          (tensorPowIso D.obj.1 (rfl : Nv + x.count true = _)) ≪≫
            tensorPowIso D.obj.1 (by omega : u.count true + (Nv + x.count true) = N)).inv ≫
          tensorPow D.obj.1 (u.count true) ◁ T ▷ tensorPow D.obj.1 (x.count true) ≫
          (whiskerLeftIso (tensorPow D.obj.1 (u.count true))
            (tensorPowIso D.obj.1 (rfl : Nv + x.count true = _)) ≪≫
              tensorPowIso D.obj.1 (by omega : u.count true + (Nv + x.count true) = N)).hom) ▷
        (tensorPow D K).obj.1 ≫
      (gather D (u ++ v ++ x) (by simp only [List.length_append, hM])
        (by simp only [List.count_append, hN]) (by simp only [List.count_append, hK]))† =
    (whiskerLeftIso (tensorPow D.obj.1 u.length)
        (tensorPowIso D.obj.1 (rfl : Mv + x.length = _)) ≪≫
          tensorPowIso D.obj.1 (by omega : u.length + (Mv + x.length) = M)).inv ≫
      tensorPow D.obj.1 u.length ◁
        (gather D v hMv hNv hKv ≫ T ▷ (tensorPow D Kv).obj.1 ≫
          (gather D v hMv hNv hKv)†) ▷ tensorPow D.obj.1 x.length ≫
      (whiskerLeftIso (tensorPow D.obj.1 u.length)
        (tensorPowIso D.obj.1 (rfl : Mv + x.length = _)) ≪≫
          tensorPowIso D.obj.1 (by omega : u.length + (Mv + x.length) = M)).hom := by
  subst Mv Nv Kv
  have hw :
      gather D (M := M) (N := N) (K := K) (u ++ v ++ x)
        (by simp only [List.length_append, hM]) (by simp only [List.count_append, hN])
        (by simp only [List.count_append, hK]) =
      gather D (M := M) (N := N) (K := K) (u ++ (v ++ x))
        (by simpa only [List.length_append, Nat.add_assoc] using hM)
        (by simpa only [List.count_append, Nat.add_assoc] using hN)
        (by simpa only [List.count_append, Nat.add_assoc] using hK) := by
    congr 1
    exact List.append_assoc u v x
  rw [hw, whiskerLeft_conj, whiskerLeft_conj]
  have hMu : u.length + (v.length + x.length) = M := by omega
  have hNu : u.count true + (v.count true + x.count true) = N := by omega
  have hKu : u.count false + (v.count false + x.count false) = K := by omega
  have houter := gather_conj_append D u (v ++ x) (List.length_append ..)
    (List.count_append ..) (List.count_append ..) hMu hNu hKu
    (𝟙 _) ((tensorPowIso D.obj.1 rfl).inv ≫ T ▷ tensorPow D.obj.1 (x.count true) ≫
      (tensorPowIso D.obj.1 rfl).hom)
  rw [id_tensorHom] at houter
  erw [houter]
  have hinner := gather_conj_append D v x rfl rfl rfl rfl rfl rfl T (𝟙 _)
  rw [tensorHom_id] at hinner
  erw [hinner]
  simp only [id_whiskerRight, Category.id_comp,
    (gather_unitary D u rfl rfl rfl).1, (gather_unitary D x rfl rfl rfl).1,
    id_tensorHom, tensorHom_id]

end CategoryTheory.Center
