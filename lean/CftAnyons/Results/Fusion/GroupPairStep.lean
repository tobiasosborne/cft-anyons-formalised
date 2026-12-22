/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.ForMathlib.FinRotatePow
public import CftAnyons.Results.Fusion.BlockGate
public import CftAnyons.Results.Fusion.GroupCode
public import CftAnyons.Results.Fusion.GroupWords
public import CftAnyons.Results.Fusion.PairUnitary

/-!
# The pair step of the refinement circuit on the ring

After the insertion of the vacancies, one unitary per parent acts on the `2s` sites of its two
children. The product of these unitaries carries the group code of the parents to the group code of
the children, along the product of the parent isometries of a refinement circuit.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open scoped InnerProductSpace DaggerCategory

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-! ### Regrouped words in the neutral ring space -/

/-- The regrouped word of `N` maps into `Y^c`, as a vector of the neutral ring of `M = N * c`
sites. -/
private noncomputable def ringWord {Y : C} {N c M : ℕ} (e : N * c = M)
    (h : Fin N → (𝟙_ C ⟶ tensorPow Y c)) : NeutralRing C Y M :=
  ((unitWord id N h ≫ (blockPowerIso Y c N).hom) ≫ eqToHom (by rw [e]) : 𝟙_ C ⟶ tensorPow Y M)

private theorem ringWord_rfl {Y : C} {N c : ℕ} (h : Fin N → (𝟙_ C ⟶ tensorPow Y c)) :
    ringWord rfl h = (unitWord id N h ≫ (blockPowerIso Y c N).hom : 𝟙_ C ⟶ tensorPow Y (N * c)) :=
  Category.comp_id _

private theorem tensor_sum {X Z : C} {J K : Type*} [Fintype J] [Fintype K] (f : J → (𝟙_ C ⟶ X))
    (h : K → (𝟙_ C ⟶ Z)) : (λ_ (𝟙_ C)).inv ≫ ((∑ j, f j) ⊗ₘ ∑ k, h k) =
      ∑ j, ∑ k, (λ_ (𝟙_ C)).inv ≫ (f j ⊗ₘ h k) := by
  simp only [tensorHom_def, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]
  exact Finset.sum_comm

private theorem smul_tensor_smul {X Z : C} (a b : ℂ) (f : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ Z) :
    (λ_ (𝟙_ C)).inv ≫ ((a • f) ⊗ₘ (b • h)) = (a * b) • ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ h)) := by
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

/-- A word is linear in every letter: the word of sums is the sum of the words. -/
private theorem unitWord_sum {X : C} {J : Type*} [Fintype J] (k : J → (𝟙_ C ⟶ X)) :
    ∀ (N : ℕ) (a : Fin N → J → ℂ), unitWord id N (fun p ↦ ∑ z, a p z • k z) =
      ∑ z : Fin N → J, (∏ p, a p (z p)) • unitWord id N fun p ↦ k (z p) := by
  intro N
  induction N with
  | zero =>
    intro a
    rw [Fintype.sum_unique (ι := Fin 0 → J), Fin.prod_univ_zero]
    exact (one_smul ℂ _).symm
  | succ N ih =>
    intro a
    have hs (j : J) (z : Fin N → J) :
        (∏ p, a p ((Fin.consEquiv fun _ ↦ J) (j, z) p)) • unitWord id (N + 1)
            (fun p ↦ k ((Fin.consEquiv fun _ ↦ J) (j, z) p)) =
          (λ_ (𝟙_ C)).inv ≫ ((a 0 j • k j) ⊗ₘ
            ((∏ p, a p.succ (z p)) • unitWord id N fun p ↦ k (z p))) := by
      rw [smul_tensor_smul, Fin.prod_univ_succ]
      rfl
    refine Eq.trans ?_ (((Fin.consEquiv fun _ ↦ J).sum_comp _).symm.trans
      ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun z _ ↦ hs j z))).symm
    refine Eq.trans ?_ (tensor_sum _ _)
    exact congrArg (fun f ↦ (λ_ (𝟙_ C)).inv ≫ ((∑ z, a 0 z • k z) ⊗ₘ f)) (ih fun p ↦ a p.succ)

private theorem ringWord_sum {Y : C} {N c M : ℕ} (e : N * c = M) {J : Type*} [Fintype J]
    (k : J → (𝟙_ C ⟶ tensorPow Y c)) (a : Fin N → J → ℂ) :
    ringWord e (fun p ↦ ∑ z, a p z • k z) =
      ∑ z : Fin N → J, (∏ p, a p (z p)) • ringWord e fun p ↦ k (z p) := by
  rw [ringWord, unitWord_sum]
  simp only [Preadditive.sum_comp, Linear.smul_comp]
  rfl

/-- The word of the pairs of children is the word of the children. -/
private theorem ringWord_pairs {Y : C} {n m s : ℕ} [NeZero n] [NeZero m] (hm : m = 2 * n)
    (e : n * (2 * s) = m * s) {ι : Type*} (g : ι → (𝟙_ C ⟶ tensorPow Y s)) (v : ZMod m → ι) :
    ringWord e (fun p ↦ unitWord g 2 ![v (2 * ((ZMod.finEquiv n p).val : ZMod m)),
        v (2 * ((ZMod.finEquiv n p).val : ZMod m) + 1)] ≫ (blockPowerIso Y s 2).hom) =
      ringWord rfl fun q ↦ g (v (ZMod.finEquiv m q)) := by
  obtain rfl : n * 2 = m := by omega
  have h := unitWord_unitWord_blockPowerIso Y s 2 n fun p ε ↦
    g (![v (2 * ((ZMod.finEquiv n p).val : ZMod (n * 2))),
      v (2 * ((ZMod.finEquiv n p).val : ZMod (n * 2)) + 1)] ε)
  simp only [unitWord_id_comp] at h
  rw [ringWord, h, ringWord_rfl, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    ← unitWord_id_comp]
  congr 2 with i : 1
  have h2 (ε : Fin 2) (a : ZMod (n * 2)) : ![v (2 * a), v (2 * a + 1)] ε = v (2 * a + ε.val) := by
    fin_cases ε <;> simp
  have hi : 2 * ((ZMod.finEquiv n i.divNat).val : ZMod (n * 2)) + i.modNat.val =
      ZMod.finEquiv (n * 2) i := by
    rw [finEquiv_eq_natCast, finEquiv_eq_natCast, ZMod.val_natCast_of_lt i.divNat.isLt]
    exact_mod_cast congrArg (Nat.cast (R := ZMod (n * 2))) (Nat.div_add_mod i.val 2)
  exact congrArg g ((h2 _ _).trans (congrArg v hi))

/-- The group code on the basis, in regrouped words. -/
private theorem groupCode_ringWord {Y : C} {t n d : ℕ} [NeZero n] {Λ : Type*} [Fintype Λ]
    (g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)) (χ : (ZMod n → Λ) → ℂ) (x : ZMod n → Fin d) :
    groupCode g χ (spinWordBasis n d x) = ∑ l : ZMod n → Λ, χ l • ringWord rfl fun i ↦
      g (x (ZMod.finEquiv n i), l (ZMod.finEquiv n i)) := by
  refine (groupCode_apply g χ x).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [ringWord_rfl, unitWord_id_comp g]
  rfl

/-- The insertion of the vacancies acts on the letters. -/
private theorem ringPostcomp_ringWord {Y : C} (i : 𝟙_ C ⟶ Y) {n t c M : ℕ} (u : List Bool)
    (hu : u.length = c) (ht : u.count true = t) (hM : (List.replicate n u).flatten.length = M)
    (hN : (List.replicate n u).flatten.count true = n * t) (e : n * c = M)
    (f : Fin n → (𝟙_ C ⟶ tensorPow Y t)) :
    ringPostcomp _ _ (detailInsertion Y i (List.replicate n u).flatten hM hN) (ringWord rfl f) =
      ringWord e fun p ↦ f p ≫ detailInsertion Y i u hu ht := by
  have h := unitWord_blockPowerIso_detailInsertion Y i u hu ht hM hN rfl e f
  rw [ringWord_rfl]
  rw [eqToHom_refl, Category.id_comp] at h
  exact h

/-- Operators that change one letter each change all letters in the product over the letters. -/
private theorem prod_ringWord {Y : C} {n c M : ℕ} (e : n * c = M) {A : Type*} [Monoid A]
    (π : A →* (NeutralRing C Y M →L[ℂ] NeutralRing C Y M)) (W : Fin n → A)
    (U : Fin n → (tensorPow Y c ⟶ tensorPow Y c))
    (hW : ∀ p h, π (W p) (ringWord e h) = ringWord e (Function.update h p (h p ≫ U p)))
    (h : Fin n → (𝟙_ C ⟶ tensorPow Y c)) (l : List (Fin n)) (hl : l.Nodup) :
    π (l.map W).prod (ringWord e h) = ringWord e fun p ↦ if p ∈ l then h p ≫ U p else h p := by
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨hq, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih hl, hW]
    congr 1 with p : 1
    by_cases hp : p = q
    · subst hp; simp [hq]
    · simp [hp]

/-! ### The children of the parents -/

/-- A word on the children is a word of pairs on the parents. -/
private noncomputable def childPairs (n : ℕ) {m : ℕ} [NeZero n] [NeZero m] (hm : m = 2 * n)
    (β : Type*) : (ZMod m → β) ≃ (Fin n → β × β) :=
  Equiv.ofBijective (fun w p ↦ (w (2 * ((ZMod.finEquiv n p).val : ZMod m)),
    w (2 * ((ZMod.finEquiv n p).val : ZMod m) + 1))) <| by
    subst hm
    have h : Function.Bijective fun q : Fin n × Fin 2 ↦
        2 * ((ZMod.finEquiv n q.1).val : ZMod (2 * n)) + (q.2.val : ZMod (2 * n)) :=
      (binChildren_bijective n).comp
        ((ZMod.finEquiv n).toEquiv.prodCongr (Equiv.refl (Fin 2))).bijective
    have hb := ((((Equiv.ofBijective _ h).symm.arrowCongr (Equiv.refl β)).trans
      (Equiv.curry _ _ _)).trans (Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv β))).bijective
    refine (congrArg Function.Bijective (funext₂ fun w p ↦ ?_)).mp hb
    exact Prod.ext (congrArg w (by simp)) (congrArg w (by simp))

/-- The word of combinations of pairs of children is the combination of the words of the
children. -/
private theorem ringWord_children {Y : C} {n m s : ℕ} [NeZero n] [NeZero m] (hm : m = 2 * n)
    (e : n * (2 * s) = m * s) {β Λ : Type*} [Fintype β] [Fintype Λ]
    (g : β × Λ → (𝟙_ C ⟶ tensorPow Y s)) (a : ZMod n → β × β → ℂ) (b : ZMod n → Λ × Λ → ℂ) :
    ringWord e (fun p ↦ ∑ y : β × β, ∑ k : Λ × Λ,
        (a (ZMod.finEquiv n p) y * b (ZMod.finEquiv n p) k) •
          (unitWord g 2 ![(y.1, k.1), (y.2, k.2)] ≫ (blockPowerIso Y s 2).hom)) =
      ∑ y : ZMod m → β, ∑ k : ZMod m → Λ,
        ((∏ p, a p (y (2 * (p.val : ZMod m)), y (2 * (p.val : ZMod m) + 1))) *
          ∏ p, b p (k (2 * (p.val : ZMod m)), k (2 * (p.val : ZMod m) + 1))) •
        ringWord rfl fun q ↦ g (y (ZMod.finEquiv m q), k (ZMod.finEquiv m q)) := by
  simp only [← Fintype.sum_prod_type' (f := fun (y : β × β) (k : Λ × Λ) ↦ _ • _)]
  rw [ringWord_sum e (fun z : (β × β) × (Λ × Λ) ↦
      unitWord g 2 ![(z.1.1, z.2.1), (z.1.2, z.2.2)] ≫ (blockPowerIso Y s 2).hom)
      (fun p z ↦ a (ZMod.finEquiv n p) z.1 * b (ZMod.finEquiv n p) z.2),
    ← (((childPairs n hm β).prodCongr (childPairs n hm Λ)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _).symm).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  refine congrArg₂ (· • ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact (ZMod.finEquiv n).toEquiv.prod_comp fun p ↦
      a p (y (2 * (p.val : ZMod m)), y (2 * (p.val : ZMod m) + 1))
  · exact (ZMod.finEquiv n).toEquiv.prod_comp fun p ↦
      b p (k (2 * (p.val : ZMod m)), k (2 * (p.val : ZMod m) + 1))
  · exact ringWord_pairs hm e g fun q ↦ (y q, k q)

private theorem spinWordBasis_sum {n d : ℕ} [NeZero n] (v : SpinWords n d) :
    v = ∑ y, ⟪spinWordBasis n d y, v⟫_ℂ • spinWordBasis n d y := by
  simpa only [HilbertBasis.repr_apply_apply] using
    ((spinWordBasis n d).hasSum_repr v).unique (hasSum_fintype _)

/-- The pair families of all parents on the ring. `module: group-pair-step.exists` -/
theorem exists_pairLift {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {i : 𝟙_ C ⟶ Y} (hi : i ≫ i† = 𝟙 _)
    {n m t s d d' depth width : ℕ} [NeZero n] [NeZero m] [NeZero (m * s)]
    (hm : m = 2 * n) (hts : t ≤ 2 * s)
    {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ'] [DecidableEq Λ]
    {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Λ' → (𝟙_ C ⟶ tensorPow Y s)} (hg' : IsUnitCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width)
    (μ : Λ → Λ' × Λ' → ℂ)
    (hμ : ∀ r r', ∑ x, starRingEnd ℂ (μ r x) * μ r' x = if r = r' then 1 else 0)
    (χ : (ZMod n → Λ) → ℂ) (χ' : (ZMod m → Λ') → ℂ)
    (hχ : ∀ l', ∑ l, χ l * ∏ p, μ (l p)
      (l' (2 * (p.val : ZMod m)), l' (2 * (p.val : ZMod m) + 1)) = χ' l')
    (w : List Bool)
    (hw : w =
      (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = m * s) (hN : w.count true = n * t) :
    ∃ (hpairs : 2 * s + (m * s - 2 * s) = m * s)
      (pairs : List (ℕ × naturalFamilyAlgebra C Y (m * s))),
      (∀ p ∈ pairs, p.2 ∈ unitary (naturalFamilyAlgebra C Y (m * s)) ∧
        p.2 ∈ arcSubalgebra Y Y' hpairs ((2 * s * p.1 : ℕ) : ZMod (m * s))) ∧
      neutralProjection Y (m * s) (pairs.map (fun p ↦ p.2)).prod ∘L
          ringPostcomp _ _ (detailInsertion Y i w hM hN) ∘L groupCode g χ =
        groupCode g' χ' ∘L L.pairOp := by
  classical
  have hs : 2 * s ≤ m * s := Nat.mul_le_mul_right s (by have := NeZero.pos n; omega)
  have hpairs : 2 * s + (m * s - 2 * s) = m * s := Nat.add_sub_cancel' hs
  have e : n * (2 * s) = m * s := by rw [hm]; ring
  subst hw
  have hu : (List.replicate t true ++ List.replicate (2 * s - t) false).length = 2 * s := by
    simp [hts]
  have ht : (List.replicate t true ++ List.replicate (2 * s - t) false).count true = t := by
    simp [List.count_replicate]
  choose U hU hU' hUg using fun p : Fin n ↦ exists_pairUnitary hi hg hg'
    (L.pair (ZMod.finEquiv n p)) (fun a a' ↦ ((hasSum_fintype _).unique
      (L.hasSum_pair (ZMod.finEquiv n p) a a')).trans (by congr)) μ hμ _ hu ht
  choose W hWa hWu hW using fun p : Fin n ↦ exists_singleGate Y Y' e hpairs (U p) p
  refine ⟨hpairs, (List.finRange n).map fun p ↦ (p.val, W p), ?_, ?_⟩
  · intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    refine ⟨hWu q (hU q) (hU' q), ?_⟩
    rw [mul_comm (2 * s)]
    exact hWa q
  rw [List.map_map]
  refine wordBasis_ext (b := spinWordBasis n d) fun x ↦ ?_
  have key (l : ZMod n → Λ) := (congrArg _ (ringPostcomp_ringWord i _ hu ht hM hN e fun p ↦
    g (x (ZMod.finEquiv n p), l (ZMod.finEquiv n p)))).trans
      (prod_ringWord e (neutralProjection Y (m * s) : _ →* _) W U hW _ (List.finRange n)
        (List.nodup_finRange n))
  simp only [List.mem_finRange, ite_true, Category.assoc, hUg] at key
  change neutralProjection Y (m * s) _ (ringPostcomp _ _ _ (groupCode g χ _)) =
    groupCode g' χ' (L.pairOp _)
  rw [groupCode_ringWord, map_sum, map_sum, spinWordBasis_sum (L.pairOp _), map_sum]
  have key' (l : ZMod n → Λ) := (key l).trans (ringWord_children hm e g'
    (fun p ↦ L.pair p (x p)) fun p ↦ μ (l p))
  have hl (l : ZMod n → Λ) := (congrArg (χ l • ·) (key' l)).trans (by
    simp only [Finset.smul_sum, smul_smul]; rfl)
  simp only [map_smul, L.inner_pairOp, groupCode_ringWord, ← hχ, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  refine (Finset.sum_congr rfl fun l _ ↦ hl l).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  ring

end CategoryTheory.Center
