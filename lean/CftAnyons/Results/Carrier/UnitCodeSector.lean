/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.UnitCodeRing
public import CftAnyons.Results.Fusion.LatticeAnnulus

/-!
# The unused projections of the unit code

The projections onto the unused copies at individual cells commute. Their common kernel is the
code, and the arc gates specified by their matrix on the code and a scalar on its complement
preserve it.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing LinearEquiv CftAnyons
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Apply an endomorphism at a single slot of a right-nested tensor power. -/
private def slotEnd {X : C} (S : X ⟶ X) :
    (M : ℕ) → ℕ → (tensorPow X M ⟶ tensorPow X M)
  | 0, _ => 𝟙 _
  | M + 1, 0 => S ▷ tensorPow X M
  | M + 1, j + 1 => X ◁ slotEnd S M j

/-- Apply the same endomorphism at each of the first `k` slots. -/
private def prefixEnd {X : C} (S : X ⟶ X) :
    (M : ℕ) → ℕ → (tensorPow X M ⟶ tensorPow X M)
  | 0, _ => 𝟙 _
  | _ + 1, 0 => 𝟙 _
  | M + 1, k + 1 => S ⊗ₘ prefixEnd S M k

private theorem prefixEnd_succ {X : C} (S : X ⟶ X) {M k : ℕ} (hk : k < M) :
    slotEnd S M k ≫ prefixEnd S M k = prefixEnd S M (k + 1) := by
  induction M generalizing k with
  | zero => omega
  | succ M ih =>
    cases k with
    | zero =>
      change (S ▷ tensorPow X M) ≫ 𝟙 _ = S ⊗ₘ prefixEnd S M 0
      cases M <;> simp [prefixEnd, tensorHom_id]
    | succ k =>
      change X ◁ slotEnd S M k ≫ (S ⊗ₘ prefixEnd S M k) = S ⊗ₘ prefixEnd S M (k + 1)
      rw [whiskerLeft_comp_tensorHom, ih (by omega)]

private theorem slotEnd_regroup_left {X : C} (S : X ⟶ X)
    {k n M d : ℕ} (h : k + n = M) (hd : d < k) :
    (tensorPowIso X h).hom ≫ slotEnd S M d =
      slotEnd S k d ▷ tensorPow X n ≫ (tensorPowIso X h).hom := by
  induction k generalizing M d with
  | zero => omega
  | succ k ih =>
    obtain ⟨M, rfl⟩ : ∃ L, M = L + 1 := ⟨k + n, by omega⟩
    have h' : k + n = M := by omega
    rw [tensorPowIso_succ_hom X h h']
    cases d with
    | zero =>
      change ((α_ _ _ _).hom ≫ X ◁ (tensorPowIso X h').hom) ≫ S ▷ _ =
        (S ▷ tensorPow X k) ▷ tensorPow X n ≫ (α_ _ _ _).hom ≫ X ◁ (tensorPowIso X h').hom
      rw [Category.assoc, whisker_exchange]
      monoidal
    | succ d =>
      change ((α_ _ _ _).hom ≫ X ◁ (tensorPowIso X h').hom) ≫ X ◁ slotEnd S M d =
        (X ◁ slotEnd S k d) ▷ _ ≫ (α_ _ _ _).hom ≫ X ◁ (tensorPowIso X h').hom
      rw [Category.assoc, ← whiskerLeft_comp, ih h' (by omega), whiskerLeft_comp]
      monoidal

private theorem slotEnd_regroup_right {X : C} (S : X ⟶ X) {k n M : ℕ}
    (h : k + n = M) (d : ℕ) :
    (tensorPowIso X h).hom ≫ slotEnd S M (k + d) =
      tensorPow X k ◁ slotEnd S n d ≫ (tensorPowIso X h).hom := by
  induction k generalizing M with
  | zero =>
    obtain rfl : M = n := by omega
    rw [tensorPowIso_zero, Nat.zero_add]
    change (λ_ (tensorPow X M)).hom ≫ slotEnd S M d = (𝟙_ C) ◁ slotEnd S M d ≫ _
    monoidal
  | succ k ih =>
    obtain ⟨M, rfl⟩ : ∃ L, M = L + 1 := ⟨k + n, by omega⟩
    have h' : k + n = M := by omega
    rw [tensorPowIso_succ_hom X h h', show k + 1 + d = (k + d) + 1 by omega]
    change ((α_ _ _ _).hom ≫ X ◁ (tensorPowIso X h').hom) ≫ X ◁ slotEnd S M (k + d) =
      (X ⊗ tensorPow X k) ◁ slotEnd S n d ≫ (α_ _ _ _).hom ≫ X ◁ (tensorPowIso X h').hom
    rw [Category.assoc, ← whiskerLeft_comp, ih h', whiskerLeft_comp]
    monoidal

variable [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C]

set_option backward.isDefEq.respectTransparency false in
private theorem arcOp_one_cell (z : Center C) (X X' : C) [ExactPairing X X']
    {n M d : ℕ} (h : 1 + n = M) (hd : d < M) (S : X ⟶ X) (x : z.1 ⟶ tensorPow X M) :
    arcOp z X X' h d (S ▷ 𝟙_ C) x = x ≫ slotEnd S M d := by
  obtain ⟨p, rfl⟩ : ∃ p, M = d + (1 + p) := ⟨M - d - 1, by omega⟩
  rw [arcOp_natCast z X X' h (rfl : d + (1 + p) = _) (S ▷ 𝟙_ C)]
  change x ≫ (tensorPowIso X rfl).inv ≫
    tensorPow X d ◁ ((tensorPowIso X (rfl : 1 + p = 1 + p)).inv ≫
      (S ▷ 𝟙_ C) ▷ tensorPow X p ≫ (tensorPowIso X (rfl : 1 + p = 1 + p)).hom) ≫
      (tensorPowIso X rfl).hom = _
  have head {N : ℕ} (hN : 1 + p = N) :
      (tensorPowIso X hN).inv ≫ (S ▷ 𝟙_ C) ▷ tensorPow X p ≫ (tensorPowIso X hN).hom =
        slotEnd S N 0 := by
    obtain rfl : N = p + 1 := by omega
    have e : (tensorPowIso X hN).hom = (ρ_ X).hom ▷ tensorPow X p := by
      rw [tensorPowIso_succ_hom X hN (Nat.zero_add p), tensorPowIso_zero]
      exact triangle X (tensorPow X p)
    rw [Iso.inv_comp_eq, e]
    change _ = (ρ_ X).hom ▷ tensorPow X p ≫ S ▷ tensorPow X p
    monoidal
  rw [head, ← slotEnd_regroup_right S rfl 0]
  simp

variable {X : C} {ι : Type*} [Fintype ι] {v : ι → (𝟙_ C ⟶ X)}

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
private theorem comp_copiesSum (hv : IsUnitCopies v) (b : ι) :
    v b ≫ (∑ c, (v c)† ≫ v c) = v b := by
  classical
  rw [Preadditive.comp_sum, Finset.sum_eq_single b]
  · simp [← Category.assoc, hv.1]
  · intro c _ h
    simp [← Category.assoc, hv.2 _ _ (Ne.symm h)]
  · simp

private theorem dagger_copiesSum :
    (∑ c, (v c)† ≫ v c)† = (∑ c, (v c)† ≫ v c) := by simp

private theorem dagger_slotEnd {S : X ⟶ X} (hS : S† = S) (M d : ℕ) :
    (slotEnd S M d)† = slotEnd S M d := by
  induction M generalizing d with
  | zero => exact DaggerCategory.dagger_id _
  | succ M ih =>
    cases d with
    | zero =>
      change (S ▷ tensorPow X M)† = S ▷ tensorPow X M
      rw [DaggerMonoidal.dagger_whiskerRight, hS]
    | succ d =>
      change (X ◁ slotEnd S M d)† = X ◁ slotEnd S M d
      rw [DaggerMonoidal.dagger_whiskerLeft, ih]

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] [Fintype ι] in
private theorem unitWord_comp_slotEnd {S : X ⟶ X} (hS : ∀ b, v b ≫ S = v b)
    {M d : ℕ} (hd : d < M) (w : Fin M → ι) : unitWord v M w ≫ slotEnd S M d = unitWord v M w := by
  induction M generalizing d with
  | zero => omega
  | succ M ih =>
    cases d with
    | zero =>
      change ((λ_ (𝟙_ C)).inv ≫ (v (w 0) ⊗ₘ unitWord v M (Fin.tail w))) ≫
        S ▷ tensorPow X M = _
      rw [Category.assoc, tensorHom_comp_whiskerRight, hS, unitWord_succ]
    | succ d =>
      change ((λ_ (𝟙_ C)).inv ≫ (v (w 0) ⊗ₘ unitWord v M (Fin.tail w))) ≫
        X ◁ slotEnd S M d = _
      rw [Category.assoc, tensorHom_comp_whiskerLeft, ih (by omega), unitWord_succ]

set_option backward.isDefEq.respectTransparency false in
private theorem prefixEnd_copiesSum (M : ℕ) :
    prefixEnd (∑ b, (v b)† ≫ v b) M M = ∑ w : Fin M → ι, (unitWord v M w)† ≫ unitWord v M w := by
  classical
  induction M with
  | zero =>
    let : Unique (Fin 0 → ι) := ⟨⟨Fin.elim0⟩, fun w ↦ Subsingleton.elim w _⟩
    conv_rhs => rw [Fintype.sum_unique]
    change 𝟙 (𝟙_ C) = (𝟙 (𝟙_ C))† ≫ 𝟙 _
    simp
  | succ M ih =>
    change ((∑ b, (v b)† ≫ v b) ⊗ₘ prefixEnd _ M M) =
      ∑ w : Fin (M + 1) → ι, (unitWord v (M + 1) w)† ≫ unitWord v (M + 1) w
    rw [ih, sum_tensor]
    simp only [tensor_sum]
    rw [← Fintype.sum_prod_type (f := fun bw : ι × (Fin M → ι) ↦
      ((v bw.1)† ≫ v bw.1) ⊗ₘ ((unitWord v M bw.2)† ≫ unitWord v M bw.2))]
    refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ : Fin (M + 1) ↦ ι) 0) _ _ ?_
    rintro ⟨b, w⟩
    have e : Fin.insertNthEquiv (fun _ : Fin (M + 1) ↦ ι) 0 (b, w) = Fin.cons b w := by
      funext i
      cases i using Fin.cases <;> simp [Fin.insertNthEquiv, Fin.insertNth_zero']
    rw [e]
    change ((v b)† ≫ v b) ⊗ₘ ((unitWord v M w)† ≫ unitWord v M w) =
      ((λ_ (𝟙_ C)).inv ≫ (v b ⊗ₘ unitWord v M w))† ≫
        (λ_ (𝟙_ C)).inv ≫ (v b ⊗ₘ unitWord v M w)
    simp

private theorem arcOp_id_sub (z : Center C) (X X' : C) [ExactPairing X X']
    {k n M : ℕ} (h : k + n = M) (j : ℤ) (T : tensorPow X k ⟶ tensorPow X k) :
    arcOp z X X' h j (𝟙 _ - T) = LinearMap.id - arcOp z X X' h j T := by
  have e : 𝟙 (tensorPow X k) - T = 𝟙 _ + (-1 : ℂ) • T := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [e, arcOp_add, arcOp_id, arcOp_smul, neg_one_smul, ← sub_eq_add_neg]

private theorem arcOp_one_cell_complement (z : Center C) (X X' : C) [ExactPairing X X']
    {n M d : ℕ} (h : 1 + n = M) (hd : d < M) (S : X ⟶ X) (x : z.1 ⟶ tensorPow X M) :
    arcOp z X X' h d (𝟙 _ - S ▷ 𝟙_ C) x = x - x ≫ slotEnd S M d := by
  have e := LinearMap.congr_fun (arcOp_id_sub z X X' h (d : ℤ) (S ▷ 𝟙_ C)) x
  exact e.trans (congrArg (fun y ↦ x - y) (arcOp_one_cell z X X' h hd S x))

private theorem ringOp_commute (z : Center C) (a' X : C) [ExactPairing z.1 a'] {M : ℕ}
    {A B : Module.End ℂ (z.1 ⟶ tensorPow X M)} (h : Commute A B) :
    Commute (ringOp a' A : RingSpace z a' X M →L[ℂ] RingSpace z a' X M) (ringOp a' B) := by
  rw [Commute, SemiconjBy, ← ringOp_mul, ← ringOp_mul, h.eq]

private theorem one_cell_arc {M : ℕ} [NeZero M] (j : ZMod M) :
    cyclicArc M 1 j = {j} := by
  ext i
  simp [cyclicArc]

set_option backward.isDefEq.respectTransparency false in
/-- The unused projections commute and their joint kernel is the span of the code words.
`module: unit-code-sector.sector` -/
theorem unitCode_sector {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X'] {ι : Type*} [Fintype ι]
    {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) {n M : ℕ} (h₁ : 1 + n = M) :
    let P : ℤ → RingSpace z a' X M →L[ℂ] RingSpace z a' X M := fun j ↦
      ringOp a' (arcOp z X X' h₁ j (𝟙 _ - (∑ b, (v b)† ≫ v b) ▷ 𝟙_ C))
    (∀ j, IsStarProjection (P j)) ∧ (∀ i j, Commute (P i) (P j)) ∧
      (⨅ j, LinearMap.ker (P j : RingSpace z a' X M →ₗ[ℂ] RingSpace z a' X M)) =
        Submodule.span ℂ {x | ∃ (f : z.1 ⟶ 𝟙_ C) (w : Fin M → ι), x = f ≫ unitWord v M w} := by
  classical
  let Q : X ⟶ X := ∑ b, (v b)† ≫ v b
  let S : tensorPow X 1 ⟶ tensorPow X 1 := 𝟙 _ - Q ▷ 𝟙_ C
  have hQ : Q† = Q := dagger_copiesSum
  have fixQ (b : ι) : v b ≫ Q = v b := comp_copiesSum hv b
  have idemQ : Q ≫ Q = Q := by
    conv_lhs => arg 1; unfold Q
    simp only [Preadditive.sum_comp, Category.assoc, fixQ]
    rfl
  have hS : S† = S := by
    change (𝟙 (X ⊗ 𝟙_ C) - Q ▷ 𝟙_ C)† = 𝟙 _ - Q ▷ 𝟙_ C
    rw [DaggerCategory.dagger_sub, DaggerCategory.dagger_id, DaggerMonoidal.dagger_whiskerRight, hQ]
  have idemS : S ≫ S = S := by
    have idem : (Q ▷ 𝟙_ C) ≫ (Q ▷ 𝟙_ C) = Q ▷ 𝟙_ C := by
      rw [← comp_whiskerRight, idemQ]
    change (𝟙 (X ⊗ 𝟙_ C) - Q ▷ 𝟙_ C) ≫ (𝟙 (X ⊗ 𝟙_ C) - Q ▷ 𝟙_ C) = _
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      idem, sub_self, sub_zero, S]
  have : NeZero M := ⟨by omega⟩
  let P (j : ℤ) := (ringOp a' (arcOp z X X' h₁ j S) :
    RingSpace z a' X M →L[ℂ] RingSpace z a' X M)
  change (∀ j, IsStarProjection (P j)) ∧ (∀ i j, Commute (P i) (P j)) ∧
    (⨅ j, LinearMap.ker (P j : RingSpace z a' X M →ₗ[ℂ] RingSpace z a' X M)) = _
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, isSelfAdjoint_ringOp_arcOp z hz a' X X' h₁ j hS⟩
    change P j * P j = P j
    dsimp only [P]
    rw [← ringOp_comp, ← arcOp_comp, idemS]
  · intro i j
    by_cases e : (i : ZMod M) = j
    · have hp : P i = P j := congrArg (ringOp a') (arcOp_eq_of_intCast_eq z hz a' X X' h₁ e S)
      rw [hp]
    · apply ringOp_commute z a' X
      apply commute_arcOp z hz a' X X' h₁ h₁
      simpa only [one_cell_arc, Finset.disjoint_singleton] using e
  · have at_cell (d : ℕ) (hd : d < M) (x : z.1 ⟶ tensorPow X M) :
        P d x = x - x ≫ slotEnd Q M d := by
      exact arcOp_one_cell_complement z X X' h₁ hd Q x
    apply le_antisymm
    · intro x hx
      change (z.1 ⟶ tensorPow X M) at x
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
      have fixed (k : ℕ) (hk : k ≤ M) : x ≫ prefixEnd Q M k = x := by
        induction k with
        | zero =>
          have e : prefixEnd Q M 0 = 𝟙 _ := by cases M <;> rfl
          rw [e, Category.comp_id]
        | succ k ih =>
          rw [← prefixEnd_succ Q (show k < M by omega), ← Category.assoc]
          have e := hx (k : ℤ)
          change P k x = 0 at e
          rw [at_cell k (by omega), sub_eq_zero] at e
          rw [← e, ih (by omega)]
      rw [← fixed M le_rfl, prefixEnd_copiesSum, Preadditive.comp_sum]
      exact Submodule.sum_mem _ fun w _ ↦
        Submodule.subset_span ⟨x ≫ (unitWord v M w)†, w, (Category.assoc ..).symm⟩
    · apply Submodule.span_le.2
      intro x hx
      refine (Submodule.mem_iInf _).2 fun j ↦ ?_
      obtain ⟨f, w, rfl⟩ := hx
      change P j (f ≫ unitWord v M w) = 0
      let d := (j : ZMod M).val
      have e : (j : ZMod M) = ((d : ℕ) : ℤ) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hp : P j = P (d : ℤ) :=
        congrArg (ringOp a') (arcOp_eq_of_intCast_eq z hz a' X X' h₁ e S)
      rw [hp, at_cell d (ZMod.val_lt _), Category.assoc,
        unitWord_comp_slotEnd fixQ (ZMod.val_lt (j : ZMod M)), sub_self]

private theorem gate_slotEnd (Q : X ⟶ X) (hQ : Q† = Q) (hfix : ∀ b, v b ≫ Q = v b)
    {k d : ℕ} (hd : d < k) (t : (Fin k → ι) → (Fin k → ι) → ℂ) (c : ℂ) :
    let G := ∑ u, ∑ u', t u u' • ((unitWord v k u)† ≫ unitWord v k u') +
          c • (𝟙 _ - ∑ u, (unitWord v k u)† ≫ unitWord v k u)
    G ≫ slotEnd Q k d = slotEnd Q k d ≫ G := by
  dsimp only
  have hword := unitWord_comp_slotEnd hfix hd
  have hbra (w : Fin k → ι) : slotEnd Q k d ≫ (unitWord v k w)† = (unitWord v k w)† := by
    simpa [dagger_slotEnd hQ] using congrArg DaggerCategory.dagger (hword w)
  simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
    Category.assoc, hword, ← Category.assoc (slotEnd Q k d), hbra, Category.comp_id,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Every gate of the specified form commutes with the unused projection at each cell.
`module: unit-code-sector.gate` -/
theorem unitCode_gate {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X'] {ι : Type*} [Fintype ι]
    {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) {k m n M : ℕ} (h : k + m = M) (h₁ : 1 + n = M)
    (t : (Fin k → ι) → (Fin k → ι) → ℂ) (c : ℂ) (i j : ℤ) :
    Commute
      (ringOp a' (arcOp z X X' h i
        (∑ u, ∑ u', t u u' • ((unitWord v k u)† ≫ unitWord v k u') +
          c • (𝟙 _ - ∑ u, (unitWord v k u)† ≫ unitWord v k u))) :
        RingSpace z a' X M →L[ℂ] RingSpace z a' X M)
      (ringOp a' (arcOp z X X' h₁ j (𝟙 _ - (∑ b, (v b)† ≫ v b) ▷ 𝟙_ C))) := by
  classical
  let Q : X ⟶ X := ∑ b, (v b)† ≫ v b
  let S : tensorPow X 1 ⟶ tensorPow X 1 := 𝟙 _ - Q ▷ 𝟙_ C
  let G := ∑ u, ∑ u', t u u' • ((unitWord v k u)† ≫ unitWord v k u') +
          c • (𝟙 _ - ∑ u, (unitWord v k u)† ≫ unitWord v k u)
  have : NeZero M := ⟨by omega⟩
  apply ringOp_commute z a' X
  change Commute (arcOp z X X' h i G) (arcOp z X X' h₁ j S)
  let d := ((j - i : ℤ) : ZMod M).val
  have hdM : d < M := ZMod.val_lt _
  have hdZ : (d : ZMod M) = (j : ZMod M) - i := by
    simp only [d, ZMod.natCast_zmod_val, Int.cast_sub]
  by_cases hd : d < k
  · have hj : arcOp z X X' h₁ j S = arcOp z X X' h₁ (d + i) S :=
      arcOp_eq_of_intCast_eq z hz a' X X' h₁ (by push_cast; rw [hdZ]; ring) S
    have hU (f : z.1 ⟶ tensorPow X M) :
        (ringRotation z X X' M ^ (-i)) ((ringRotation z X X' M ^ i) f) = f := by
      rw [← mul_apply_eq_comp, zpow_neg, inv_mul_cancel, one_apply_eq_self]
    have key : Commute (arcOp z X X' h 0 G) (arcOp z X X' h₁ (d : ℤ) S) := by
      refine LinearMap.ext fun x ↦ ?_
      change arcOp z X X' h 0 G (arcOp z X X' h₁ (d : ℤ) S x) =
        arcOp z X X' h₁ (d : ℤ) S (arcOp z X X' h 0 G x)
      have hs (y : z.1 ⟶ tensorPow X M) :
          arcOp z X X' h₁ (d : ℤ) S y = y - y ≫ slotEnd Q M d :=
        arcOp_one_cell_complement z X X' h₁ hdM Q y
      rw [hs, hs, arcOp_zero_start]
      change (x - x ≫ slotEnd Q M d) ≫
        ((tensorPowIso X h).inv ≫ G ▷ tensorPow X m ≫ (tensorPowIso X h).hom) = _
      simp only [Linear.rightComp_apply, Preadditive.sub_comp]
      congr 1
      have tr := slotEnd_regroup_left Q h hd
      have tr' := (Iso.eq_inv_comp _).2 tr
      have hc := gate_slotEnd Q dagger_copiesSum (comp_copiesSum hv) hd t c
      change G ≫ slotEnd Q k d = slotEnd Q k d ≫ G at hc
      simp only [Category.assoc, tr, reassoc_of% tr', Iso.hom_inv_id_assoc,
        ← comp_whiskerRight_assoc, hc]
    rw [hj, ← zero_add i, arcOp_add_start, zero_add, arcOp_add_start]
    refine LinearMap.ext fun x ↦ ?_
    change (ringRotation z X X' M ^ i) (arcOp z X X' h 0 G ((ringRotation z X X' M ^ (-i)) _)) =
      (ringRotation z X X' M ^ i) (arcOp z X X' h₁ (d : ℤ) S ((ringRotation z X X' M ^ (-i)) _))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hU]
    exact congrArg _ (LinearMap.congr_fun key.eq _)
  · apply commute_arcOp z hz a' X X' h h₁
    rw [one_cell_arc, Finset.disjoint_singleton_right]
    rw [mem_cyclicArc]
    rintro ⟨l, hl, he⟩
    have e : (l : ZMod M) = ((j - i : ℤ) : ZMod M) := by push_cast; rw [← he]; ring
    have hld : l = d := by
      have h := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (by omega)] at h
    omega

end CategoryTheory.Center
