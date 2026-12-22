/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChargedGroupCode
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.TwistMatching
import CftAnyons.Results.Carrier.NeutralRingSchedule
public import CftAnyons.Results.Carrier.OneMarkRotation
import CftAnyons.Results.Fusion.InverseTwistScalar
import CftAnyons.Results.Fusion.RingOfBlocks

/-!
# The group code with one charged mark

Module `charged-group-code`. The code of the spin words on the ring at an object `z` of the centre,
with one charged letter in the wave `p ^ j`, is an isometry for orthonormal letters, and the
rotation by one group is the shift of the spin words up to the phase `p ^ (-R)`. At the seam the
wave closes, because `p ^ (n R)` is the inverse twist of `z`. On the ring of sites at a puncture of
spin `s` the phase of the shift by one group is `e^{2πi s / n}`.

## Main results

* `CategoryTheory.Center.isObjectCopies_chargedCopies`: the letters of the groups.
* `CategoryTheory.Center.chargedCode_apply`, `CategoryTheory.Center.chargedCode_isometry`,
  `CategoryTheory.Center.chargedCode_rotation`: the code of a family of group letters.
* `CategoryTheory.Center.chargedSiteCode_apply`, `CategoryTheory.Center.chargedSiteCode_isometry`,
  `CategoryTheory.Center.chargedSiteCode_rotation`: the code on the ring of sites at a puncture.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons ContinuousLinearMap
open scoped InnerProductSpace DaggerCategory ComplexOrder

namespace CategoryTheory

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {b X : C} {κ : Type*}

/-- A morphism before a word with one charged letter is a morphism before the charged letter. -/
private theorem markWord_comp_letter {a : C} (f : a ⟶ b) (c : b ⟶ X) (v : κ → (𝟙_ C ⟶ X)) {M : ℕ}
    (j : Fin M) (w : Fin M → κ) : markWord (f ≫ c) v M j w = f ≫ markWord c v M j w := by
  have right {Z : C} (u : 𝟙_ C ⟶ Z) :
      (ρ_ a).inv ≫ (f ≫ c ⊗ₘ u) = f ≫ (ρ_ b).inv ≫ (c ⊗ₘ u) := by
    rw [rightUnitor_inv_naturality_assoc, whiskerRight_comp_tensorHom]
  have left {Z : C} (u : 𝟙_ C ⟶ X) (h : b ⟶ Z) :
      (λ_ a).inv ≫ (u ⊗ₘ f ≫ h) = f ≫ (λ_ b).inv ≫ (u ⊗ₘ h) := by
    rw [leftUnitor_inv_naturality_assoc, whiskerLeft_comp_tensorHom]
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    cases j using Fin.cases with
    | zero => exact right _
    | succ j =>
      rw [markWord_succ, markWord_succ, ih]
      exact left _ _

/-! ### Regrouping words of groups -/

variable {Y : C} {m R : ℕ}

private theorem tensorHom_comp_tensorPowIso_eqToHom {P Q : C} {p q q' M M' : ℕ} (hq : q = q')
    (hM : M = M') (e : p + q = M) (e' : p + q' = M') (f : P ⟶ tensorPow Y p)
    (g : Q ⟶ tensorPow Y q) :
    (f ⊗ₘ (g ≫ eqToHom (by rw [hq]))) ≫ (tensorPowIso Y e').hom =
      (f ⊗ₘ g) ≫ (tensorPowIso Y e).hom ≫ eqToHom (by rw [hM]) := by
  subst hq hM; simp

/-- One more group in front of a word that is regrouped already. -/
private theorem regroup_step {P Q : C} {n : ℕ} (F : P ⟶ tensorPow (tensorPow Y m) R)
    (G : Q ⟶ tensorPow (tensorPow Y m) (n * R)) (G' : Q ⟶ tensorPow (tensorPow Y (R * m)) n)
    (hG : G' ≫ (blockPowerIso Y (R * m) n).hom =
      (G ≫ (blockPowerIso Y m (n * R)).hom) ≫ eqToHom (by rw [Nat.mul_assoc]))
    (h : R + n * R = (n + 1) * R) :
    ((F ≫ (blockPowerIso Y m R).hom) ⊗ₘ G') ≫ (blockPowerIso Y (R * m) (n + 1)).hom =
      (((F ⊗ₘ G) ≫ (tensorPowIso _ h).hom) ≫ (blockPowerIso Y m ((n + 1) * R)).hom) ≫
        eqToHom (by rw [Nat.mul_assoc]) := by
  have e₁ : R * m + n * (R * m) = (n + 1) * (R * m) := by ring
  have e₂ : R * m + n * R * m = (n + 1) * R * m := by ring
  rw [blockPowerIso_succ Y (R * m) n e₁]
  change (_ ⊗ₘ G') ≫ tensorPow Y (R * m) ◁ (blockPowerIso Y (R * m) n).hom ≫ _ = _
  rw [tensorHom_comp_whiskerLeft_assoc, hG,
    tensorHom_comp_tensorPowIso_eqToHom (Nat.mul_assoc n R m) (Nat.mul_assoc (n + 1) R m) e₂ e₁,
    Category.assoc (F ⊗ₘ G), tensorPowIso_comp_blockPowerIso Y m h e₂]
  simp only [← tensorHom_comp_tensorHom, Category.assoc]

variable {α : Type*} (y : α → Fin R → κ)

/-- The word of the concatenation of `n` words of length `R`. -/
private abbrev flatWord {n : ℕ} (w : Fin n → α) (l : Fin (n * R)) : κ :=
  y (w l.divNat) l.modNat

private theorem finProdFinEquiv_zero {n : ℕ} (h : R + n * R = (n + 1) * R) (i : Fin R) :
    finProdFinEquiv ((0 : Fin (n + 1)), i) = Fin.cast h (Fin.castAdd (n * R) i) :=
  Fin.ext (by simp)

private theorem finProdFinEquiv_succ {n : ℕ} (h : R + n * R = (n + 1) * R) (a : Fin n) (i : Fin R) :
    finProdFinEquiv (a.succ, i) = Fin.cast h (Fin.natAdd R (finProdFinEquiv (a, i))) :=
  Fin.ext (by simp; ring)

private theorem flatWord_finProdFinEquiv {n : ℕ} (w : Fin n → α) (a : Fin n) (i : Fin R) :
    flatWord y w (finProdFinEquiv (a, i)) = y (w a) i :=
  congrArg (fun p : Fin n × Fin R ↦ y (w p.1) p.2) (finProdFinEquiv.symm_apply_apply (a, i))

private theorem flatWord_succ {n : ℕ} (h : R + n * R = (n + 1) * R) (w : Fin (n + 1) → α) :
    flatWord y w = Fin.append (y (w 0)) (flatWord y (Fin.tail w)) ∘ Fin.cast h.symm := by
  funext l
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [flatWord_finProdFinEquiv]
  cases a using Fin.cases with
  | zero =>
    rw [finProdFinEquiv_zero h]
    exact (Fin.append_left _ _ i).symm
  | succ a =>
    rw [finProdFinEquiv_succ h]
    exact ((Fin.append_right _ _ _).trans (flatWord_finProdFinEquiv y (Fin.tail w) a i)).symm

/-- A word of unit words, regrouped to sites, is the word of the concatenation. -/
private theorem unitWord_groups (v : κ → (𝟙_ C ⟶ tensorPow Y m)) {n : ℕ} (w : Fin n → α) :
    unitWord (fun x ↦ unitWord v R (y x) ≫ (blockPowerIso Y m R).hom) n w ≫
        (blockPowerIso Y (R * m) n).hom =
      (unitWord v (n * R) (flatWord y w) ≫ (blockPowerIso Y m (n * R)).hom) ≫
        eqToHom (by rw [Nat.mul_assoc]) := by
  induction n with
  | zero =>
    have key {N K : ℕ} (hN : N = 0) (hK : N * m = K) (hK' : 0 = K) (x : Fin N → κ) :
        𝟙 (𝟙_ C) ≫ eqToHom (congrArg (tensorPow Y) hK') =
          (unitWord v N x ≫ (blockPowerIso Y m N).hom) ≫ eqToHom (by rw [hK]) := by
      subst hN hK
      rw [unitWord_zero, blockPowerIso_zero]
      exact (Category.comp_id _).symm
    exact key (Nat.zero_mul R) (Nat.mul_assoc 0 R m) (Nat.zero_mul _).symm _
  | succ n ih =>
    have h : R + n * R = (n + 1) * R := by ring
    rw [unitWord_succ]
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (regroup_step _ _ _ (ih (Fin.tail w)) h)).trans ?_)
    rw [flatWord_succ y h, ← unitWord_append v h]
    simp only [Category.assoc]

/-- A word of groups with one charged letter in one of the groups, regrouped to sites, is the word
of the concatenation. -/
private theorem markWord_groups (c : b ⟶ tensorPow Y m) (v : κ → (𝟙_ C ⟶ tensorPow Y m)) {n : ℕ}
    (a : Fin n) (i : Fin R) (w : Fin n → α) :
    markWord (markWord c v R i (y (w a)) ≫ (blockPowerIso Y m R).hom)
        (fun x ↦ unitWord v R (y x) ≫ (blockPowerIso Y m R).hom) n a w ≫
        (blockPowerIso Y (R * m) n).hom =
      (markWord c v (n * R) (finProdFinEquiv (a, i)) (flatWord y w) ≫
        (blockPowerIso Y m (n * R)).hom) ≫ eqToHom (by rw [Nat.mul_assoc]) := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    have h : R + n * R = (n + 1) * R := by ring
    rw [flatWord_succ y h]
    cases a using Fin.cases with
    | zero =>
      rw [markWord_zero]
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (regroup_step _ _ _ (unitWord_groups y v (Fin.tail w)) h)).trans ?_)
      rw [finProdFinEquiv_zero h, ← markWord_append_mark c v h]
      simp only [Category.assoc]
    | succ a =>
      rw [markWord_succ]
      refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (regroup_step _ _ _ (ih a (Fin.tail w)) h)).trans ?_)
      rw [finProdFinEquiv_succ h, ← markWord_append_unit c v h]
      simp only [Category.assoc]

end Words

namespace Center

/-! ### The letters of a group -/

section Letters

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A word with a charged letter is orthogonal to the unit words if the letter is. -/
private theorem markWord_comp_unitWord_dagger {b X : C} {κ : Type*} {c : b ⟶ X}
    {v : κ → (𝟙_ C ⟶ X)} (hc : ∀ i, c ≫ (v i)† = 0) {M : ℕ} (j : Fin M) (w w₁ : Fin M → κ) :
    markWord c v M j w ≫ (unitWord v M w₁)† = 0 := by
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    change _ ≫ ((λ_ (𝟙_ C)).inv ≫ (v (w₁ 0) ⊗ₘ unitWord v M (Fin.tail w₁)))† = 0
    cases j using Fin.cases with
    | zero =>
      change ((ρ_ b).inv ≫ (c ⊗ₘ unitWord v M (Fin.tail w))) ≫ _ = 0
      simp [hc]
    | succ j =>
      change ((λ_ b).inv ≫ (v (w 0) ⊗ₘ markWord c v M j (Fin.tail w))) ≫ _ = 0
      simp [ih]

private theorem comp_blockPowerIso_dagger {A A' : C} (Y : C) (m N : ℕ)
    (f : A ⟶ tensorPow (tensorPow Y m) N) (g : A' ⟶ tensorPow (tensorPow Y m) N) :
    (f ≫ (blockPowerIso Y m N).hom) ≫ (g ≫ (blockPowerIso Y m N).hom)† = f ≫ g† := by
  rw [DaggerCategory.dagger_comp, (blockPowerIso_isUnitary Y m N).dagger_hom]
  simp

/-- The word of a group with the spin letter `x` determines `x`. -/
private theorem groupWord_eq_iff {d R : ℕ} (hR : 0 < R) {x x' : Fin d} :
    (∀ i : Fin R, (if i.val = 0 then some x else none) = if i.val = 0 then some x' else none) ↔
      x = x' :=
  ⟨fun h ↦ by simpa using h ⟨0, hR⟩, fun h _ ↦ by rw [h]⟩

private theorem isObjectCopies_letters {ι : Type*} {b : ι → C} {B : C} {d R : ℕ} (hR : 0 < R)
    {e : ∀ x : Option (Fin d) × Option ι, markObj b x.2 ⟶ B} (he : IsObjectCopies e) :
    IsObjectCopies (chargedCopies (R := R) e) := by
  classical
  have hv : IsUnitCopies fun o ↦ (e (o, none) : 𝟙_ C ⟶ B) :=
    ⟨fun o ↦ he.1 (o, none), fun o o' h ↦ he.2 _ _ fun h' ↦ h (Prod.ext_iff.1 h').1⟩
  have hc (o s i) : (e (o, some s) : b s ⟶ B) ≫ (e (i, none) : 𝟙_ C ⟶ B)† = 0 :=
    he.2 (o, some s) (i, none) (by simp)
  have hc' (o s i) : (e (i, none) : 𝟙_ C ⟶ B) ≫ (e (o, some s) : b s ⟶ B)† = 0 :=
    he.2 (i, none) (o, some s) (by simp)
  have hw := hv.unitWord R
  refine ⟨?_, ?_⟩
  · rintro ⟨x, _ | ⟨s, i⟩⟩
    · exact hw.1 _
    · refine (markWord_comp_dagger _ _ hv (hc _ s) (hc' _ s) R i i _ _).trans ?_
      exact (ite_eq_left (And.intro rfl fun _ _ ↦ rfl)).trans (he.1 _)
  · rintro ⟨x, _ | ⟨s, i⟩⟩ ⟨x', _ | ⟨s', i'⟩⟩ h
    · exact hw.2 _ _ fun h' ↦ h (by rw [(groupWord_eq_iff hR).1 (congrFun h')])
    · have h₀ := congrArg DaggerCategory.dagger (markWord_comp_unitWord_dagger
        (v := fun o ↦ (e (o, none) : 𝟙_ C ⟶ B)) (hc (if i'.val = 0 then some x' else none) s') i'
        (fun l ↦ if l.val = 0 then some x' else none) fun l ↦ if l.val = 0 then some x else none)
      rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger,
        DaggerCategory.dagger_zero] at h₀
      exact h₀
    · exact markWord_comp_unitWord_dagger (hc _ s) i _ _
    · refine (markWord_comp_dagger _ _ hv (hc _ s) (hc' _ s') R i i' _ _).trans ?_
      refine ite_eq_right_iff.2 fun ⟨hi, hx⟩ ↦ ?_
      subst hi
      refine he.2 _ _ fun h₁ ↦ h ?_
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h₁
      obtain rfl : s = s' := Option.some.inj h₂
      have hx' : x = x' := (groupWord_eq_iff hR).1 fun l ↦ by
        obtain rfl | hl := eq_or_ne l i
        · exact h₁
        · exact hx l hl
      rw [hx']

/-- The letters of the groups are orthonormal copies of their objects.
`module: charged-group-code.letters` -/
theorem isObjectCopies_chargedCopies {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {b : ι → C} {Y : C} {m d R : ℕ} (hR : 0 < R)
    {e : ∀ x : Option (Fin d) × Option ι, markObj b x.2 ⟶ tensorPow Y m} (he : IsObjectCopies e) :
    IsObjectCopies fun x ↦ chargedCopies (R := R) e x ≫ (blockPowerIso Y m R).hom := by
  have h := isObjectCopies_letters hR he
  exact ⟨fun x ↦ (comp_blockPowerIso_dagger Y m R _ _).trans (h.1 x),
    fun x x' hx ↦ (comp_blockPowerIso_dagger Y m R _ _).trans (h.2 x x' hx)⟩

end Letters

/-! ### The code of a family of group letters -/

/-- The charged group code on the basis. `module: charged-group-code.apply` -/
theorem chargedCode_apply {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {b : ι → C} {Y : C} {t n d R : ℕ} [NeZero n]
    (z : Center C) (a' : C) [ExactPairing z.1 a']
    (g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y t)
    (r : ι) (f : z.1 ⟶ b r) (q : ℂ) (w : ZMod n → Fin d) :
    chargedCode z a' g r f q (spinWordBasis n d w) =
      ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) • ∑ a : Fin n, ∑ i : Fin R, q ^ (a.val * R + i.val) •
        (f ≫ markWord (g (w (ZMod.finEquiv n a), some (r, i))) (fun x ↦ g (x, none)) n a
          (w ∘ ZMod.finEquiv n) ≫ (blockPowerIso Y t n).hom) : z.1 ⟶ tensorPow Y (n * t)) := by
  change (EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.constr ℂ _ _ = _
  rw [show spinWordBasis n d w = (EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis w by
    simp [spinWordBasis]]
  exact Module.Basis.constr_basis _ ℂ _ w

/-- The inner product of two regrouped words after a morphism of norm one. -/
private theorem traceForm_comp_word {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {A A' b Y : C} {t n : ℕ}
    [ExactPairing A A'] {f : A ⟶ b} (hf : traceForm A' f f = 1)
    {m m' : b ⟶ tensorPow (tensorPow Y t) n} {P : Prop} [Decidable P]
    (h : m' ≫ m† = if P then 𝟙 b else 0) :
    traceForm A' (f ≫ m ≫ (blockPowerIso Y t n).hom) (f ≫ m' ≫ (blockPowerIso Y t n).hom) =
      if P then 1 else 0 := by
  rw [← Category.assoc, ← Category.assoc, traceForm_comp_hom A' (blockPowerIso_isUnitary Y t n)]
  have h' : (f ≫ m') ≫ (f ≫ m)† = if P then f ≫ f† else 0 := by
    rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc m', h]
    split_ifs <;> simp
  rw [traceForm, h']
  split_ifs
  · exact hf
  · simp [trace]

/-- The charged group code of orthonormal letters is an isometry.
`module: charged-group-code.isometry` -/
theorem chargedCode_isometry {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {b : ι → C} {Y : C} {t n d R : ℕ} [NeZero n]
    (z : Center C) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] (hR : 0 < R)
    {g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y t}
    (hg : IsObjectCopies g) (r : ι) {f : z.1 ⟶ b r} (hf : traceForm a' f f = 1) {q : ℂ}
    (hq : ‖q‖ = 1) :
    adjoint (chargedCode (n := n) z a' g r f q) ∘L chargedCode z a' g r f q = 1 := by
  classical
  let u (w : ZMod n → Fin d) (p : Fin n × Fin R) : RingSpace z a' Y (n * t) :=
    f ≫ markWord (g (w (ZMod.finEquiv n p.1), some (r, p.2))) (fun x ↦ g (x, none)) n p.1
      (w ∘ ZMod.finEquiv n) ≫ (blockPowerIso Y t n).hom
  have hv : IsUnitCopies fun x ↦ (g (x, none) : 𝟙_ C ⟶ tensorPow Y t) :=
    ⟨fun x ↦ hg.1 (x, none), fun x x' h ↦ hg.2 _ _ fun h' ↦ h (Prod.ext_iff.1 h').1⟩
  have hc (x i y) : (g (x, some (r, i)) : b r ⟶ _) ≫ (g (y, none) : 𝟙_ C ⟶ _)† = 0 :=
    hg.2 (x, some (r, i)) (y, none) (by simp)
  have hc' (x i y) : (g (y, none) : 𝟙_ C ⟶ _) ≫ (g (x, some (r, i)) : b r ⟶ _)† = 0 :=
    hg.2 (y, none) (x, some (r, i)) (by simp)
  have hu (w w' p p') : ⟪u w p, u w' p'⟫_ℂ = if w = w' ∧ p = p' then 1 else 0 := by
    refine traceForm_comp_word hf ((markWord_comp_dagger _ _ hv (hc _ _) (hc' _ _) n p'.1 p.1
      (w' ∘ ZMod.finEquiv n) (w ∘ ZMod.finEquiv n)).trans ?_)
    by_cases h : w = w' ∧ p = p'
    · obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left (And.intro rfl fun _ _ ↦ rfl), ite_eq_left ⟨rfl, rfl⟩]
      exact hg.1 _
    · rw [ite_eq_right h]
      refine ite_eq_right_iff.2 fun ⟨h₁, h₂⟩ ↦ hg.2 _ _ fun h₃ ↦ h ?_
      obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₃
      refine ⟨funext fun l ↦ ?_, Prod.ext h₁.symm (Prod.ext_iff.1 (Option.some.inj h₄)).2.symm⟩
      obtain ⟨l, rfl⟩ := (ZMod.finEquiv n).surjective l
      obtain rfl | hl := eq_or_ne l p'.1
      · exact (h₃.trans (by rw [h₁])).symm
      · exact (h₂ l hl).symm
  let φ (p : Fin n × Fin R) : ℂ := q ^ (p.1.val * R + p.2.val)
  let c : ℂ := (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ)
  have ha (w) : chargedCode z a' g r f q (spinWordBasis n d w) = c • ∑ p, φ p • u w p := by
    rw [Fintype.sum_prod_type]
    exact chargedCode_apply z a' g r f q w
  have hφ (p) : φ p * starRingEnd ℂ (φ p) = 1 := by
    rw [Complex.mul_conj', norm_pow, hq]
    simp
  have hN : (0 : ℝ) < (n * R : ℕ) := Nat.cast_pos.2 (Nat.mul_pos (NeZero.pos n) hR)
  have hc : c * (starRingEnd ℂ c * (n * R : ℕ)) = 1 := by
    rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hN.le, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hN.ne', Complex.ofReal_one]
  refine wordBasis_matrix_ext (b := spinWordBasis n d) (spinWordBasis n d) fun w w' ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ha, ha,
    one_apply_eq_self, orthonormal_iff_ite.1 (spinWordBasis n d).orthonormal, inner_smul_left,
    inner_smul_right, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, hu]
  by_cases h : w = w'
  · simp only [h, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, hφ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_left_comm, hc]
  · simp [h]

/-- One step of the rotation of the ring of groups moves the mark to the next group, with the phase
of `R` steps of the wave, also across the seam. -/
private theorem ringRotation_comp_groupWord {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    (X X' : C) [ExactPairing X X'] [IsStandard X X'] {b : C} {κ : Type*} (c : b ⟶ X)
    (v : κ → (𝟙_ C ⟶ X)) {n R : ℕ} {f : z.1 ⟶ b} {q : ℂ}
    (hq : inverseTwist z a' ≫ f = q ^ (n * R) • f) (a : Fin n) (i : ℕ) (w : Fin n → κ) :
    q ^ (R + (a.val * R + i)) • ringRotation z X X' n (f ≫ markWord c v n a w) =
      q ^ ((finRotate n a).val * R + i) •
        (f ≫ markWord c v n (finRotate n a) (w ∘ (finRotate n).symm)) := by
  obtain _ | M := n
  · exact a.elim0
  cases a using Fin.lastCases with
  | cast j =>
    rw [ringRotation_comp_markWord_castSucc z hz, finRotate_apply, Fin.coeSucc_eq_succ]
    congr 2
    simp only [Fin.val_castSucc, Fin.val_succ]
    ring
  | last =>
    have h := inverseTwist_comp_ringRotation_comp_markWord_last z hz a' X X' z.1 a' (f ≫ c) v M
      (𝟙 z.1) w
    obtain ⟨τ, hτ⟩ := exists_hom_f_eq_inverseTwist z hz a'
    rw [Category.id_comp, Category.id_comp, markWord_comp_letter, markWord_comp_letter, ← hτ,
      ← ringRotation_centre_comp z hz, hτ, ← Category.assoc, hq, Linear.smul_comp, map_smul] at h
    rw [finRotate_last, ← h, smul_smul, ← pow_add]
    congr 2
    simp only [Fin.val_last, Fin.val_zero]
    ring

/-- The rotation by one group shifts the spin words, up to the phase of `R` steps of the mark.
`module: charged-group-code.rotation` -/
theorem chargedCode_rotation {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {b : ι → C} {Y : C} {t n d R : ℕ} [NeZero n]
    (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    (g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y t)
    (r : ι) {f : z.1 ⟶ b r} {q : ℂ} (hq : inverseTwist z a' ≫ f = q ^ (n * R) • f)
    {S : SpinWords n d →L[ℂ] SpinWords n d} (hS : IsBinShift (spinWordBasis n d) S) :
    q ^ R • ((ringOp a' (ringRotation z Y Y' (n * t)).toLinearMap ^ t) ∘L
        chargedCode z a' g r f q) = chargedCode z a' g r f q ∘L S := by
  let := tensorPowExactPairing Y Y' t
  have := isStandard_tensorPowExactPairing Y Y' t
  refine wordBasis_ext (b := spinWordBasis n d) fun w ↦ ?_
  let σ := finRotate n
  let x (w : ZMod n → Fin d) (a : Fin n) (i : Fin R) : z.1 ⟶ tensorPow (tensorPow Y t) n :=
    f ≫ markWord (g (w (ZMod.finEquiv n a), some (r, i))) (fun x ↦ g (x, none)) n a
      (w ∘ ZMod.finEquiv n)
  let w' : ZMod n → Fin d := fun i ↦ w (i - 1)
  have hw (a) : w' (ZMod.finEquiv n (σ a)) = w (ZMod.finEquiv n a) := by
    simp [w', σ]
  have hw' : w' ∘ ZMod.finEquiv n = (w ∘ ZMod.finEquiv n) ∘ σ.symm := by
    funext a
    obtain ⟨a, rfl⟩ := σ.surjective a
    simpa using hw a
  have hrot (a i) : q ^ (R + (a.val * R + i.val)) • ringRotation z _ (dualPow Y' t) n (x w a i) =
      q ^ ((σ a).val * R + i.val) • x w' (σ a) i := by
    refine (ringRotation_comp_groupWord z hz a' _ _ _ _ hq a i _).trans ?_
    refine congrArg (q ^ ((σ a).val * R + i.val) • ·) (congrArg₂
      (fun k u ↦ f ≫ markWord (g (k, some (r, i)) : b r ⟶ tensorPow Y t) (fun x ↦ g (x, none)) n
        (σ a) u) (hw a).symm hw'.symm)
  let h : (z.1 ⟶ tensorPow (tensorPow Y t) n) →ₗ[ℂ] (z.1 ⟶ tensorPow Y (n * t)) :=
    Linear.rightComp ℂ z.1 (blockPowerIso Y t n).hom
  let c : ℂ := (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ)
  let y (w : ZMod n → Fin d) : z.1 ⟶ tensorPow (tensorPow Y t) n :=
    c • ∑ a : Fin n, ∑ i : Fin R, q ^ (a.val * R + i.val) • x w a i
  have hy (w) : chargedCode z a' g r f q (spinWordBasis n d w) = h (y w) := by
    refine (chargedCode_apply z a' g r f q w).trans ?_
    simp only [y, map_smul, map_sum]
    refine congrArg (c • ·) (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
      congrArg (q ^ (a.val * R + i.val) • ·) (Category.assoc _ _ _).symm)
  have hU : q ^ R • ringRotation z _ (dualPow Y' t) n (y w) = y w' := by
    simp only [y, map_smul, map_sum]
    rw [smul_comm]
    refine congrArg (c • ·) (Eq.trans ?_
      (Equiv.sum_comp σ fun a ↦ ∑ i : Fin R, q ^ (a.val * R + i.val) • x w' a i))
    simp only [Finset.smul_sum, smul_smul, ← pow_add, hrot]
  rw [ContinuousLinearMap.comp_apply, hS]
  refine Eq.trans ?_ ((congrArg h hU).trans (hy w').symm)
  rw [map_smul]
  change q ^ R • (ringOp a' (ringRotation z Y Y' (n * t)).toLinearMap ^ t)
    (chargedCode z a' g r f q (spinWordBasis n d w)) = _
  rw [← ringOp_toLinearMap_pow, hy]
  exact congrArg (q ^ R • ·) (ringRotation_comp_blockPowerIso z hz Y Y' t n (y w)).symm

/-! ### The code on the ring of sites at a puncture -/

-- The interface supplies `0 < R`. For `R = 0` both sides are `0`.
set_option linter.unusedVariables false in
/-- The site code on the basis: one sum over the block of the mark.
`module: charged-group-code.site_apply` -/
theorem chargedSiteCode_apply {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {Y : C} {n m d R : ℕ} [NeZero n]
    (ζ : ι → Puncture C) (spin : ι → ℝ)
    (e : ∀ x : Option (Fin d) × Option ι, markObj (fun s ↦ (ζ s).obj.obj.1) x.2 ⟶ tensorPow Y m)
    (hR : 0 < R) (r : ι) (w : ZMod n → Fin d) :
    let x (l : Fin (n * R)) : Option (Fin d) :=
      if l.modNat.val = 0 then some (w (ZMod.finEquiv n l.divNat)) else none
    chargedSiteCode ζ spin (R := R) e r (spinWordBasis n d w) =
      ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) • ∑ l : Fin (n * R),
        markPhase (spin r) (n * R) ^ l.val •
          ((ζ r).unitVector ≫ markWord (e (x l, some r)) (fun o ↦ e (o, none)) (n * R) l x ≫
            (blockPowerIso Y m (n * R)).hom ≫ eqToHom (by rw [Nat.mul_assoc])) :
              (ζ r).obj.obj.1 ⟶ tensorPow Y (n * (R * m))) := by
  intro x
  refine (chargedCode_apply _ _ _ r _ _ w).trans (congrArg (_ • ·) ?_)
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  let y (k : Fin d) (l : Fin R) : Option (Fin d) := if l.val = 0 then some k else none
  have hx : x (finProdFinEquiv (a, i)) = y (w (ZMod.finEquiv n a)) i :=
    flatWord_finProdFinEquiv y (w ∘ ZMod.finEquiv n) a i
  have hg := markWord_groups y (e (x (finProdFinEquiv (a, i)), some r) : (ζ r).obj.obj.1 ⟶ _)
    (fun o ↦ e (o, none)) a i (w ∘ ZMod.finEquiv n)
  rw [Category.assoc] at hg
  refine congrArg₂ (· • ·) (congrArg (markPhase (spin r) (n * R) ^ ·) ?_)
    (congrArg ((ζ r).unitVector ≫ ·) (Eq.trans ?_ hg))
  · rw [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  · rw [hx]
    rfl

private theorem traceForm_unitVector {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {p : Puncture C}
    (hp : 𝟙 p.obj.obj.1 ≠ 0) : traceForm p.dual p.unitVector p.unitVector = 1 := by
  let δ := traceForm p.dual (𝟙 p.obj.obj.1) (𝟙 p.obj.obj.1)
  have h₀ : 0 ≤ δ := traceForm_self_nonneg _ _
  have h₁ : δ ≠ 0 := fun h ↦ hp ((traceForm_self_eq_zero_iff _).1 h)
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.1 h₀
  have hδ : δ = (δ.re : ℂ) := Complex.ext rfl hi.symm
  have hr' : δ.re ≠ 0 := fun h ↦ h₁ (by rw [hδ, h, Complex.ofReal_zero])
  have h₂ : traceForm p.dual p.unitVector p.unitVector =
      (((√δ.re)⁻¹ : ℝ) : ℂ) * ((((√δ.re)⁻¹ : ℝ) : ℂ) * δ) := by
    simp [Puncture.unitVector, traceForm, trace, δ]
  rw [h₂, hδ, Complex.ofReal_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hr, inv_mul_cancel₀ hr', Complex.ofReal_one]

/-- The site code of orthonormal letters is an isometry.
`module: charged-group-code.site_isometry` -/
theorem chargedSiteCode_isometry {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {Y : C} {n m d R : ℕ} [NeZero n]
    {ζ : ι → Puncture C} {spin : ι → ℝ} (hζ : IsTwistMatching ζ spin)
    {e : ∀ x : Option (Fin d) × Option ι, markObj (fun s ↦ (ζ s).obj.obj.1) x.2 ⟶ tensorPow Y m}
    (he : IsObjectCopies e) (hR : 0 < R) (r : ι) :
    adjoint (chargedSiteCode (n := n) ζ spin (R := R) e r) ∘L
      chargedSiteCode ζ spin (R := R) e r = 1 := by
  refine chargedCode_isometry _ _ hR (isObjectCopies_chargedCopies hR he) r
    (traceForm_unitVector (hζ.ne_zero r)) ?_
  rw [markPhase, ← Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * (spin r / (n * R : ℕ))))]
  push_cast
  rfl

/-- The rotation by the sites of one group shifts the spin words, up to the phase of the spin.
`module: charged-group-code.site_rotation` -/
theorem chargedSiteCode_rotation {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {Y : C} {n m d R : ℕ} [NeZero n]
    {ζ : ι → Puncture C} {spin : ι → ℝ} (hζ : IsTwistMatching ζ spin)
    (Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    (e : ∀ x : Option (Fin d) × Option ι, markObj (fun s ↦ (ζ s).obj.obj.1) x.2 ⟶ tensorPow Y m)
    (hR : 0 < R) (r : ι)
    {S : SpinWords n d →L[ℂ] SpinWords n d} (hS : IsBinShift (spinWordBasis n d) S) :
    (ringOp (ζ r).dual (ringRotation (ζ r).obj.obj Y Y' (n * (R * m))).toLinearMap ^ (R * m)) ∘L
        chargedSiteCode ζ spin (R := R) e r =
      Complex.exp (2 * Real.pi * (spin r / n) * Complex.I) •
        (chargedSiteCode ζ spin (R := R) e r ∘L S) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  let p := markPhase (spin r) (n * R)
  have hp : p ^ (n * R) * Complex.exp (2 * Real.pi * spin r * Complex.I) = 1 := by
    simp only [p, markPhase]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    field_simp
    ring
  have hpR : Complex.exp (2 * Real.pi * (spin r / n) * Complex.I) * p ^ R = 1 := by
    simp only [p, markPhase]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    field_simp
    ring
  have hτ : inverseTwist (ζ r).obj.obj (ζ r).dual = p ^ (n * R) • 𝟙 (ζ r).obj.obj.1 := by
    rw [← hζ.twist r, smul_smul, hp, one_smul]
  have h := chargedCode_rotation (ζ r).obj.obj (ζ r).obj.property (ζ r).dual Y'
    (fun x ↦ chargedCopies (R := R) e x ≫ (blockPowerIso Y m R).hom) r (f := (ζ r).unitVector)
    (q := p) (by rw [hτ, Linear.smul_comp, Category.id_comp]) hS
  refine Eq.trans ?_ (congrArg (Complex.exp (2 * Real.pi * (spin r / n) * Complex.I) • ·) h)
  rw [smul_smul, hpR, one_smul]
  rfl

end Center

end CategoryTheory
