/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.UnitWord
public import CftAnyons.ForMathlib.FinWindow
public import CftAnyons.Results.Fusion.RingLocality

/-!
# Words of unit copies on the ring

The word morphisms give orthogonal code vectors, with rotation and arc actions given by their
actions on the letters.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing LinearEquiv
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Words of orthonormal unit copies are orthonormal.
Auxiliary to `module: unit-code-ring.orthonormal`. -/
@[reassoc]
theorem unitWord_comp_dagger {X : C} {ι : Type*} [DecidableEq ι]
    {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) (M : ℕ) (w w' : Fin M → ι) :
    unitWord v M w ≫ (unitWord v M w')† = if w = w' then 𝟙 _ else 0 := by
  induction M with
  | zero =>
    rw [unitWord_zero, unitWord_zero, ite_eq_left (Subsingleton.elim w w')]
    change (𝟙 (𝟙_ C)) ≫ (𝟙 (𝟙_ C))† = _
    simp
  | succ M ih =>
    rw [unitWord_succ, unitWord_succ]
    change ((λ_ (𝟙_ C)).inv ≫ (v (w 0) ⊗ₘ unitWord v M (Fin.tail w))) ≫
      ((λ_ (𝟙_ C)).inv ≫ (v (w' 0) ⊗ₘ unitWord v M (Fin.tail w')))† = _
    simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_leftUnitor_inv,
      DaggerCategory.dagger_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, ih]
    by_cases h : w 0 = w' 0
    · rw [h, hv.1]
      by_cases ht : Fin.tail w = Fin.tail w'
      · have hw : w = w' := by
          rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h, ht]
        simp [hw]
      · have hw : w ≠ w' := fun e ↦ ht (congrArg Fin.tail e)
        simp [ht, hw]
    · have hw : w ≠ w' := fun e ↦ h (congrFun e 0)
      simp [hv.2 _ _ h, hw]

/-- The trace inner product is diagonal in the words of orthonormal unit copies.
`module: unit-code-ring.orthonormal` -/
theorem traceForm_comp_unitWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (a' : C) [ExactPairing z.1 a']
    {X : C} {ι : Type*} [DecidableEq ι] {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) (M : ℕ)
    (f g : z.1 ⟶ 𝟙_ C) (w w' : Fin M → ι) :
    traceForm a' (f ≫ unitWord v M w) (g ≫ unitWord v M w') =
      if w = w' then traceForm a' f g else 0 := by
  by_cases hw : w = w'
  · subst w'
    simp [traceForm, Category.assoc, unitWord_comp_dagger_assoc, hv]
  · have e : unitWord v M w' ≫ (unitWord v M w)† = 0 := by
      simpa [Ne.symm hw] using unitWord_comp_dagger hv M w' w
    simp [traceForm, trace, Category.assoc, ← Category.assoc (unitWord v M w'), e, hw]

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem bendLeft_unit_tensor (X X' V : C) [ExactPairing X X'] (z : Center C)
    (f : z.1 ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ X) (s : 𝟙_ C ⟶ V) (p : X' ⟶ 𝟙_ C)
    (hp : X' ◁ b ≫ ε_ X X' = (ρ_ X').hom ≫ p) :
    bendLeft X' (f ≫ (λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ s)) =
      p ▷ z.1 ≫ (λ_ z.1).hom ≫ f ≫ s := by
  rw [bendLeft]
  calc
    _ = X' ◁ f ⊗≫ ((X' ◁ b ≫ ε_ X X') ⊗ₘ s) ⊗≫ 𝟙 V := by monoidal
    _ = X' ◁ f ≫ p ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ s := by
      rw [hp, tensorHom_def, comp_whiskerRight]
      monoidal
    _ = _ := by rw [whisker_exchange_assoc p f]; monoidal

private theorem bend_unit_tensor (z : Center C) (X X' V : C) [ExactPairing X X']
    [IsStandard X X'] (f : z.1 ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ X) (s : 𝟙_ C ⟶ V) :
    bend ℂ z X X' V (f ≫ (λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ s)) =
      f ≫ (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ b) := by
  let p := transpose (𝟙_ C) X' b
  have cap : X' ◁ b ≫ ε_ X X' = (ρ_ X').hom ≫ p := by
    rw [(transpose_identities (X' := 𝟙_ C) (Y' := X') b).1]
    change p ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = _
    monoidal
  have cup : (ε_ X X')† ≫ p ▷ X = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ b := by
    rw [(transpose_identities (X' := 𝟙_ C) (Y' := X') b).2]
    change ((ρ_ (𝟙_ C)).hom)† ≫ (𝟙_ C) ◁ b = _
    rw [DaggerCategory.dagger_rightUnitor_hom, unitors_inv_equal]
  change 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫
    ((z.2.β X').hom ≫ bendLeft X' _) ▷ X = _
  rw [bendLeft_unit_tensor X X' V z f b s p cap, ← z.2.naturality_assoc,
    HalfBraiding.β_tensorUnit_hom]
  calc
    _ = 𝟙 z.1 ⊗≫ z.1 ◁ ((ε_ X X')† ≫ p ▷ X) ⊗≫ (f ≫ s) ▷ X := by monoidal
    _ = (ρ_ z.1).inv ≫ z.1 ◁ b ≫ (f ≫ s) ▷ X := by rw [cup]; monoidal
    _ = (ρ_ z.1).inv ≫ (f ≫ s) ▷ (𝟙_ C) ≫ V ◁ b := by rw [whisker_exchange (f ≫ s) b]
    _ = _ := by rw [comp_whiskerRight, tensorHom_def]; monoidal

set_option backward.isDefEq.respectTransparency false in
private theorem ringRotation_symm_comp_unitWord (z : Center C) (X X' : C)
    [ExactPairing X X'] [IsStandard X X'] {ι : Type*} (v : ι → (𝟙_ C ⟶ X))
    (M : ℕ) (f : z.1 ⟶ 𝟙_ C) (w : Fin M → ι) :
    (ringRotation z X X' M).symm (f ≫ unitWord v M w) =
      f ≫ unitWord v M (w ∘ finRotate M) := by
  cases M with
  | zero => simp
  | succ M =>
    rw [ringRotation_succ_symm_apply, unitWord_succ]
    rw [bend_unit_tensor z X X' (tensorPow X M) f (v (w 0)) (unitWord v M (Fin.tail w))]
    have hw : Fin.append (Fin.tail w) (fun _ : Fin 1 ↦ w 0) = w ∘ finRotate (M + 1) := by
      rw [Fin.append_right_eq_snoc, Fin.snoc_eq_cons_rotate, Fin.cons_self_tail]
      rfl
    rw [← hw]
    have happ := unitWord_append v (rfl : M + 1 = M + 1) (Fin.tail w) (fun _ ↦ w 0)
    change _ = unitWord v (M + 1) (Fin.append (Fin.tail w) (fun _ : Fin 1 ↦ w 0)) at happ
    rw [← happ, unitWord_one]
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
      tensorHom_comp_whiskerLeft_assoc]

-- The interface supplies unitarity, although the word calculation only uses naturality.
set_option linter.unusedVariables false in
/-- Positive rotation shifts the letters by one site.
`module: unit-code-ring.rotation` -/
theorem ringRotation_comp_unitWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (X X' : C) [ExactPairing X X'] [IsStandard X X']
    {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) (M : ℕ) (f : z.1 ⟶ 𝟙_ C) (w : Fin M → ι) :
    ringRotation z X X' M (f ≫ unitWord v M w) = f ≫ unitWord v M (w ∘ (finRotate M).symm) := by
  apply (ringRotation z X X' M).symm.injective
  rw [LinearEquiv.symm_apply_apply, ringRotation_symm_comp_unitWord]
  congr 2
  funext i
  exact congrArg w ((finRotate M).symm_apply_apply i).symm

private theorem zpow_ringRotation_comp_unitWord (z : Center C) (hz : z.2.IsUnitary) (X X' : C)
    [ExactPairing X X'] [IsStandard X X'] {ι : Type*} (v : ι → (𝟙_ C ⟶ X))
    (M : ℕ) (j : ℤ) (f : z.1 ⟶ 𝟙_ C) (w : Fin M → ι) :
    (ringRotation z X X' M ^ j) (f ≫ unitWord v M w) =
      f ≫ unitWord v M (w ∘ ⇑(finRotate M ^ (-j))) := by
  have hp (U : (z.1 ⟶ tensorPow X M) ≃ₗ[ℂ] (z.1 ⟶ tensorPow X M)) (σ : Equiv.Perm (Fin M))
      (hU : ∀ w, U (f ≫ unitWord v M w) = f ≫ unitWord v M (w ∘ σ))
      (n : ℕ) : (U ^ n) (f ≫ unitWord v M w) = f ≫ unitWord v M (w ∘ ⇑(σ ^ n)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hU, pow_succ]
      rfl
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · rw [zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    exact hp _ _ (ringRotation_comp_unitWord z hz X X' v M f) n
  · rw [neg_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
    exact hp _ _ (ringRotation_symm_comp_unitWord z X X' v M f) n

/-- An arc operator acts by the given matrix in the arc coordinates of a code word.
`module: unit-code-ring.arc` -/
theorem arcOp_comp_unitWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (X X' : C) [ExactPairing X X'] [IsStandard X X']
    {ι : Type*} [Fintype ι] (v : ι → (𝟙_ C ⟶ X)) {k n M : ℕ} (h : k + n = M)
    (T : tensorPow X k ⟶ tensorPow X k) (t : (Fin k → ι) → (Fin k → ι) → ℂ)
    (hT : ∀ u, unitWord v k u ≫ T = ∑ u', t u u' • unitWord v k u') (j : ℤ)
    (f : z.1 ⟶ 𝟙_ C) (u : Fin k → ι) (r : Fin n → ι) :
    arcOp z X X' h j T
      (f ≫ unitWord v M (Fin.append u r ∘ Fin.cast h.symm ∘ ⇑(finRotate M ^ (-j)))) =
      ∑ u', t u u' •
        (f ≫ unitWord v M (Fin.append u' r ∘ Fin.cast h.symm ∘ ⇑(finRotate M ^ (-j)))) := by
  let w (a : Fin k → ι) := Fin.append a r ∘ Fin.cast h.symm
  have cancel (g : z.1 ⟶ tensorPow X M) :
      (ringRotation z X X' M ^ (-j)) ((ringRotation z X X' M ^ j) g) = g := by
    rw [← mul_apply_eq_comp, zpow_neg, inv_mul_cancel, one_apply_eq_self]
  change arcOp z X X' h j T (f ≫ unitWord v M (w u ∘ _)) =
    ∑ a, t u a • (f ≫ unitWord v M (w a ∘ _))
  simp only [← zpow_ringRotation_comp_unitWord z hz X X' v M j f, arcOp_apply, cancel,
    ← _root_.map_smul, ← map_sum]
  congr 1
  dsimp only [w]
  simp only [← unitWord_append v h, Category.assoc, Iso.hom_inv_id_assoc,
    tensorHom_comp_whiskerRight_assoc, hT, sum_tensor, Preadditive.comp_sum, Preadditive.sum_comp]
  congr 1
  funext a
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

open Classical in
/-- An arc operator replaces the letters on its arc and keeps the others.
Auxiliary to `module: unit-code-ring.arc`. -/
theorem arcOp_comp_unitWord_eq_sum (z : Center C) (hz : z.2.IsUnitary) (X X' : C)
    [ExactPairing X X'] [IsStandard X X'] {ι : Type*} [Fintype ι] (v : ι → (𝟙_ C ⟶ X))
    {k l N : ℕ} (h : k + l = N)
    (T : tensorPow X k ⟶ tensorPow X k) (t : (Fin k → ι) → (Fin k → ι) → ℂ)
    (hT : ∀ a, unitWord v k a ≫ T = ∑ a', t a a' • unitWord v k a') (j : ℤ)
    (f : z.1 ⟶ 𝟙_ C) (u : Fin N → ι) :
    arcOp z X X' h j T (f ≫ unitWord v N u) =
      ∑ w, (if ∀ i ∉ Set.range (finWindow h j), u i = w i then
        t (u ∘ finWindow h j) (w ∘ finWindow h j) else 0) • (f ≫ unitWord v N w) := by
  have hwin := finWindow_injective h j
  have key := arcOp_comp_unitWord z hz X X' v h T t hT j f (u ∘ finWindow h j)
    (fun i ↦ u ((finRotate N ^ j) (Fin.cast h (Fin.natAdd k i))))
  rw [← eq_append_of_eq_off_finWindow h j u u fun _ _ ↦ rfl] at key
  rw [key, ← hwin.sum_smul_extend (t (u ∘ finWindow h j)) (fun w ↦ f ≫ unitWord v N w) u]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha := eq_append_of_eq_off_finWindow h j u (Function.extend (finWindow h j) a u)
    fun i hi ↦ (Function.extend_apply' _ _ _ hi).symm
  rw [Function.extend_comp hwin a u] at ha
  rw [← ha]

/-- A gate acts on the words of orthonormal unit copies by its matrix.
Auxiliary to `module: unit-code-ring.arc`. -/
theorem unitWord_comp_wordGate {B : C} {ι : Type*} [Fintype ι] {b : ι → (𝟙_ C ⟶ B)}
    (hb : IsUnitCopies b) (k : ℕ) (t : Matrix (Fin k → ι) (Fin k → ι) ℂ) (u : Fin k → ι) :
    unitWord b k u ≫ wordGate b k t = ∑ w, t u w • unitWord b k w := by
  classical
  simp only [wordGate, Preadditive.comp_sum, Linear.comp_smul, unitWord_comp_dagger_assoc hb,
    ite_comp, Category.id_comp, Limits.zero_comp, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  simp

end CategoryTheory.Center
