/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.UnitaryFusion.UnitBlock
public import CftAnyons.ForMathlib.FinRotate
public import CftAnyons.Results.Carrier.NeutralRingSchedule
public import CftAnyons.Results.Carrier.UnitCodeRing

/-!
# The idle comparison on the neutral ring

The comparison map sends a spin word to the uniform superposition of its idle words. It factors
through the decorated words, it is an isometry, and it turns the shift by one bin into the rotation
by `R` blocks. In the ring of the `n` groups of `R` blocks an idle word has one letter per spin.
-/

@[expose] public section

universe v u

open CftAnyons CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap

/-! ### Idle words -/

section Words

variable {n R d : ℕ} (hR : 0 < R)

/-- The idle word with the spin word `x` at the offset `0` and the mark at `j`. -/
private def idleWord (x : Fin n → Fin d) (j i : Fin (n * R)) : Letter n R (Fin d) :=
  idleLetter (i = j) (sparseWord ⟨0, hR⟩ x i)

/-- An idle letter determines whether the site is marked, and its datum. -/
private theorem idleLetter_inj {V : Type*} {p q : Prop} [Decidable p] [Decidable q] {x y : Option V}
    (h : (idleLetter p x : Letter n R V) = idleLetter q y) : (p ↔ q) ∧ x = y := by
  have h₁ := congrArg (fun l ↦ l.1) h
  have h₂ := congrArg (fun l ↦ List.ofFn l.2.1) h
  have hl (p : Prop) [Decidable p] (x : Option V) :
      List.ofFn (idleLetter p x : Letter n R V).2.1 = [x] := by
    by_cases hp : p
    · rw [idleLetter_pos hp]
      rfl
    · rw [idleLetter_neg hp]
      rfl
  refine ⟨?_, by simpa [hl] using h₂⟩
  by_cases hp : p <;> by_cases hq : q <;> simp [idleLetter, hp, hq] at h₁ ⊢

private theorem idleLetter_congr {V : Type*} {p q : Prop} [Decidable p] [Decidable q]
    {x y : Option V} (h : p ↔ q) (hx : x = y) :
    (idleLetter p x : Letter n R V) = idleLetter q y := by
  subst hx
  by_cases hp : p
  · rw [idleLetter_pos hp, idleLetter_pos (h.1 hp)]
  · rw [idleLetter_neg hp, idleLetter_neg (mt h.2 hp)]

private theorem idleWord_eq_iff {x y : Fin n → Fin d} {j k : Fin (n * R)} :
    idleWord hR x j = idleWord hR y k ↔ x = y ∧ j = k := by
  refine ⟨fun h ↦ ⟨funext fun g ↦ ?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · have := (idleLetter_inj (congrFun h (finProdFinEquiv (g, ⟨0, hR⟩)))).2
    simpa [sparseWord_finProdFinEquiv] using this
  · exact ((idleLetter_inj (congrFun h j)).1.1 rfl)

private theorem val_finRotate_pow {N : ℕ} (a : ℕ) (j : Fin N) :
    ((finRotate N ^ a : Equiv.Perm (Fin N)) j : ℕ) = (j.val + a) % N := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod]
    rfl

include hR in
/-- The shift by `R` sites moves every bin to the next one and keeps the offset. -/
private theorem finRotate_pow_finProdFinEquiv (g : Fin n) (r : Fin R) :
    (finRotate (n * R) ^ R) (finProdFinEquiv (g, r)) = finProdFinEquiv (finRotate n g, r) := by
  apply Fin.ext
  rw [val_finRotate_pow]
  simp only [finProdFinEquiv_apply_val, val_finRotate]
  rw [show (r : ℕ) + R * g + R = r + R * (g + 1) by ring, Nat.mul_comm n R, Nat.mod_mul,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt, Nat.add_mul_div_left _ _ hR,
    Nat.div_eq_of_lt r.isLt, Nat.zero_add]

private theorem finEquiv_finRotate [NeZero n] (g : Fin n) :
    ZMod.finEquiv n (finRotate n g) = ZMod.finEquiv n g + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [finRotate_apply]
  rfl

/-- The shift of an idle word by `R` sites shifts the spin word by one bin and the mark by `R`
sites. -/
private theorem idleWord_shift [NeZero n] (w : ZMod n → Fin d) (j : Fin (n * R)) :
    idleWord hR (w ∘ ZMod.finEquiv n) j ∘ ⇑(finRotate (n * R) ^ R)⁻¹ =
      idleWord hR ((fun i ↦ w (i - 1)) ∘ ZMod.finEquiv n) ((finRotate (n * R) ^ R) j) := by
  funext i
  obtain ⟨t, rfl⟩ := (finRotate (n * R) ^ R).surjective i
  rw [Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  obtain ⟨⟨g, r⟩, rfl⟩ := finProdFinEquiv.surjective t
  simp only [idleWord, (finRotate (n * R) ^ R).apply_eq_iff_eq]
  rw [finRotate_pow_finProdFinEquiv hR, sparseWord_finProdFinEquiv, sparseWord_finProdFinEquiv]
  simp only [Function.comp_apply, finEquiv_finRotate, add_sub_cancel_right]

end Words

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-! ### The outputs -/

private theorem spin_ext {n d : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : SpinWords n d →L[ℂ] F}
    (h : ∀ w, S (EuclideanSpace.single w 1) = T (EuclideanSpace.single w 1)) : S = T :=
  wordBasis_ext (b := spinWordBasis n d) fun w ↦ by
    simpa [OrthonormalBasis.coe_toHilbertBasis] using h w

/-- The comparison map factors through the comparison map on words.
`module: neutral-ring-idle.words` -/
theorem idleComparison_eq {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (B : C)
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] {n R d : ℕ} [NeZero n] (hR : 0 < R)
    (b : Letter n R (Fin d) → (𝟙_ C ⟶ B)) :
    idleComparison B hR b = wordToRing B b ∘L wordComparison hR := by
  classical
  refine spin_ext fun w ↦ (idleComparison_single B hR b w).trans ?_
  change _ = wordToRing B b (wordComparison hR (EuclideanSpace.single w 1))
  rw [wordComparison_single]
  simp only [map_smul_of_tower, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  convert (wordToRing_single B b _ _).symm

/-- The state of an idle word. -/
private def ket (B : C) {n R d : ℕ} (hR : 0 < R) (b : Letter n R (Fin d) → (𝟙_ C ⟶ B))
    (x : Fin n → Fin d) (j : Fin (n * R)) : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) :=
  unitWord b (n * R) (idleWord hR x j)

private theorem idleComparison_ket (B : C) [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] {n R d : ℕ}
    [NeZero n] (hR : 0 < R) (b : Letter n R (Fin d) → (𝟙_ C ⟶ B)) (w : ZMod n → Fin d) :
    idleComparison B hR b (EuclideanSpace.single w 1) =
      ((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) • ∑ j, ket B hR b (w ∘ ZMod.finEquiv n) j :=
  idleComparison_single B hR b w

/-- A standard pairing of the unit with itself has trace one. -/
private theorem traceForm_id_unit [ExactPairing (𝟙_ C) (𝟙_ C)] [IsStandard (𝟙_ C) (𝟙_ C)] :
    traceForm (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) = 1 := by
  let x := unitScalar ((λ_ (𝟙_ C)).inv ≫ ε_ (𝟙_ C) (𝟙_ C))
  let y := unitScalar (η_ (𝟙_ C) (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom)
  have hε : ε_ (𝟙_ C) (𝟙_ C) = x • (λ_ (𝟙_ C)).hom := by
    rw [← Category.comp_id (λ_ (𝟙_ C)).hom, ← Linear.comp_smul, unitScalar_smul_id]
    simp
  have hη : η_ (𝟙_ C) (𝟙_ C) = y • (λ_ (𝟙_ C)).inv := by
    rw [← Category.id_comp (λ_ (𝟙_ C)).inv, ← Linear.smul_comp, unitScalar_smul_id]
    simp
  have hxy : x * y = 1 := by
    have h := evaluation_coevaluation (𝟙_ C) (𝟙_ C)
    rw [hε, hη] at h
    have h' : (x * y) • 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) := by
      have hc : (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
          𝟙_ C ◁ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv := by monoidal
      simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul, smul_smul, hc] at h
      have h₂ := congrArg (fun f ↦ (λ_ (𝟙_ C)).inv ≫ f ≫ (ρ_ (𝟙_ C)).hom) h
      simpa [mul_comm] using h₂
    simpa using congrArg unitScalar h'
  have h₁ : trace (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = (star x * x) • 𝟙 (𝟙_ C) := by
    simp [trace, hε, smul_smul, mul_comm]
  have h₂ : trace (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = (y * star y) • 𝟙 (𝟙_ C) := by
    rw [IsStandard.trace_eq]
    simp [hη, smul_smul, mul_comm]
  have h₃ : star x * x = y * star y := by
    simpa using congrArg unitScalar (h₁.symm.trans h₂)
  have h₄ : (star x * x) * (star x * x) = 1 := by
    nth_rw 2 [h₃]
    calc _ = star (x * y) * (x * y) := by rw [star_mul]; ring
      _ = 1 := by simp [hxy]
  have h₅ : star x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [traceForm, DaggerCategory.dagger_id, Category.comp_id, h₁, map_smul, unitScalar_id,
    smul_eq_mul, mul_one]
  rw [h₅] at h₄ ⊢
  norm_cast at h₄ ⊢
  nlinarith [sq_nonneg ‖x‖]

private theorem inner_ket {B : C} [hp : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)]
    [hs : IsStandard (𝟙_ (Center C)).1 (𝟙_ C)] {n R d : ℕ} (hR : 0 < R)
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (x y : Fin n → Fin d)
    (j k : Fin (n * R)) :
    ⟪ket B hR b x j, ket B hR b y k⟫_ℂ = if x = y ∧ j = k then 1 else 0 := by
  classical
  have h := traceForm_comp_unitWord (𝟙_ (Center C)) (𝟙_ C) hb (n * R) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C))
    (idleWord hR x j) (idleWord hR y k)
  have h' : traceForm (X := (𝟙_ (Center C)).1) (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) = 1 :=
    @traceForm_id_unit C _ _ _ _ _ _ hp hs
  simp only [idleWord_eq_iff] at h
  rw [ringSpace_inner]
  refine Eq.trans ?_ (h.trans (by rw [h']))
  exact congrArg₂ (traceForm (X := (𝟙_ (Center C)).1) (𝟙_ C)) (Category.id_comp _).symm
    (Category.id_comp _).symm

private theorem ringRotation_pow_ket (B B' : C) [ExactPairing B B'] [IsStandard B B']
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] {n R d : ℕ} [NeZero n] (hR : 0 < R)
    (b : Letter n R (Fin d) → (𝟙_ C ⟶ B)) (w : ZMod n → Fin d) (j : Fin (n * R)) :
    (ringOp (𝟙_ C) (ringRotation (𝟙_ (Center C)) B B' (n * R)).toLinearMap ^ R)
        (ket B hR b (w ∘ ZMod.finEquiv n) j) =
      ket B hR b ((fun i ↦ w (i - 1)) ∘ ZMod.finEquiv n) ((finRotate (n * R) ^ R) j) := by
  have h (k : ℕ) (u : Fin (n * R) → Letter n R (Fin d)) :
      (ringOp (𝟙_ C) (ringRotation (𝟙_ (Center C)) B B' (n * R)).toLinearMap ^ k)
        (unitWord b (n * R) u : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) =
      (unitWord b (n * R) (u ∘ ⇑(finRotate (n * R) ^ k)⁻¹) :
        RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      refine (congrArg (ringOp (𝟙_ C) (ringRotation (𝟙_ (Center C)) B B' (n * R)).toLinearMap)
        ih).trans ?_
      have hr := ringRotation_comp_unitWord (𝟙_ (Center C)) (isUnitary C).prop_unit B B' b (n * R)
        (𝟙 (𝟙_ C)) (u ∘ ⇑(finRotate (n * R) ^ k)⁻¹)
      rw [pow_succ', mul_inv_rev]
      exact (congrArg (ringRotation (𝟙_ (Center C)) B B' (n * R)) (Category.id_comp _).symm).trans
        (hr.trans (Category.id_comp _))
  rw [ket, h, idleWord_shift]
  rfl

/-- The comparison map is an isometry that turns the shift by one bin into the rotation by `R`
blocks. `module: neutral-ring-idle.rotation` -/
theorem idleComparison_rotation {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (B B' : C)
    [ExactPairing B B'] [IsStandard B B']
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)]
    {n R d : ℕ} [NeZero n] (hR : 0 < R) {b : Letter n R (Fin d) → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b)
    {S : SpinWords n d →L[ℂ] SpinWords n d} (hS : IsBinShift (spinWordBasis n d) S) :
    let D := idleComparison B hR b
    let U := ringOp (𝟙_ C) (ringRotation (𝟙_ (Center C)) B B' (n * R)).toLinearMap
    adjoint D ∘L D = 1 ∧ (U ^ R) ∘L D = D ∘L S := by
  intro D U
  have hN : 0 < n * R := Nat.mul_pos (Nat.pos_of_neZero n) hR
  refine ⟨?_, spin_ext fun w ↦ ?_⟩
  · refine wordBasis_matrix_ext (b := spinWordBasis n d) (spinWordBasis n d) fun v w ↦ ?_
    simp only [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply]
    change ⟪_, adjoint D (D _)⟫_ℂ = ⟪_, EuclideanSpace.single w (1 : ℂ)⟫_ℂ
    rw [adjoint_inner_right, idleComparison_ket B hR b v, idleComparison_ket B hR b w,
      ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, sum_inner]
    simp only [inner_sum, inner_ket hR hb]
    have hvw : v ∘ ZMod.finEquiv n = w ∘ ZMod.finEquiv n ↔ v = w :=
      (ZMod.finEquiv n).surjective.injective_comp_right.eq_iff
    have hs : (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) * (n * R : ℕ)) = 1 := by
      have h : (Real.sqrt (n * R : ℕ))⁻¹ * ((Real.sqrt (n * R : ℕ))⁻¹ * (n * R : ℕ)) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne')]
      exact_mod_cast h
    by_cases h : v = w
    · subst h
      simpa using hs
    · simp [hvw, h, EuclideanSpace.inner_single_left]
  · have hSw : S (EuclideanSpace.single w 1) = EuclideanSpace.single (fun i ↦ w (i - 1)) 1 := by
      simpa [OrthonormalBasis.coe_toHilbertBasis] using hS w
    change (U ^ R) (D (EuclideanSpace.single w 1)) = D (S (EuclideanSpace.single w 1))
    rw [hSw, idleComparison_ket B hR b w, idleComparison_ket B hR b, map_smul_of_tower, map_sum]
    refine congrArg _ ((Finset.sum_congr rfl fun j _ ↦ ringRotation_pow_ket B B' hR b w j).trans ?_)
    exact Equiv.sum_comp (finRotate (n * R) ^ R) _

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem unitWord_comp {X : C} {ι κ : Type*} (v : ι → (𝟙_ C ⟶ X)) (φ : κ → ι) (M : ℕ)
    (w : Fin M → κ) : unitWord (fun k ↦ v (φ k)) M w = unitWord v M (φ ∘ w) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [unitWord_succ, unitWord_succ, ih]
    rfl

/-- The idle letters of a group are unit copies, and the comparison map in the words of the groups.
`module: neutral-ring-idle.groups` -/
theorem idleComparison_groups {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (B : C)
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] {n R d : ℕ} [NeZero n] (hR : 0 < R)
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) :
    IsUnitCopies (groupCopies b) ∧ ∀ w : ZMod n → Fin d,
      idleComparison B hR b (EuclideanSpace.single w 1) = ((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) •
        ∑ g : Fin n, ∑ i : Fin R,
          (unitWord (groupCopies b) n
              (fun l ↦ (w (ZMod.finEquiv n l), if l = g then some i else none)) ≫
            (blockPowerIso B R n).hom : 𝟙_ C ⟶ tensorPow B (n * R)) := by
  refine ⟨?_, fun w ↦ (idleComparison_ket B hR b w).trans (congrArg _ ?_)⟩
  · have hinj : Function.Injective fun (p : Fin d × Option (Fin R)) (i : Fin R) ↦
        (idleLetter (p.2 = some i) (if i.val = 0 then some p.1 else none) :
          Letter n R (Fin d)) := by
      intro p q h
      have h' (i : Fin R) := idleLetter_inj (congrFun h i)
      refine Prod.ext (by simpa using (h' ⟨0, hR⟩).2) (Option.ext fun i ↦ by simpa using (h' i).1)
    have hw := hb.unitWord R
    exact ⟨fun p ↦ hw.1 _, fun p q h ↦ hw.2 _ _ (hinj.ne h)⟩
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    let φ (p : Fin d × Option (Fin R)) (i : Fin R) : Letter n R (Fin d) :=
      idleLetter (p.2 = some i) (if i.val = 0 then some p.1 else none)
    refine Eq.trans ?_ ((congrArg (· ≫ (blockPowerIso B R n).hom)
      (unitWord_comp (unitWord b R) φ n _)).trans
        (unitWord_unitWord_comp_blockPowerIso b R n _)).symm
    refine congrArg (unitWord b (n * R)) (funext fun i ↦ ?_)
    obtain ⟨⟨l, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hlr := finProdFinEquiv.symm_apply_apply (l, r)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at hlr
    simp only [idleWord, sparseWord_finProdFinEquiv, hlr.1, hlr.2, φ, Function.comp_apply]
    refine idleLetter_congr ?_ (by simp [Fin.ext_iff])
    rw [finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs with h <;> simp [h, eq_comm]

-- In finite-dimensional Hilbert spaces: spin words of length two, groups of three blocks, and the
-- swap of the two bins, on a block with one unit copy per decorated letter.
example : ∃ (B B' : GradedHilb Unit) (_ : ExactPairing B B') (_ : IsStandard B B')
    (_ : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)))
    (b : Letter 2 3 (Fin 2) → (𝟙_ (GradedHilb Unit) ⟶ B)) (S : SpinWords 2 2 →L[ℂ] SpinWords 2 2),
    let D := idleComparison B (by decide : 0 < 3) b
    let U := ringOp (𝟙_ _) (ringRotation (𝟙_ (Center (GradedHilb Unit))) B B' (2 * 3)).toLinearMap
    IsUnitCopies b ∧ IsBinShift (spinWordBasis 2 2) S ∧ S ≠ 1 ∧
      adjoint D ∘L D = 1 ∧ (U ^ 3) ∘L D = D ∘L S := by
  classical
  obtain ⟨B, B', hB, hB', b, hb⟩ := GradedHilb.exists_isUnitCopies (Letter 2 3 (Fin 2))
  let e : (ZMod 2 → Fin 2) ≃ (ZMod 2 → Fin 2) := (Equiv.addRight 1).arrowCongr (Equiv.refl _)
  let S := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toContinuousLinearEquiv.toContinuousLinearMap
  have hS (w : ZMod 2 → Fin 2) : S (EuclideanSpace.single w 1) =
      EuclideanSpace.single (fun i ↦ w (i - 1)) 1 := by
    refine (LinearIsometryEquiv.piLpCongrLeft_single e w (1 : ℂ)).trans ?_
    refine congrArg (fun v ↦ EuclideanSpace.single v (1 : ℂ)) (funext fun i ↦ ?_)
    simp [e, Equiv.arrowCongr, sub_eq_add_neg]
  have hS' : IsBinShift (spinWordBasis 2 2) S := fun w ↦ by
    simpa [OrthonormalBasis.coe_toHilbertBasis] using hS w
  let : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)) := exactPairingUnit
  have : IsStandard (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)) :=
    isStandard_tensorUnit
  refine ⟨B, B', hB, hB', _, b, S, hb, hS', fun h ↦ ?_, idleComparison_rotation B B' _ hb hS'⟩
  have h₁ := hS (Pi.single 0 1)
  rw [h, one_apply_eq_self] at h₁
  have h₂ := congrArg (fun f : SpinWords 2 2 ↦ f (Pi.single 0 1)) h₁
  have h₃ : (Pi.single 0 1 : ZMod 2 → Fin 2) ≠
      fun i ↦ (Pi.single 0 1 : ZMod 2 → Fin 2) (i - 1) := by decide
  simp [h₃] at h₂

end CategoryTheory.Center
