/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GroupCode
public import CftAnyons.Defs.MarkWave
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Results.Carrier.NeutralRingSchedule

/-!
# The group code map of the neutral ring

The group code map is given on spin words, it is an isometry for orthonormal copies of the unit and
a unit vector of register amplitudes, and for the uniform mark wave it is a sum over the marked
group and its mark.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open scoped InnerProductSpace DaggerCategory

namespace CategoryTheory.Center

/-- The group code map on the basis. `module: group-code.apply` -/
theorem groupCode_apply {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {t n d : ℕ} [NeZero n] {Λ : Type*} [Fintype Λ]
    (g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)) (χ : (ZMod n → Λ) → ℂ) (w : ZMod n → Fin d) :
    groupCode g χ (spinWordBasis n d w) = (∑ l : ZMod n → Λ, χ l • (unitWord g n (fun i ↦
      (w (ZMod.finEquiv n i), l (ZMod.finEquiv n i))) ≫ (blockPowerIso Y t n).hom) :
        𝟙_ C ⟶ tensorPow Y (n * t)) := by
  change (EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.constr ℂ _ _ = _
  rw [show spinWordBasis n d w = (EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis w by
    simp [spinWordBasis], Module.Basis.constr_basis]
  rfl

section Isometry

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The trace for the unit puncture is the identity, since its solution of the conjugate equations
is normalised. A copy of the private lemma of the same name in `Results/Fusion/BankEmbedding.lean`,
which this module does not import. -/
private theorem trace_unitPairing (f : 𝟙_ C ⟶ 𝟙_ C) :
    @trace C _ _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit f = f := by
  change (ρ_ (𝟙_ C)).hom† ≫ (𝟙_ C) ◁ f ≫ (ρ_ (𝟙_ C)).hom = f
  have h : (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := by monoidal
  rw [h, DaggerCategory.dagger_leftUnitor_hom, leftUnitor_naturality]
  simp

/-- Orthonormal copies of the unit are orthonormal vectors of the neutral ring space. -/
private theorem inner_unitCopies {Y : C} {M : ℕ} {ι : Type*} [DecidableEq ι]
    {b : ι → (𝟙_ C ⟶ tensorPow Y M)} (hb : IsUnitCopies b) (x y : ι) :
    inner ℂ (E := NeutralRing C Y M) (b x) (b y) = if x = y then 1 else 0 := by
  change unitScalar (@trace C _ _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit (b y ≫ (b x)†)) = _
  rw [trace_unitPairing]
  split_ifs with h
  · rw [h, hb.1, unitScalar_id]
  · rw [hb.2 y x (Ne.symm h), map_zero]

/-- The regrouped words of orthonormal copies are orthonormal copies, indexed by the spin word and
the register configuration. -/
private theorem isUnitCopies_groupWord {Y : C} {t n d : ℕ} [NeZero n] {Λ : Type*}
    {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)} (hg : IsUnitCopies g) :
    IsUnitCopies fun z : (ZMod n → Fin d) × (ZMod n → Λ) ↦ unitWord g n (fun i ↦
      (z.1 (ZMod.finEquiv n i), z.2 (ZMod.finEquiv n i))) ≫ (blockPowerIso Y t n).hom := by
  have hρ : (blockPowerIso Y t n).hom ≫ (blockPowerIso Y t n).hom† = 𝟙 _ := by
    rw [blockPowerIso_isUnitary Y t n, Iso.hom_inv_id]
  have hw := hg.unitWord n
  refine ⟨fun z ↦ ?_, fun z z' hz ↦ ?_⟩ <;>
    rw [DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hρ]
  · exact hw.1 _
  · refine hw.2 _ _ fun h ↦ hz (Prod.ext ?_ ?_) <;> funext p <;>
      obtain ⟨i, rfl⟩ := (ZMod.finEquiv n).surjective p
    · exact congrArg (fun q ↦ q.1) (congrFun h i)
    · exact congrArg (fun q ↦ q.2) (congrFun h i)

end Isometry

/-- The group code map of unit copies and a unit vector is an isometry.
`module: group-code.isometry` -/
theorem groupCode_isometry {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {t n d : ℕ} [NeZero n] {Λ : Type*} [Fintype Λ]
    {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)} (hg : IsUnitCopies g)
    {χ : (ZMod n → Λ) → ℂ} (hχ : ∑ l, ‖χ l‖ ^ 2 = 1) :
    (groupCode g χ).adjoint ∘L groupCode g χ = 1 := by
  classical
  let e (w : ZMod n → Fin d) (l : ZMod n → Λ) : NeutralRing C Y (n * t) :=
    unitWord g n (fun i ↦ (w (ZMod.finEquiv n i), l (ZMod.finEquiv n i))) ≫
      (blockPowerIso Y t n).hom
  have he (w w' l l') : ⟪e w l, e w' l'⟫_ℂ = if w = w' ∧ l = l' then 1 else 0 :=
    (inner_unitCopies (isUnitCopies_groupWord hg) (w, l) (w', l')).trans
      (if_congr Prod.mk_inj rfl rfl)
  have ha (w) : groupCode g χ (spinWordBasis n d w) = ∑ l, χ l • e w l := groupCode_apply g χ w
  have hχ' : ∑ l, χ l * starRingEnd ℂ (χ l) = 1 := by
    simp only [Complex.mul_conj']
    exact_mod_cast hχ
  refine wordBasis_matrix_ext (b := spinWordBasis n d) (spinWordBasis n d) fun w w' ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ha, ha, sum_inner,
    one_apply_eq_self, orthonormal_iff_ite.1 (spinWordBasis n d).orthonormal]
  simp only [inner_sum, inner_smul_left, inner_smul_right, he]
  by_cases h : w = w' <;> simp [h, hχ']

/-- With the uniform wave the sum over configurations is the sum over the marked group and its mark.
`module: group-code.wave` -/
theorem groupCode_markWave {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {t n R d : ℕ} [NeZero n] (g : Fin d × Option (Fin R) → (𝟙_ C ⟶ tensorPow Y t))
    (w : ZMod n → Fin d) :
    groupCode g (markWave n R) (spinWordBasis n d w) =
      ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) • ∑ a : Fin n, ∑ i : Fin R,
        (unitWord g n (fun l ↦ (w (ZMod.finEquiv n l), if l = a then some i else none)) ≫
          (blockPowerIso Y t n).hom) : 𝟙_ C ⟶ tensorPow Y (n * t)) := by
  rw [groupCode_apply, sum_markWave_smul, ← (ZMod.finEquiv n).toEquiv.sum_comp]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 2 with l : 1
  by_cases h : l = a <;> simp [h]

end CategoryTheory.Center
