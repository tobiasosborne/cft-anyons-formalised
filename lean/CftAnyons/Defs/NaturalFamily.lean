/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcOperator
public import CftAnyons.Defs.RingSpace
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Natural families of operators on punctured rings -/

@[expose] public section

universe v u
open CategoryTheory MonoidalCategory ExactPairing
open scoped DaggerCategory ENNReal InnerProductSpace

namespace CategoryTheory.Center

section Puncture
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

/-- A puncture: an object of the unitary centre with a standard solution of the conjugate
equations for its underlying object. `db: standard-puncture` -/
structure Puncture where
  /-- The object of the unitary centre. -/
  obj : (isUnitary C).FullSubcategory
  /-- The dual of the underlying object. -/
  dual : C
  /-- The solution of the conjugate equations. -/
  [pairing : ExactPairing obj.obj.1 dual]
  /-- It is standard. -/
  [isStandard : IsStandard obj.obj.1 dual]

attribute [instance] Puncture.pairing Puncture.isStandard

end Puncture

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The unit puncture. `db: unit-puncture` -/
noncomputable def Puncture.unit : Puncture C where
  obj := 𝟙_ _
  dual := 𝟙_ C
  pairing := exactPairingUnit
  isStandard := isStandard_tensorUnit

/-- The puncture `p ⊗ w` with the nested solution, given a proof that the nested solution is
standard. `db: puncture-tensor` -/
noncomputable def Puncture.tensor (p : Puncture C) (w : (isUnitary C).FullSubcategory) (w' : C)
    [ExactPairing w.obj.1 w'] (h : IsStandard (p.obj.obj.1 ⊗ w.obj.1) (w' ⊗ p.dual)) :
    Puncture C where
  obj := p.obj ⊗ w
  dual := w' ⊗ p.dual
  pairing := inferInstanceAs (ExactPairing (p.obj.obj.1 ⊗ w.obj.1) (w' ⊗ p.dual))
  isStandard := h

variable (C) in
/-- The Hilbert sum of the ring spaces of all punctures. `db: puncture-sum` -/
abbrev PunctureSum (Y : C) (n : ℕ) : Type _ :=
  lp (fun p : Puncture C ↦ RingSpace p.obj.obj p.dual Y n) 2

open scoped Classical in
/-- The block of an operator on the Hilbert sum from the puncture `q` to the puncture `p`.
`db: puncture-block` -/
noncomputable def block {Y : C} {n : ℕ} (T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n)
    (p q : Puncture C) : RingSpace q.obj.obj q.dual Y n →L[ℂ] RingSpace p.obj.obj p.dual Y n :=
  lp.evalCLM ℂ (fun r : Puncture C ↦ RingSpace r.obj.obj r.dual Y n) 2 p ∘L T ∘L
    lp.singleContinuousLinearMap ℂ (fun r : Puncture C ↦ RingSpace r.obj.obj r.dual Y n) 2 q

open Classical in
/-- Evaluation of a block on a vector. `db: puncture-block` -/
theorem block_apply {Y : C} {n : ℕ} (T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n)
    (p q : Puncture C) (x : RingSpace q.obj.obj q.dual Y n) :
    block T p q x = T (lp.single 2 q x) p := rfl

section Block

variable {Y : C} {n : ℕ} (S T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n)
  (p q : Puncture C)

/-- Blocks of sums. `db: puncture-block` -/
@[simp] theorem block_add : block (S + T) p q = block S p q + block T p q := rfl

/-- Blocks of scalar multiples. `db: puncture-block` -/
@[simp] theorem block_smul (c : ℂ) : block (c • T) p q = c • block T p q := rfl

/-- Blocks of the zero operator. `db: puncture-block` -/
@[simp] theorem block_zero : block (0 : PunctureSum C Y n →L[ℂ] PunctureSum C Y n) p q = 0 := rfl

/-- The diagonal block of the identity is the identity. `db: puncture-block` -/
@[simp] theorem block_one : block (1 : PunctureSum C Y n →L[ℂ] PunctureSum C Y n) p p = 1 := by
  classical
  ext x
  rw [block_apply]
  exact lp.single_apply_self (E := fun r : Puncture C ↦ RingSpace r.obj.obj r.dual Y n) 2 p x

/-- The off-diagonal blocks of the identity vanish. `db: puncture-block` -/
theorem block_one_ne (hpq : p ≠ q) :
    block (1 : PunctureSum C Y n →L[ℂ] PunctureSum C Y n) p q = 0 := by
  classical
  ext x
  rw [block_apply]
  exact lp.single_apply_ne (E := fun r : Puncture C ↦ RingSpace r.obj.obj r.dual Y n) 2 q x hpq

/-- The block of the product when the right factor is block diagonal. `db: puncture-block` -/
theorem block_mul (hT : ∀ i j, i ≠ j → block T i j = 0) :
    block (S * T) p q = block S p q ∘L block T q q := by
  classical
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h : T (lp.single 2 q x) = lp.single 2 q (block T q q x) := by
    refine lp.ext (funext fun i ↦ ?_)
    by_cases hi : i = q
    · subst i
      rw [lp.single_apply_self, block_apply]
    · rw [lp.single_apply_ne _ _ _ hi, ← block_apply, hT i q hi]
      rfl
  change S (T (lp.single 2 q x)) p = S (lp.single 2 q (block T q q x)) p
  rw [h]

private theorem inner_adjoint_single {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] (A : lp E 2 →L[ℂ] lp E 2) (i j : ι) (x : E j) (y : E i) :
    ⟪y, A.adjoint (lp.single 2 j x) i⟫_ℂ = ⟪A (lp.single 2 i y) j, x⟫_ℂ := by
  calc
    _ = ⟪lp.single 2 i y, A.adjoint (lp.single 2 j x)⟫_ℂ :=
      (lp.inner_single_left (𝕜 := ℂ) i y _).symm
    _ = ⟪A (lp.single 2 i y), lp.single 2 j x⟫_ℂ := A.adjoint_inner_right _ _
    _ = _ := lp.inner_single_right (𝕜 := ℂ) j x _

/-- The block of the adjoint is the adjoint of the transposed block. `db: puncture-block` -/
theorem block_star : block (star T) p q = (block T q p).adjoint := by
  classical
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  calc
    _ = ⟪block T q p y, x⟫_ℂ := inner_adjoint_single
      (E := fun r : Puncture C ↦ RingSpace r.obj.obj r.dual Y n) T p q x y
    _ = _ := ((block T q p).adjoint_inner_right y x).symm

end Block

/-- An operator on the Hilbert sum is a natural family if it is block diagonal and its diagonal
blocks commute with precomposition by every morphism of the unitary centre.
`db: natural-family` -/
def IsNaturalFamily {Y : C} {n : ℕ} (T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n) : Prop :=
  (∀ p q : Puncture C, p ≠ q → block T p q = 0) ∧
    ∀ (p q : Puncture C) (φ : p.obj ⟶ q.obj) (f : q.obj.obj.1 ⟶ tensorPow Y n),
      block T p p (φ.hom.f ≫ f) =
        (φ.hom.f ≫ (block T q q f : q.obj.obj.1 ⟶ tensorPow Y n) : RingSpace p.obj.obj p.dual Y n)

section Closure

variable {Y : C} {n : ℕ}

/-- Natural families are closed under products. `db: natural-family` -/
theorem IsNaturalFamily.mul {S T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n}
    (hS : IsNaturalFamily S) (hT : IsNaturalFamily T) : IsNaturalFamily (S * T) := by
  constructor
  · intro p q hpq
    rw [block_mul _ _ _ _ hT.1, hS.1 p q hpq, ContinuousLinearMap.zero_comp]
  · intro p q φ f
    rw [block_mul _ _ _ _ hT.1, block_mul _ _ _ _ hT.1]
    change block S p p (block T p p (φ.hom.f ≫ f)) = φ.hom.f ≫ block S q q (block T q q f)
    rw [hT.2 p q φ f, hS.2 p q φ (block T q q f)]

/-- Natural families are closed under sums. `db: natural-family` -/
theorem IsNaturalFamily.add {S T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n}
    (hS : IsNaturalFamily S) (hT : IsNaturalFamily T) : IsNaturalFamily (S + T) := by
  constructor
  · intro p q hpq
    simp [hS.1 p q hpq, hT.1 p q hpq]
  · intro p q φ f
    rw [block_add, block_add]
    change block S p p (φ.hom.f ≫ f) + block T p p (φ.hom.f ≫ f) =
      φ.hom.f ≫ (block S q q f + block T q q f)
    rw [hS.2 p q φ f, hT.2 p q φ f]
    exact (Preadditive.comp_add _ _ _ φ.hom.f (block S q q f) (block T q q f)).symm

/-- Scalar operators are natural families. `db: natural-family` -/
theorem isNaturalFamily_algebraMap (c : ℂ) :
    IsNaturalFamily (algebraMap ℂ (PunctureSum C Y n →L[ℂ] PunctureSum C Y n) c) := by
  rw [Algebra.algebraMap_eq_smul_one]
  constructor
  · intro p q hpq
    simp [block_one_ne p q hpq]
  · intro p q φ f
    rw [block_smul, block_smul, block_one, block_one]
    change c • (φ.hom.f ≫ f) = φ.hom.f ≫ (c • f)
    exact (Linear.comp_smul _ _ _ φ.hom.f c f).symm

private theorem continuous_block_apply (p q : Puncture C) (f : RingSpace q.obj.obj q.dual Y n) :
    Continuous (fun T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n ↦ block T p q f) := by
  classical
  change Continuous (fun T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n ↦
    lp.evalCLM ℂ (fun r : Puncture C ↦ RingSpace r.obj.obj r.dual Y n) 2 p
      (T (lp.single 2 q f)))
  let x : PunctureSum C Y n := lp.single 2 q f
  exact (lp.evalCLM ℂ _ 2 p).continuous.comp
    (ContinuousLinearMap.apply ℂ (PunctureSum C Y n) x).continuous

private theorem isClosed_naturalFamily :
    IsClosed {T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n | IsNaturalFamily T} := by
  simp only [IsNaturalFamily, Set.ofPred_and, ← Set.iInter_ofPred]
  apply IsClosed.inter
  · refine isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ ?_
    have h : {T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n | block T p q = 0} =
        ⋂ f, {T | block T p q f = 0} := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h f ↦ by rw [h]; rfl, fun h ↦ ContinuousLinearMap.ext h⟩
    rw [h]
    exact isClosed_iInter fun f ↦ isClosed_eq (continuous_block_apply p q f) continuous_const
  · refine isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ isClosed_iInter fun φ ↦
      isClosed_iInter fun f ↦ ?_
    let L : RingSpace q.obj.obj q.dual Y n →ₗ[ℂ] RingSpace p.obj.obj p.dual Y n :=
      Linear.leftComp ℂ (tensorPow Y n) φ.hom.f
    exact isClosed_eq (continuous_block_apply p p (φ.hom.f ≫ f))
      (L.toContinuousLinearMap.continuous.comp (continuous_block_apply q q f))

end Closure

variable (C) in
/-- The algebra of natural families: the operators `T` on the Hilbert sum such that `T` and `T†`
are natural families. That `T` alone suffices is a rule (`NaturalFamilyRules`).
`db: natural-family-algebra` -/
noncomputable def naturalFamilyAlgebra (Y : C) (n : ℕ) :
    StarSubalgebra ℂ (PunctureSum C Y n →L[ℂ] PunctureSum C Y n) where
  carrier := {T | IsNaturalFamily T ∧ IsNaturalFamily (star T)}
  mul_mem' := fun hS hT ↦ ⟨IsNaturalFamily.mul hS.1 hT.1, by
    rw [star_mul]
    exact IsNaturalFamily.mul hT.2 hS.2⟩
  add_mem' := fun hS hT ↦ ⟨IsNaturalFamily.add hS.1 hT.1, by
    rw [star_add]
    exact IsNaturalFamily.add hS.2 hT.2⟩
  algebraMap_mem' := fun c ↦ ⟨isNaturalFamily_algebraMap c, by
    simpa only [Algebra.algebraMap_eq_smul_one, star_smul, star_one] using
      (isNaturalFamily_algebraMap (C := C) (Y := Y) (n := n) (star c))⟩
  star_mem' := fun hT ↦ ⟨hT.2, by simpa only [star_star] using hT.1⟩

/-- Natural families form a norm-closed star subalgebra. `db: natural-family-algebra` -/
instance (Y : C) (n : ℕ) :
    IsClosed ((naturalFamilyAlgebra C Y n : Set (PunctureSum C Y n →L[ℂ] PunctureSum C Y n))) :=
  isClosed_naturalFamily.inter (isClosed_naturalFamily.preimage continuous_star)

noncomputable example (Y : C) (n : ℕ) : CStarAlgebra (naturalFamilyAlgebra C Y n) := inferInstance

/-- The projection to the neutral component: the block at the unit puncture.
`db: neutral-projection` -/
noncomputable def neutralProjection (Y : C) (n : ℕ) : naturalFamilyAlgebra C Y n →⋆ₐ[ℂ]
    (RingSpace (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y n →L[ℂ]
      RingSpace (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y n) where
  toFun T := block (T : PunctureSum C Y n →L[ℂ] _) .unit .unit
  map_one' := block_one (Y := Y) (n := n) (Puncture.unit (C := C))
  map_mul' S T := by
    change block ((S : PunctureSum C Y n →L[ℂ] _) * (T : PunctureSum C Y n →L[ℂ] _))
      .unit .unit = _
    exact block_mul _ _ .unit .unit T.property.1.1
  map_zero' := block_zero (Y := Y) (n := n) (Puncture.unit (C := C)) Puncture.unit
  map_add' S T := by
    change block ((S : PunctureSum C Y n →L[ℂ] _) + (T : PunctureSum C Y n →L[ℂ] _))
      .unit .unit = _
    rw [block_add]
  commutes' c := by
    change block (algebraMap ℂ (PunctureSum C Y n →L[ℂ] _) c) .unit .unit = _
    simp only [Algebra.algebraMap_eq_smul_one, block_smul, block_one]
  map_star' T := by
    change block (star (T : PunctureSum C Y n →L[ℂ] _)) .unit .unit =
      (block (T : PunctureSum C Y n →L[ℂ] _) .unit .unit).adjoint
    rw [block_star]

/-- The arc subalgebra for the `m` cells `j, …, j + m - 1` of a ring of `M = m + n` cells
(zero-based; W18's one-based start `j` is `j - 1` here): the star subalgebra generated by the
natural families that act on every puncture as the arc operator of one endomorphism of `Y^m`.
That it consists exactly of those families is a rule (`NaturalFamilyRules`).
`db: arc-subalgebra` -/
noncomputable def arcSubalgebra (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ}
    [NeZero M] (h : m + n = M) (j : ZMod M) : StarSubalgebra ℂ (naturalFamilyAlgebra C Y M) :=
  StarAlgebra.adjoin ℂ {T | ∃ B : tensorPow Y m ⟶ tensorPow Y m, ∀ p : Puncture C,
    block (T : PunctureSum C Y M →L[ℂ] _) p p = ringOp p.dual (arcOp p.obj.obj Y Y' h j.val B)}

end CategoryTheory.Center
