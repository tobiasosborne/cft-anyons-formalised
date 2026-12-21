/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.ForMathlib.LpDiagonal
public import CftAnyons.Results.Fusion.RingLocality
public import CftAnyons.Results.Fusion.SphericalTrace

/-! # Rules for natural families and the periodic bank -/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

namespace ExactPairing

/-- Two standard solutions for the same object induce the same trace form. `db: trace-form` -/
theorem traceForm_eq_of_isStandard {X Y X₁ X₂ : C}
    (P₁ : ExactPairing X X₁) (P₂ : ExactPairing X X₂)
    (h₁ : @IsStandard C _ _ _ X X₁ P₁) (h₂ : @IsStandard C _ _ _ X X₂ P₂) (f g : X ⟶ Y) :
    @traceForm C _ _ _ _ _ _ X Y X₁ P₁ f g = @traceForm C _ _ _ _ _ _ X Y X₂ P₂ f g := by
  unfold traceForm
  congr 1
  simpa only [Category.id_comp, Category.comp_id] using
    (@trace_comp_comm C _ _ _ _ _ _ X X X₂ X₁ P₂ P₁ h₂ h₁ (𝟙 X) (g ≫ f†))

end ExactPairing

namespace Center

private theorem ringSpace_dist (z : Center C) (a' Y : C) (n : ℕ)
    [ExactPairing z.1 a'] (x y : RingSpace z a' Y n) :
    dist x y = Real.sqrt (RCLike.re (traceForm a' (x - y) (x - y))) := by
  rw [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ), ringSpace_inner]

/-- The identity on the state's underlying morphism is isometric for two standard solutions.
`db: ring-hilbert-space` -/
theorem isometry_ringSpace_of_isStandard (z : Center C) {a₁ a₂ : C} (Y : C) (n : ℕ)
    (P₁ : ExactPairing z.1 a₁) (P₂ : ExactPairing z.1 a₂)
    (h₁ : @IsStandard C _ _ _ z.1 a₁ P₁) (h₂ : @IsStandard C _ _ _ z.1 a₂ P₂) :
    @Isometry (RingSpace z a₁ Y n) (RingSpace z a₂ Y n)
      (by letI := P₁; infer_instance) (by letI := P₂; infer_instance) (fun f ↦ f) := by
  refine @Isometry.of_dist_eq (RingSpace z a₁ Y n) (RingSpace z a₂ Y n)
    (by letI := P₁; infer_instance) (by letI := P₂; infer_instance) _ (fun x y ↦ ?_)
  rw [@ringSpace_dist C _ _ _ _ _ _ z a₂ Y n P₂ x y,
    @ringSpace_dist C _ _ _ _ _ _ z a₁ Y n P₁ x y]
  exact congrArg (fun t : ℂ ↦ Real.sqrt (RCLike.re t))
    (traceForm_eq_of_isStandard P₂ P₁ h₂ h₁ (x - y) (x - y))

private def precomp {Y : C} {n : ℕ} (p q : Puncture C) (φ : p.obj ⟶ q.obj)
    (f : RingSpace q.obj.obj q.dual Y n) : RingSpace p.obj.obj p.dual Y n := φ.hom.f ≫ f

private theorem inner_precomp {Y : C} {n : ℕ} (p q : Puncture C) (φ : p.obj ⟶ q.obj)
    (f : RingSpace q.obj.obj q.dual Y n) (g : RingSpace p.obj.obj p.dual Y n) :
    ⟪precomp p q φ f, g⟫_ℂ = ⟪f, precomp q p (φ†) g⟫_ℂ := by
  rw [ringSpace_inner p.dual, ringSpace_inner q.dual]
  apply congrArg unitScalar
  let a := φ.hom.f
  have hl : g ≫ (a ≫ f)† = (g ≫ f†) ≫ a† :=
    (congrArg (g ≫ ·) (DaggerCategory.dagger_comp a f)).trans (Category.assoc g f† a†).symm
  calc
    _ = trace p.obj.obj.1 p.dual ((g ≫ f†) ≫ a†) :=
      congrArg (trace p.obj.obj.1 p.dual) hl
    _ = trace q.obj.obj.1 q.dual (a† ≫ (g ≫ f†)) :=
      @trace_comp_comm C _ _ _ _ _ _ q.obj.obj.1 p.obj.obj.1 q.dual p.dual _ _ _ _
        a† (g ≫ f†)
    _ = _ := congrArg (trace q.obj.obj.1 q.dual) (Category.assoc a† g f†).symm

private theorem natural_star {Y : C} {n : ℕ} {T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n}
    (hT : IsNaturalFamily T) : IsNaturalFamily (star T) := by
  constructor
  · intro p q hpq
    simp [block_star, hT.1 q p (Ne.symm hpq)]
  · intro p q φ f
    let f' : RingSpace q.obj.obj q.dual Y n := f
    change block (star T) p p (precomp p q φ f') = precomp p q φ (block (star T) q q f')
    rw [block_star T p p, block_star T q q]
    refine ext_inner_left ℂ fun g ↦ ?_
    have hφ (x : RingSpace p.obj.obj p.dual Y n) (y : RingSpace q.obj.obj q.dual Y n) :
        ⟪x, precomp p q φ y⟫_ℂ = ⟪precomp q p (φ†) x, y⟫_ℂ := by
      simpa only [DaggerCategory.dagger_dagger] using (inner_precomp q p (φ†) x y).symm
    have hc : precomp q p (φ†) (block T p p g) = block T q q (precomp q p (φ†) g) :=
      (hT.2 q p (φ†) g).symm
    calc
      _ = ⟪block T p p g, precomp p q φ f'⟫_ℂ := (block T p p).adjoint_inner_right _ _
      _ = ⟪precomp q p (φ†) (block T p p g), f'⟫_ℂ := hφ _ _
      _ = ⟪block T q q (precomp q p (φ†) g), f'⟫_ℂ :=
        congrArg (fun x : RingSpace q.obj.obj q.dual Y n ↦ ⟪x, f'⟫_ℂ) hc
      _ = ⟪precomp q p (φ†) g, (block T q q).adjoint f'⟫_ℂ :=
        ((block T q q).adjoint_inner_right _ _).symm
      _ = _ := (hφ _ _).symm

/-- A natural family automatically has a natural adjoint. `db: natural-family-algebra` -/
theorem mem_naturalFamilyAlgebra_iff {Y : C} {n : ℕ}
    {T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n} :
    T ∈ naturalFamilyAlgebra C Y n ↔ IsNaturalFamily T :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, natural_star h⟩⟩

/-- The norm of a natural family is the supremum of its diagonal block norms.
`db: natural-family-algebra` -/
theorem norm_eq_iSup_block {Y : C} {n : ℕ} {T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n}
    (hT : T ∈ naturalFamilyAlgebra C Y n) : ‖T‖ = ⨆ p, ‖block T p p‖ := by
  have hb (p : Puncture C) : ‖block T p p‖ ≤ ‖T‖ := lp.norm_operatorBlock_le T p p
  have : Nonempty (Puncture C) := ⟨Puncture.unit⟩
  have hs : BddAbove (Set.range fun p ↦ ‖block T p p‖) := ⟨‖T‖, Set.forall_mem_range.2 hb⟩
  let c := ⨆ p, ‖block T p p‖
  have hc : 0 ≤ c := (norm_nonneg (block T .unit .unit)).trans (le_ciSup hs Puncture.unit)
  let B (p : Puncture C) := block T p p
  let A := lp.diagonal B hc (le_ciSup hs)
  have he : T = A := by
    apply lp.ext_operatorBlock
    intro p q
    by_cases hpq : p = q
    · subst q
      exact (lp.operatorBlock_diagonal_same B hc (le_ciSup hs) p).symm
    · exact (mem_naturalFamilyAlgebra_iff.mp hT).1 p q hpq |>.trans
        (lp.operatorBlock_diagonal_ne B hc (le_ciSup hs) hpq).symm
  refine le_antisymm ?_ (ciSup_le hb)
  calc
    ‖T‖ = ‖A‖ := congrArg norm he
    _ ≤ c := lp.norm_diagonal_le B hc (le_ciSup hs)

section Arc

variable (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ}
    [NeZero M] (h : m + n = M) (j : ZMod M)

omit [NeZero M] in
private theorem arcBlock_adjoint (p : Puncture C) (B : tensorPow Y m ⟶ tensorPow Y m) :
    (ringOp p.dual (arcOp p.obj.obj Y Y' h j.val B)).adjoint =
      ringOp p.dual (arcOp p.obj.obj Y Y' h j.val B†) := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ringSpace_inner, ringSpace_inner]
  exact traceForm_arcOp p.obj.obj p.obj.property p.dual Y Y' h j.val B f g

omit [IsStandard Y Y'] [NeZero M] in
/-- The identity has the arc block of the identity endomorphism at every start.
`db: arc-subalgebra` -/
theorem block_one_eq_arcOp (p : Puncture C) :
    block (1 : PunctureSum C Y M →L[ℂ] PunctureSum C Y M) p p =
      ringOp p.dual (arcOp p.obj.obj Y Y' h j.val (𝟙 (tensorPow Y m))) := by
  rw [block_one, arcOp_id, ringOp_id]

/-- The identity belongs to every arc subalgebra. `db: arc-subalgebra` -/
theorem one_mem_arcSubalgebra : (1 : naturalFamilyAlgebra C Y M) ∈ arcSubalgebra Y Y' h j :=
  one_mem _

/-- The arc subalgebra consists of the families represented by a common arc endomorphism.
`db: arc-subalgebra` -/
theorem mem_arcSubalgebra_iff (T : naturalFamilyAlgebra C Y M) :
    T ∈ arcSubalgebra Y Y' h j ↔
      ∃ B : tensorPow Y m ⟶ tensorPow Y m, ∀ p : Puncture C,
        block (T : PunctureSum C Y M →L[ℂ] _) p p =
          ringOp p.dual (arcOp p.obj.obj Y Y' h j.val B) := by
  let S : StarSubalgebra ℂ (naturalFamilyAlgebra C Y M) :=
    { carrier := {U | ∃ B : tensorPow Y m ⟶ tensorPow Y m, ∀ p : Puncture C,
        block (U : PunctureSum C Y M →L[ℂ] _) p p =
          ringOp p.dual (arcOp p.obj.obj Y Y' h j.val B)}
      mul_mem' := by
        rintro U V ⟨B, hB⟩ ⟨D, hD⟩
        refine ⟨D ≫ B, fun p ↦ ?_⟩
        change block ((U : PunctureSum C Y M →L[ℂ] _) * (V : PunctureSum C Y M →L[ℂ] _))
          p p = _
        rw [block_mul _ _ _ _ V.property.1.1, hB, hD, arcOp_comp, ringOp_comp]
        rfl
      add_mem' := by
        rintro U V ⟨B, hB⟩ ⟨D, hD⟩
        refine ⟨B + D, fun p ↦ ?_⟩
        change block ((U : PunctureSum C Y M →L[ℂ] _) + (V : PunctureSum C Y M →L[ℂ] _))
          p p = _
        rw [block_add, hB, hD, arcOp_add, ringOp_add]
      algebraMap_mem' := by
        intro c
        refine ⟨c • 𝟙 _, fun p ↦ ?_⟩
        change block (algebraMap ℂ (PunctureSum C Y M →L[ℂ] PunctureSum C Y M) c) p p = _
        rw [Algebra.algebraMap_eq_smul_one, block_smul, block_one_eq_arcOp Y Y' h j,
          arcOp_smul, ringOp_smul]
      star_mem' := by
        rintro U ⟨B, hB⟩
        refine ⟨B†, fun p ↦ ?_⟩
        change block (star (U : PunctureSum C Y M →L[ℂ] _)) p p = _
        rw [block_star, hB, arcBlock_adjoint] }
  change T ∈ StarAlgebra.adjoin ℂ (S : Set (naturalFamilyAlgebra C Y M)) ↔ T ∈ S
  rw [StarAlgebra.adjoin_eq]

end Arc

/-- Nested powers of a standard solution are standard. `db: dual-power-pairing` -/
theorem isStandard_tensorPowPairing (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (k : ℕ) :
    @IsStandard C _ _ _ (tensorPow D k).obj.1 (dualPow D' k).obj.1 (tensorPowPairing D D' k) := by
  induction k with
  | zero => exact isStandard_tensorUnit
  | succ k ih =>
    exact @isStandard_tensor C _ _ _ _ D.obj.1 D'.obj.1
      (tensorPow D k).obj.1 (dualPow D' k).obj.1 _ (tensorPowPairing D D' k) _ ih

end Center

end CategoryTheory
