/- Goal G19, sectors of the line. The category of sectors of the line and the output types of the
module sector-category. The category, the adjoint and the linear structure are proved here; every `sorry` is open.
Not part of the library: nothing imports this file. It was checked on 2026-12-23 with
`cd lean && CFTAF_ORCH=1 scripts/lake.sh env lean ../briefs/g19-category.lean`.
Plan, state and next steps: audits/2026-12-23-sector-category-plan.md. -/
import CftAnyons.Defs.CompletelyRationalMobiusNet
import CftAnyons.Defs.LocalisedEndomorphism
import CftAnyons.Defs.FusionCategory
import CftAnyons.Defs.Dagger.Basic
import CftAnyons.Defs.Dagger.Linear
import CftAnyons.Defs.Dagger.Monoidal
import CftAnyons.Defs.Dagger.Positive
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

open CategoryTheory MonoidalCategory Set
open scoped DaggerCategory

universe w
noncomputable section
namespace CftAnyons
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace CircleNet

/-- `T` intertwines `ρ` and `σ` on the line. -/
def IsIntertwiner (A : CircleNet H) (ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, T * ρ a = σ a * T

/-- Haag duality on the line. -/
class HasLineDuality (A : CircleNet H) : Prop where
  mem_of_commute : ∀ J : ProperArc, J.IsBounded → ∀ c : H →L[ℂ] H,
    (∀ M : ProperArc, M.IsBounded → Disjoint (M : Set (OnePoint ℝ)) J →
      ∀ b ∈ A.algebras M, Commute b c) → c ∈ A.algebras J

/-- A sector of the line: a localised transportable endomorphism cut by a projection. -/
structure LineSector (A : CircleNet H) where
  toFun : (H →L[ℂ] H) → (H →L[ℂ] H)
  exists_arc : ∃ I, A.IsLocalisedIn toFun I
  transportable : A.IsTransportable toFun
  proj : H →L[ℂ] H
  isStarProjection : IsStarProjection proj
  intertwines : A.IsIntertwiner toFun toFun proj

namespace LineSector
variable {A : CircleNet H}

/-- morphisms -/
@[ext] structure Hom (X Y : LineSector A) where
  val : H →L[ℂ] H
  intertwines : A.IsIntertwiner X.toFun Y.toFun val
  comp_proj : val * X.proj = val
  proj_comp : Y.proj * val = val

instance : Category (LineSector A) where
  Hom := Hom
  id X := ⟨X.proj, X.intertwines, X.isStarProjection.isIdempotentElem, X.isStarProjection.isIdempotentElem⟩
  comp f g := ⟨g.val * f.val, fun J hJ a ha ↦ by
      rw [mul_assoc, f.intertwines J hJ a ha, ← mul_assoc, g.intertwines J hJ a ha, mul_assoc],
    by rw [mul_assoc, f.comp_proj], by rw [← mul_assoc, g.proj_comp]⟩
  id_comp f := Hom.ext f.comp_proj
  comp_id f := Hom.ext f.proj_comp
  assoc f g h := Hom.ext (mul_assoc _ _ _).symm

variable {X Y Z : LineSector A}
theorem hom_ext {f g : X ⟶ Y} (h : Hom.val f = Hom.val g) : f = g := Hom.ext h
@[simp] theorem val_comp (f : X ⟶ Y) (g : Y ⟶ Z) : Hom.val (f ≫ g) = Hom.val g * Hom.val f := rfl
@[simp] theorem val_id (X : LineSector A) : Hom.val (𝟙 X) = X.proj := rfl

theorem isIntertwiner_star {T : H →L[ℂ] H}
    (h : A.IsIntertwiner X.toFun Y.toFun T) : A.IsIntertwiner Y.toFun X.toFun (star T) := by
  obtain ⟨I, hX⟩ := X.exists_arc
  obtain ⟨I', hY⟩ := Y.exists_arc
  intro J hJ a ha
  have := congrArg star (h J hJ (star a) (star_mem ha))
  rwa [star_mul, star_mul, hX.rep.map_star J hJ a ha, hY.rep.map_star J hJ a ha, star_star,
    star_star, eq_comm] at this

theorem star_proj (X : LineSector A) : star X.proj = X.proj := X.isStarProjection.isSelfAdjoint

instance : DaggerCategory (LineSector A) where
  dagger f := ⟨star (Hom.val f), isIntertwiner_star (Hom.intertwines f),
    by simpa [star_proj] using congrArg star (Hom.proj_comp f),
    by simpa [star_proj] using congrArg star (Hom.comp_proj f)⟩
  dagger_comp f g := hom_ext (star_mul _ _)
  dagger_dagger f := hom_ext (star_star _)

/-- the operators of the morphisms -/
def homSubmodule (X Y : LineSector A) : Submodule ℂ (H →L[ℂ] H) where
  carrier := {T | A.IsIntertwiner X.toFun Y.toFun T ∧ T * X.proj = T ∧ Y.proj * T = T}
  add_mem' h h' := ⟨fun J hJ a ha ↦ by rw [add_mul, mul_add, h.1 J hJ a ha, h'.1 J hJ a ha],
    by rw [add_mul, h.2.1, h'.2.1], by rw [mul_add, h.2.2, h'.2.2]⟩
  zero_mem' := ⟨fun J hJ a ha ↦ by simp, by simp, by simp⟩
  smul_mem' c T h := ⟨fun J hJ a ha ↦ by rw [smul_mul_assoc, mul_smul_comm, h.1 J hJ a ha],
    by rw [smul_mul_assoc, h.2.1], by rw [mul_smul_comm, h.2.2]⟩

def homEquiv (X Y : LineSector A) : (X ⟶ Y) ≃ homSubmodule X Y where
  toFun f := ⟨Hom.val f, Hom.intertwines f, Hom.comp_proj f, Hom.proj_comp f⟩
  invFun T := ⟨T.1, T.2.1, T.2.2.1, T.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Preadditive (LineSector A) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp X Y Z f f' g := hom_ext (mul_add _ _ _)
  comp_add X Y Z f g g' := hom_ext (add_mul _ _ _)

instance : Linear ℂ (LineSector A) where
  homModule X Y :=
    { smul := fun c f ↦ (homEquiv X Y).symm (c • homEquiv X Y f)
      one_smul := fun f ↦ hom_ext (one_smul ℂ (Hom.val f))
      mul_smul := fun c d f ↦ hom_ext (mul_smul c d (Hom.val f))
      smul_zero := fun c ↦ hom_ext (smul_zero (A := H →L[ℂ] H) c)
      smul_add := fun c f g ↦ hom_ext (smul_add c (Hom.val f) (Hom.val g))
      add_smul := fun c d f ↦ hom_ext (add_smul c d (Hom.val f))
      zero_smul := fun f ↦ hom_ext (zero_smul ℂ (Hom.val f)) }
  smul_comp X Y Z r f g := hom_ext (mul_smul_comm _ _ _)
  comp_smul X Y Z f r g := hom_ext (smul_mul_assoc _ _ _)

/-- composition of sectors -/
def tensor [A.HasLineDuality] (X Y : LineSector A) : LineSector A where
  toFun := X.toFun ∘ Y.toFun
  exists_arc := sorry
  transportable := sorry
  proj := X.proj * X.toFun Y.proj
  isStarProjection := sorry
  intertwines := sorry

/-- the vacuum -/
def vacuum (A : CircleNet H) : LineSector A where
  toFun := id
  exists_arc := ⟨.ofIoo 0 1 one_pos, isLocalisedIn_id A _ (ProperArc.isBounded_ofIoo _ _ _)⟩
  transportable := isTransportable_id A
  proj := 1
  isStarProjection := .one _
  intertwines J hJ a ha := by simp

instance [A.HasLineDuality] : MonoidalCategoryStruct (LineSector A) where
  tensorObj := tensor
  tensorUnit := vacuum A
  whiskerLeft X Y Y' f := ⟨X.proj * X.toFun (Hom.val f), sorry, sorry, sorry⟩
  whiskerRight {X X'} f Y := ⟨Hom.val f * X.toFun Y.proj, sorry, sorry, sorry⟩
  associator X Y Z :=
    { hom := ⟨X.proj * X.toFun (Y.proj * Y.toFun Z.proj), sorry, sorry, sorry⟩
      inv := ⟨X.proj * X.toFun (Y.proj * Y.toFun Z.proj), sorry, sorry, sorry⟩
      hom_inv_id := sorry
      inv_hom_id := sorry }
  leftUnitor X :=
    { hom := ⟨X.proj, sorry, sorry, sorry⟩
      inv := ⟨X.proj, sorry, sorry, sorry⟩
      hom_inv_id := sorry
      inv_hom_id := sorry }
  rightUnitor X :=
    { hom := ⟨X.proj, sorry, sorry, sorry⟩
      inv := ⟨X.proj, sorry, sorry, sorry⟩
      hom_inv_id := sorry
      inv_hom_id := sorry }

instance [A.HasLineDuality] : MonoidalCategory (LineSector A) where
  tensorHom_def := sorry
  id_tensorHom_id := sorry
  tensorHom_comp_tensorHom := sorry
  whiskerLeft_id := sorry
  id_whiskerRight := sorry
  associator_naturality := sorry
  leftUnitor_naturality := sorry
  rightUnitor_naturality := sorry
  pentagon := sorry
  triangle := sorry

open Preadditive in
theorem val_tensorHom [A.HasLineDuality] {X X' Y Y' : LineSector A} (f : X ⟶ X') (g : Y ⟶ Y') :
    Hom.val (f ⊗ₘ g) = Hom.val f * X.toFun (Hom.val g) := sorry

theorem daggerPositive (A : CircleNet H) :
    ∃ _ : DaggerPreadditive (LineSector A), DaggerLinear ℂ (LineSector A) ∧
      DaggerPositive (LineSector A) := sorry

theorem daggerMonoidal (A : CircleNet H) [A.HasLineDuality] :
    ∃ _ : MonoidalPreadditive (LineSector A), MonoidalLinear ℂ (LineSector A) ∧
      DaggerMonoidal (LineSector A) := sorry

theorem exists_isUnitary_iff {X Y : LineSector A} (hX : X.proj = 1) (hY : Y.proj = 1) :
    (∃ i : X ≅ Y, i.IsUnitary) ↔ ∃ u ∈ unitary (H →L[ℂ] H), A.IsIntertwiner X.toFun Y.toFun u := sorry

end LineSector

end CircleNet
end CftAnyons
