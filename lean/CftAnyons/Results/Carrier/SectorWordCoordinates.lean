/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorWord
public import CftAnyons.Results.Fusion.ObjectWords
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import CftAnyons.ForMathlib.OrthogonalFamilyTensor

/-!
# Coordinates of the word sectors of a ring of charged letters

Module `sector-word-coordinates`. The object of a decorated letter does not depend on its payload,
so all choices of data in a clock word `w` share one object `A`. The sector of `w` is the Hilbert
space of the morphisms from the puncture to `A`, tensor the free choice of data. Different words
have orthogonal sectors, also when they differ only in a candidate.

## Main results

* `CategoryTheory.IsObjectCopies.exists_homSpace_linearIsometry`: finitely many orthonormal copies
  of one object `A` in `Y` give an isometry of `HomSpace a a' A ⊗[ℂ] EuclideanSpace ℂ S` into
  `HomSpace a a' Y`.
* `CategoryTheory.Center.exists_wordSector_coordinates`: the coordinates of a word sector.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Copies

variable {a a' A B Y : C} [ExactPairing a a']

/-- Composition with an isometry preserves the trace form. -/
private theorem traceForm_comp_of_isometry {u : A ⟶ Y} (hu : u ≫ u† = 𝟙 A) (f g : a ⟶ A) :
    traceForm a' (f ≫ u) (g ≫ u) = traceForm a' f g := by
  simp [traceForm, reassoc_of% hu]

/-- Morphisms through orthogonal summands are orthogonal for the trace form. -/
private theorem traceForm_comp_eq_zero {u : A ⟶ Y} {t : B ⟶ Y} (h : t ≫ u† = 0) (f : a ⟶ A)
    (g : a ⟶ B) : traceForm a' (f ≫ u) (g ≫ t) = 0 := by
  simp [traceForm, trace, reassoc_of% h]

/-- Finitely many orthonormal copies `u s` of one object `A` in `Y` give an isometry from
`HomSpace a a' A ⊗[ℂ] EuclideanSpace ℂ S` into `HomSpace a a' Y`. Its range is the span of the
morphisms `f ≫ u s`. -/
theorem IsObjectCopies.exists_homSpace_linearIsometry {S : Type*} [Fintype S] {u : S → (A ⟶ Y)}
    (hu : IsObjectCopies u) :
    ∃ Φ : HomSpace a a' A ⊗[ℂ] EuclideanSpace ℂ S →ₗᵢ[ℂ] HomSpace a a' Y,
      (∀ (f : a ⟶ A) (c : EuclideanSpace ℂ S),
        Φ ((f : HomSpace a a' A) ⊗ₜ[ℂ] c) = ∑ s, c s • (f ≫ u s : a ⟶ Y)) ∧
      LinearMap.range Φ.toLinearMap =
        Submodule.span ℂ {ψ : HomSpace a a' Y | ∃ (s : S) (f : a ⟶ A), ψ = f ≫ u s} := by
  let W (s : S) : HomSpace a a' A →ₗᵢ[ℂ] HomSpace a a' Y :=
    LinearMap.isometryOfInner (E := HomSpace a a' A) (E' := HomSpace a a' Y)
      (Linear.rightComp ℂ a (u s)) (traceForm_comp_of_isometry (hu.1 s))
  exact OrthogonalFamily.exists_tensorProduct_linearIsometry (V := W) fun s t h f g ↦
    traceForm_comp_eq_zero (hu.2 t s h.symm) f g

end Copies

namespace Center

variable {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*}

/-- The words of the letters of one clock word are orthonormal copies of one object, labelled by the
choices of data. -/
private theorem isObjectCopies_payload {X : C} {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}
    (hv : IsObjectCopies v) (w : Fin (n * R) → ClockLetter Q (n * R)) :
    IsObjectCopies (A := fun _ : ∀ i, Payload n R V (w i).forget ↦
      wordObj (n * R) fun i ↦ T.obj (w i)) fun x ↦ objectWord (n * R) fun i ↦ v ⟨w i, x i⟩ :=
  ⟨fun x ↦ (IsObjectCopies.objectWord v hv (n * R)).1 fun i ↦ ⟨w i, x i⟩, fun x y h ↦
    (IsObjectCopies.objectWord v hv (n * R)).2 (fun i ↦ ⟨w i, x i⟩) (fun i ↦ ⟨w i, y i⟩) fun h' ↦
      h <| funext fun i ↦ eq_of_heq (Sigma.mk.inj (congrFun h' i)).2⟩

open Classical in
/-- The sector of the clock word `w` is the Hilbert space of the morphisms from the puncture to the
object of the word, tensor the free choice of data. The sectors of different words are orthogonal.
`module: sector-word-coordinates.coord` -/
theorem exists_wordSector_coordinates [Fintype V] (z : Center C) (a' X : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)
    (w : Fin (n * R) → ClockLetter Q (n * R)) :
    (∃ E : HomSpace z.1 a' (wordObj (n * R) fun i ↦ T.obj (w i)) ⊗[ℂ]
        EuclideanSpace ℂ (∀ i, Payload n R V (w i).forget) ≃ₗᵢ[ℂ] wordSector z a' X v w,
      ∀ (f : z.1 ⟶ wordObj (n * R) fun i ↦ T.obj (w i)) (x : ∀ i, Payload n R V (w i).forget),
        (E ((f : HomSpace z.1 a' _) ⊗ₜ[ℂ] EuclideanSpace.single x (1 : ℂ)) :
          RingSpace z a' X (n * R)) = f ≫ objectWord (n * R) fun i ↦ v ⟨w i, x i⟩) ∧
    ∀ w', w' ≠ w → wordSector z a' X v w ⟂ wordSector z a' X v w' := by
  constructor
  · obtain ⟨Φ, hΦ, hr⟩ :=
      (isObjectCopies_payload hv w).exists_homSpace_linearIsometry (a := z.1) (a' := a')
    refine ⟨Φ.equivRange.trans (LinearIsometryEquiv.ofEq _ _ hr), fun f x ↦ ?_⟩
    refine (hΦ f _).trans ?_
    simp
    rfl
  · intro w' hw
    refine Submodule.isOrtho_span.2 ?_
    rintro _ ⟨x, f, rfl⟩ _ ⟨y, g, rfl⟩
    exact traceForm_comp_eq_zero ((IsObjectCopies.objectWord v hv (n * R)).2 (fun i ↦ ⟨w' i, y i⟩)
      (fun i ↦ ⟨w i, x i⟩) fun h ↦ hw <| funext fun i ↦ congrArg Sigma.fst (congrFun h i)) f g

end Center

end CategoryTheory
