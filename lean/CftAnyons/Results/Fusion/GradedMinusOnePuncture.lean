/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GeneratingSite
public import CftAnyons.Defs.TwistMatching
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.UnitaryFusion.GradedHilb
import CftAnyons.Results.Fusion.ChargedLetters
import CftAnyons.Results.Fusion.MinusOneMatching

/-!
# A puncture of twist minus one over the group of two elements

Module `graded-minus-one-puncture`. In the category of finite-dimensional Hilbert spaces graded by
`ℤˣ = {1, -1}` let `a` be the line of degree `-1`. The half-braiding `a ⊗ X ⟶ X ⊗ a` that exchanges
the factors and multiplies a basis vector of `X` by its degree makes `a` a simple puncture with
inverse twist `-1`. Only this one object of the centre is constructed, the centre is not classified.

## Main results

* `CategoryTheory.Center.exists_puncture_inverseTwist_eq_neg`: the puncture.
* `CategoryTheory.Center.exists_site_matching_gradedHilb`: with the unit puncture it matches the
  spins `0` and `1/2`, and there is a generating unit site.
-/

@[expose] public section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing GradedHilb Matrix
open scoped DaggerCategory

section Weighted

variable {G : Type*} {X Y Z : GradedHilb G}

/-- `f` maps the basis vector `x` to `k x` times the basis vector `e x`. -/
private def IsWeighted (f : X ⟶ Y) (e : X.ι → Y.ι) (k : X.ι → ℂ) : Prop :=
  ∀ x y, mat f x y = if e x = y then k x else 0

/-- The morphism that maps the basis vector `x` to `k x` times the basis vector `e x`. -/
private def weightedHom (e : X.ι → Y.ι) (k : X.ι → ℂ) (h : ∀ x, X.deg x = Y.deg (e x)) : X ⟶ Y :=
  ofMatrix (.of fun x y ↦ if e x = y then k x else 0) fun x y hxy ↦
    ite_eq_right fun hy ↦ hxy (by rw [h, hy])

private theorem isWeighted_weightedHom (e : X.ι → Y.ι) (k h) :
    IsWeighted (weightedHom e k h : X ⟶ Y) e k := fun _ _ ↦ rfl

private theorem isWeighted_permIso_hom (e : X.ι ≃ Y.ι) (h) :
    IsWeighted (permIso e h : X ≅ Y).hom e 1 := fun _ _ ↦ rfl

private theorem isWeighted_permIso_inv (e : X.ι ≃ Y.ι) (h) :
    IsWeighted (permIso e h : X ≅ Y).inv e.symm 1 := fun _ _ ↦ rfl

private theorem isWeighted_id (X : GradedHilb G) : IsWeighted (𝟙 X) id 1 :=
  fun _ _ ↦ Matrix.one_apply

private theorem IsWeighted.comp_apply {f : X ⟶ Y} {e k} (hf : IsWeighted f e k) (g : Y ⟶ Z) (x z) :
    mat (f ≫ g) x z = k x * mat g (e x) z := by
  simp [Matrix.mul_apply, hf _ _]

private theorem IsWeighted.apply_comp {f : Y ⟶ Z} {e k} (hf : IsWeighted f e k)
    (he : Function.Injective e) (g : X ⟶ Y) (x y) : mat (g ≫ f) x (e y) = mat g x y * k y := by
  simp [Matrix.mul_apply, hf _ _, he.eq_iff]

private theorem IsWeighted.comp {f : X ⟶ Y} {e k} (hf : IsWeighted f e k) {g : Y ⟶ Z} {e' k'}
    (hg : IsWeighted g e' k') : IsWeighted (f ≫ g) (e' ∘ e) fun x ↦ k x * k' (e x) := fun x z ↦ by
  rw [hf.comp_apply, hg, mul_ite, mul_zero]; rfl

private theorem IsWeighted.hom_eq {f g : X ⟶ Y} {e k e' k'} (hf : IsWeighted f e k)
    (hg : IsWeighted g e' k') (he : ∀ x, e x = e' x) (hk : ∀ x, k x = k' x) : f = g :=
  hom_ext fun x y ↦ by rw [hf, hg, he, hk]

variable [Group G]

private theorem IsWeighted.whiskerLeft {f : X ⟶ Y} {e k} (hf : IsWeighted f e k)
    (W : GradedHilb G) :
    IsWeighted (W ◁ f) (fun p ↦ (p.1, e p.2)) fun p ↦ k p.2 := fun p q ↦ by
  rw [mat_whiskerLeft, kroneckerMap_apply, hf, Matrix.one_apply]
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : e p.2 = q.2 <;> simp [h₁, h₂, Prod.ext_iff]

private theorem IsWeighted.whiskerRight {f : X ⟶ Y} {e k} (hf : IsWeighted f e k)
    (W : GradedHilb G) :
    IsWeighted (f ▷ W) (fun p ↦ (e p.1, p.2)) fun p ↦ k p.1 := fun p q ↦ by
  rw [mat_whiskerRight, kroneckerMap_apply, hf, Matrix.one_apply]
  by_cases h₁ : e p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;> simp [h₁, h₂, Prod.ext_iff]

end Weighted

/-- The line of degree `-1`. -/
private abbrev oddLine : GradedHilb ℤˣ := point (-1)

/-- The degree as a complex number. -/
private def sign (g : ℤˣ) : ℂ := ((g : ℤ) : ℂ)

private theorem sign_mul (g h : ℤˣ) : sign (g * h) = sign g * sign h := by simp [sign]

private theorem sign_mul_self (g : ℤˣ) : sign g * sign g = 1 := by
  rw [← sign_mul, Int.units_mul_self]; simp [sign]

private theorem star_sign (g : ℤˣ) : star (sign g) = sign g := by simp [sign]

/-- The exchange of the factors with the sign of the degree. -/
private noncomputable def signedSwap (X : GradedHilb ℤˣ) : oddLine ⊗ X ≅ X ⊗ oddLine where
  hom := weightedHom (fun p ↦ (p.2, p.1)) (fun p ↦ sign (X.deg p.2)) fun _ ↦ mul_comm _ _
  inv := weightedHom (fun p ↦ (p.2, p.1)) (fun p ↦ sign (X.deg p.1)) fun _ ↦ mul_comm _ _
  hom_inv_id := ((isWeighted_weightedHom _ _ _).comp (isWeighted_weightedHom _ _ _)).hom_eq
    (isWeighted_id _) (fun _ ↦ rfl) fun _ ↦ sign_mul_self _
  inv_hom_id := ((isWeighted_weightedHom _ _ _).comp (isWeighted_weightedHom _ _ _)).hom_eq
    (isWeighted_id _) (fun _ ↦ rfl) fun _ ↦ sign_mul_self _

private theorem isWeighted_signedSwap (X : GradedHilb ℤˣ) :
    IsWeighted (signedSwap X).hom (fun p ↦ (p.2, p.1)) fun p ↦ sign (X.deg p.2) := fun _ _ ↦ rfl

/-- The half-braiding of the line of degree `-1`. -/
private noncomputable def oddBraiding : HalfBraiding oddLine where
  β := signedSwap
  monoidal X Y := (isWeighted_signedSwap (X ⊗ Y)).hom_eq
    ((isWeighted_permIso_inv _ _).comp <| ((isWeighted_signedSwap X).whiskerRight Y).comp <|
      (isWeighted_permIso_hom _ _).comp <| ((isWeighted_signedSwap Y).whiskerLeft X).comp <|
      isWeighted_permIso_inv _ _) (fun _ ↦ rfl) fun p ↦ by
    change sign (X.deg p.2.1 * Y.deg p.2.2) =
      1 * (sign (X.deg p.2.1) * (1 * (sign (Y.deg p.2.2) * 1)))
    rw [sign_mul, one_mul, one_mul, mul_one]
  naturality {X Y} f := by
    refine hom_ext fun p ⟨y, _⟩ ↦ ?_
    refine ((isWeighted_signedSwap Y).apply_comp Prod.swap_injective _ p (_, y)).trans
      (Eq.trans ?_ ((isWeighted_signedSwap X).comp_apply _ _ _).symm)
    change ((1 : Matrix PUnit PUnit ℂ) p.1 _ * mat f p.2 y) * sign (Y.deg y) =
      sign (X.deg p.2) * (mat f p.2 y * (1 : Matrix PUnit PUnit ℂ) p.1 _)
    by_cases h : X.deg p.2 = Y.deg y
    · rw [h]; ring
    · simp [mat_eq_zero f h]

private theorem oddBraiding_isUnitary : oddBraiding.IsUnitary := fun X ↦ by
  refine hom_ext fun p q ↦ ?_
  obtain ⟨x, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, y⟩ := q
  change star (if (y, _) = (x, _) then sign (X.deg y) else 0) =
    if (_, x) = (_, y) then sign (X.deg x) else 0
  by_cases h : x = y
  · simp [h, star_sign]
  · simp [h, Ne.symm h]

/-- The unitary isomorphism of the unit with the square of the line of degree `-1`. -/
private def unitIso : 𝟙_ (GradedHilb ℤˣ) ≅ oddLine ⊗ oddLine :=
  permIso (Equiv.prodPUnit _).symm fun _ ↦ (Int.units_mul_self (-1)).symm

private theorem unitIso_dagger_hom : unitIso.hom† = unitIso.inv := permIso_isUnitary _ _

private theorem unitIso_dagger_inv : unitIso.inv† = unitIso.hom := by
  rw [← unitIso_dagger_hom, DaggerCategory.dagger_dagger]

/-- The line of degree `-1` is its own dual. -/
@[implicit_reducible]
private def oddPairing : ExactPairing oddLine oddLine where
  coevaluation' := unitIso.hom
  evaluation' := unitIso.inv
  coevaluation_evaluation' :=
    (((isWeighted_permIso_hom _ _).whiskerLeft _).comp <| (isWeighted_permIso_inv _ _).comp <|
      (isWeighted_permIso_inv _ _).whiskerRight _).hom_eq
    ((isWeighted_permIso_hom _ _).comp (isWeighted_permIso_inv _ _)) (fun _ ↦ rfl)
      fun _ ↦ by simp
  evaluation_coevaluation' :=
    (((isWeighted_permIso_hom _ _).whiskerRight _).comp <| (isWeighted_permIso_hom _ _).comp <|
      (isWeighted_permIso_inv _ _).whiskerLeft _).hom_eq
    ((isWeighted_permIso_hom _ _).comp (isWeighted_permIso_inv _ _)) (fun _ ↦ rfl)
      fun _ ↦ by simp

private theorem exists_eq_smul_id (h : oddLine ⟶ oddLine) : ∃ c : ℂ, h = c • 𝟙 oddLine :=
  ⟨mat h ⟨⟩ ⟨⟩, hom_ext fun _ _ ↦ (mul_one _).symm⟩

private theorem oddPairing_isStandard : @IsStandard _ _ _ _ oddLine oddLine oddPairing := by
  let := oddPairing
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨c, rfl⟩ := exists_eq_smul_id f
  change unitIso.inv† ≫ oddLine ◁ (c • 𝟙 oddLine) ≫ unitIso.inv =
    unitIso.hom ≫ (c • 𝟙 oddLine) ▷ oddLine ≫ unitIso.hom†
  rw [unitIso_dagger_inv, unitIso_dagger_hom]
  simp

/-- The puncture on the line of degree `-1`. -/
private noncomputable def oddPuncture : Puncture (GradedHilb ℤˣ) where
  obj := ⟨⟨oddLine, oddBraiding⟩, oddBraiding_isUnitary⟩
  dual := oddLine
  pairing := oddPairing
  isStandard := oddPairing_isStandard

private theorem inverseTwist_oddPuncture :
    inverseTwist oddPuncture.obj.obj oddPuncture.dual = -𝟙 oddLine := by
  rw [inverseTwist_def]
  change (ρ_ oddLine).inv ≫ oddLine ◁ unitIso.inv† ≫ (α_ _ _ _).inv ≫
    (signedSwap oddLine).hom ▷ oddLine ≫ unitIso.inv ▷ oddLine ≫ (λ_ oddLine).hom = _
  rw [unitIso_dagger_inv]
  have h : IsWeighted (-𝟙 oddLine) id fun _ ↦ -1 := fun _ _ ↦ rfl
  refine ((isWeighted_permIso_inv _ _).comp <| ((isWeighted_permIso_hom _ _).whiskerLeft _).comp <|
    (isWeighted_permIso_inv _ _).comp <| ((isWeighted_signedSwap _).whiskerRight _).comp <|
    ((isWeighted_permIso_inv _ _).whiskerRight _).comp <| isWeighted_permIso_hom _ _).hom_eq h
    (fun _ ↦ rfl) fun _ ↦ ?_
  simp [sign]

/-- Over the group `{1, -1}` the line of degree `-1` carries a simple puncture with inverse twist
`-1`. `module: graded-minus-one-puncture.puncture` -/
theorem exists_puncture_inverseTwist_eq_neg :
    ∃ z : Puncture (GradedHilb ℤˣ), z.obj.obj.1 = GradedHilb.point (-1) ∧
      (∀ f : z.obj.obj ⟶ z.obj.obj, ∃ a : ℂ, f.f = a • 𝟙 z.obj.obj.1) ∧ 𝟙 z.obj.obj.1 ≠ 0 ∧
      inverseTwist z.obj.obj z.dual = -𝟙 z.obj.obj.1 :=
  ⟨oddPuncture, rfl, fun f ↦ exists_eq_smul_id f.f, id_ne_zero oddLine, inverseTwist_oddPuncture⟩

/-- Over the group `{1, -1}` there are a generating unit site and a puncture that together with the
unit puncture matches the spins `0` and `1/2`. `module: graded-minus-one-puncture.data` -/
theorem exists_site_matching_gradedHilb :
    ∃ (Y : UnitSite (GradedHilb ℤˣ)) (ζ : Option Unit → Puncture (GradedHilb ℤˣ)),
      IsGeneratingSite Y.obj.1 ∧ ζ none = Puncture.unit ∧
      IsTwistMatching ζ (fun s ↦ s.elim 0 fun _ ↦ 1 / 2) := by
  obtain ⟨Y, -, hY⟩ := exists_generating_unitSite (C := GradedHilb ℤˣ)
  obtain ⟨z, -, hz, h0, ht⟩ := exists_puncture_inverseTwist_eq_neg
  exact ⟨Y, _, hY, rfl, isTwistMatching_unit_of_inverseTwist_eq_neg hz h0 ht⟩

end CategoryTheory.Center
