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
public import Mathlib.Analysis.Complex.Circle
import CftAnyons.Results.Fusion.ChargedLetters
import CftAnyons.Results.Fusion.GradedMinusOnePuncture
import CftAnyons.Results.Fusion.MinusOneMatching
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Punctures over the graded Hilbert spaces of a finite commutative group

Module `cyclic-punctures`. Let `G` be a finite commutative group. For an element `g` and a character
`χ : G →* Circle` the line of degree `g` becomes a simple puncture of the category of
finite-dimensional `G`-graded Hilbert spaces.

**Sign convention.** The half-braiding `a ⊗ X ⟶ X ⊗ a` is `χ (deg x)` times the exchange of the
factors. The inverse twist takes it at the dual line, of degree `g⁻¹`, so it is `(χ g)⁻¹`. The
twist `θ` with `θ • inverseTwist = 1` is `χ g`, and the puncture matches the spin `s` if
`χ g = e^{2πi s}`.

It is not claimed that these punctures are all simple objects of the centre, and nothing is said
about their tensor products and braidings.

## Main results

* `CategoryTheory.Center.exists_punctures_of_character`: the punctures and their twists.
* `CategoryTheory.Center.exists_isTwistMatching_of_character`: they match spins.
* `CategoryTheory.Center.exists_isTwistMatching_of_rat`: every finite family of rational spins.
* `CategoryTheory.Center.exists_isTwistMatching_half_sixteenth`: the spins `0`, `1/2`, `1/16`.
* `CategoryTheory.Center.exists_punctures_inverseTwist_exp`: the sign convention at one line.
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

section Character

variable {G : Type*} [CommGroup G]

/-- The exchange of the factors with the value of the character at the degree. -/
private noncomputable def charSwap (g : G) (χ : G →* Circle) (X : GradedHilb G) :
    point g ⊗ X ≅ X ⊗ point g where
  hom := weightedHom (fun p ↦ (p.2, p.1)) (fun p ↦ (χ (X.deg p.2) : ℂ)) fun _ ↦ mul_comm _ _
  inv := weightedHom (fun p ↦ (p.2, p.1)) (fun p ↦ (χ (X.deg p.1) : ℂ)⁻¹) fun _ ↦ mul_comm _ _
  hom_inv_id := ((isWeighted_weightedHom _ _ _).comp (isWeighted_weightedHom _ _ _)).hom_eq
    (isWeighted_id _) (fun _ ↦ rfl) fun _ ↦ mul_inv_cancel₀ (Circle.coe_ne_zero _)
  inv_hom_id := ((isWeighted_weightedHom _ _ _).comp (isWeighted_weightedHom _ _ _)).hom_eq
    (isWeighted_id _) (fun _ ↦ rfl) fun _ ↦ inv_mul_cancel₀ (Circle.coe_ne_zero _)

private theorem isWeighted_charSwap (g : G) (χ : G →* Circle) (X : GradedHilb G) :
    IsWeighted (charSwap g χ X).hom (fun p ↦ (p.2, p.1)) fun p ↦ (χ (X.deg p.2) : ℂ) :=
  fun _ _ ↦ rfl

/-- The half-braiding of the line of degree `g` for the character `χ`. -/
private noncomputable def charBraiding (g : G) (χ : G →* Circle) : HalfBraiding (point g) where
  β := charSwap g χ
  monoidal X Y := (isWeighted_charSwap g χ (X ⊗ Y)).hom_eq
    ((isWeighted_permIso_inv _ _).comp <| ((isWeighted_charSwap g χ X).whiskerRight Y).comp <|
      (isWeighted_permIso_hom _ _).comp <| ((isWeighted_charSwap g χ Y).whiskerLeft X).comp <|
      isWeighted_permIso_inv _ _) (fun _ ↦ rfl) fun p ↦ by
    change (χ (X.deg p.2.1 * Y.deg p.2.2) : ℂ) =
      1 * (χ (X.deg p.2.1) * (1 * (χ (Y.deg p.2.2) * 1)))
    rw [map_mul, Circle.coe_mul, one_mul, one_mul, mul_one]
  naturality {X Y} f := by
    refine hom_ext fun p ⟨y, _⟩ ↦ ?_
    refine ((isWeighted_charSwap g χ Y).apply_comp Prod.swap_injective _ p (_, y)).trans
      (Eq.trans ?_ ((isWeighted_charSwap g χ X).comp_apply _ _ _).symm)
    change ((1 : Matrix PUnit PUnit ℂ) p.1 _ * mat f p.2 y) * (χ (Y.deg y) : ℂ) =
      χ (X.deg p.2) * (mat f p.2 y * (1 : Matrix PUnit PUnit ℂ) p.1 _)
    by_cases h : X.deg p.2 = Y.deg y
    · rw [h]; ring
    · simp [mat_eq_zero f h]

private theorem charBraiding_isUnitary (g : G) (χ : G →* Circle) :
    (charBraiding g χ).IsUnitary := fun X ↦ by
  refine hom_ext fun p q ↦ ?_
  obtain ⟨x, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, y⟩ := q
  change star (if (y, _) = (x, _) then (χ (X.deg y) : ℂ) else 0) =
    if (_, x) = (_, y) then (χ (X.deg x) : ℂ)⁻¹ else 0
  by_cases h : x = y
  · simp [h, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  · simp [h, Ne.symm h]

/-- The unitary isomorphism of the unit with the product of two lines of inverse degrees. -/
private def unitIso {g h : G} (e : g * h = 1) : 𝟙_ (GradedHilb G) ≅ point g ⊗ point h :=
  permIso (Equiv.prodPUnit _).symm fun _ ↦ e.symm

private theorem unitIso_dagger_hom {g h : G} (e : g * h = 1) :
    (unitIso e).hom† = (unitIso e).inv := permIso_isUnitary _ _

private theorem unitIso_dagger_inv {g h : G} (e : g * h = 1) :
    (unitIso e).inv† = (unitIso e).hom := by
  rw [← unitIso_dagger_hom, DaggerCategory.dagger_dagger]

/-- The line of degree `g⁻¹` is dual to the line of degree `g`. -/
@[implicit_reducible]
private def linePairing (g : G) : ExactPairing (point g) (point g⁻¹) where
  coevaluation' := (unitIso (mul_inv_cancel g)).hom
  evaluation' := (unitIso (inv_mul_cancel g)).inv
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

omit [CommGroup G] in
private theorem exists_eq_smul_id {g : G} (h : point g ⟶ point g) :
    ∃ c : ℂ, h = c • 𝟙 (point g) :=
  ⟨mat h ⟨⟩ ⟨⟩, hom_ext fun _ _ ↦ (mul_one _).symm⟩

private theorem linePairing_isStandard (g : G) :
    @IsStandard _ _ _ _ (point g) (point g⁻¹) (linePairing g) := by
  let := linePairing g
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨c, rfl⟩ := exists_eq_smul_id f
  change (unitIso (inv_mul_cancel g)).inv† ≫ point g⁻¹ ◁ (c • 𝟙 (point g)) ≫
      (unitIso (inv_mul_cancel g)).inv =
    (unitIso (mul_inv_cancel g)).hom ≫ (c • 𝟙 (point g)) ▷ point g⁻¹ ≫
      (unitIso (mul_inv_cancel g)).hom†
  rw [unitIso_dagger_inv, unitIso_dagger_hom]
  simp

/-- The puncture on the line of degree `p.1` for the character `p.2`. -/
private noncomputable def charPuncture (p : G × (G →* Circle)) : Puncture (GradedHilb G) where
  obj := ⟨⟨point p.1, charBraiding p.1 p.2⟩, charBraiding_isUnitary p.1 p.2⟩
  dual := point p.1⁻¹
  pairing := linePairing p.1
  isStandard := linePairing_isStandard p.1

private theorem inverseTwist_charPuncture (g : G) (χ : G →* Circle) :
    inverseTwist (charPuncture (g, χ)).obj.obj (charPuncture (g, χ)).dual =
      (χ g : ℂ)⁻¹ • 𝟙 (point g) := by
  rw [inverseTwist_def]
  change (ρ_ (point g)).inv ≫ point g ◁ (unitIso (inv_mul_cancel g)).inv† ≫ (α_ _ _ _).inv ≫
    (charSwap g χ (point g⁻¹)).hom ▷ point g ≫ (unitIso (inv_mul_cancel g)).inv ▷ point g ≫
      (λ_ (point g)).hom = _
  rw [unitIso_dagger_inv]
  have h : IsWeighted ((χ g : ℂ)⁻¹ • 𝟙 (point g)) id fun _ ↦ (χ g : ℂ)⁻¹ :=
    fun _ _ ↦ mul_one _
  refine ((isWeighted_permIso_inv _ _).comp <| ((isWeighted_permIso_hom _ _).whiskerLeft _).comp <|
    (isWeighted_permIso_inv _ _).comp <| ((isWeighted_charSwap g χ _).whiskerRight _).comp <|
    ((isWeighted_permIso_inv _ _).whiskerRight _).comp <| isWeighted_permIso_hom _ _).hom_eq h
    (fun _ ↦ rfl) fun _ ↦ ?_
  simp

/-- The half-braiding of the unit object is the exchange of the factors. -/
private theorem isWeighted_unit (X : GradedHilb G) :
    IsWeighted (X := point 1 ⊗ X) (Y := X ⊗ point 1) ((𝟙_ (Center (GradedHilb G))).2.β X).hom
      (fun p ↦ (p.2, p.1)) fun p ↦ ((1 : G →* Circle) (X.deg p.2) : ℂ) :=
  fun x y ↦ (((isWeighted_permIso_hom _ _).comp (isWeighted_permIso_inv (X := X ⊗ point 1)
    (Y := X) (Equiv.prodPUnit _) fun _ ↦ mul_one _)) x y).trans <| by simp

/-- There are no morphisms between lines with different degrees or characters. -/
private theorem f_eq_zero_of_ne {g h : G} {χ η : G →* Circle} (hne : (g, χ) ≠ (h, η))
    {b : HalfBraiding (point g)} {b' : HalfBraiding (point h)}
    (hb : ∀ X : GradedHilb G,
      IsWeighted (b.β X).hom (fun p ↦ (p.2, p.1)) fun p ↦ (χ (X.deg p.2) : ℂ))
    (hb' : ∀ X : GradedHilb G,
      IsWeighted (b'.β X).hom (fun p ↦ (p.2, p.1)) fun p ↦ (η (X.deg p.2) : ℂ))
    (f : Center.Hom ⟨point g, b⟩ ⟨point h, b'⟩) : f.f = 0 := by
  by_cases hgh : g = h
  · subst hgh
    obtain ⟨k, hk⟩ : ∃ k, χ k ≠ η k := by
      by_contra! H
      exact hne (Prod.ext rfl (MonoidHom.ext H))
    refine hom_ext fun x y ↦ ?_
    have H := congrFun₂ (congrArg mat (f.comm (point k))) (x, ⟨⟩) (⟨⟩, y)
    have H₁ := (hb' (point k)).apply_comp Prod.swap_injective (f.f ▷ point k) (x, ⟨⟩) (y, ⟨⟩)
    have H₂ := (hb (point k)).comp_apply (point k ◁ f.f) (x, ⟨⟩) (⟨⟩, y)
    have H₃ : mat f.f x y * 1 * (η k : ℂ) = χ k * (1 * mat f.f x y) :=
      H₁.symm.trans (H.trans H₂)
    have H₄ : ((χ k : ℂ) - η k) * mat f.f x y = 0 := by linear_combination -H₃
    exact (mul_eq_zero.1 H₄).resolve_left (sub_ne_zero.2 fun e ↦ hk (Circle.ext e))
  · exact hom_ext fun _ _ ↦ mat_eq_zero f.f hgh

end Character

/-- For a finite commutative group `G`, every pair of an element `g` and a character `χ` has a
simple puncture on the line of degree `g`. Its half-braiding is `χ (deg x)` times the exchange and
its inverse twist is `(χ g)⁻¹`. Different pairs have no morphisms between them, and there are none
from the unit puncture to a pair other than `(1, 1)`. `module: cyclic-punctures.family` -/
theorem exists_punctures_of_character {G : Type*} [CommGroup G] [Finite G] :
    ∃ z : G × (G →* Circle) → Puncture (GradedHilb G),
      (∀ p, ∃ b : HalfBraiding (point p.1), (z p).obj.obj = ⟨point p.1, b⟩ ∧
        ∀ (X : GradedHilb G) (x : (point p.1 ⊗ X).ι) (y : (X ⊗ point p.1).ι),
          mat (b.β X).hom x y = if x.2 = y.1 then (p.2 (X.deg x.2) : ℂ) else 0) ∧
      (∀ p, ∀ h : (z p).obj.obj ⟶ (z p).obj.obj, ∃ c : ℂ, h.f = c • 𝟙 (z p).obj.obj.1) ∧
      (∀ p, 𝟙 (z p).obj.obj.1 ≠ 0) ∧
      (∀ p q, p ≠ q → ∀ h : (z p).obj.obj ⟶ (z q).obj.obj, h.f = 0) ∧
      (∀ p, p ≠ 1 → ∀ h : (Puncture.unit : Puncture (GradedHilb G)).obj.obj ⟶ (z p).obj.obj,
        h.f = 0) ∧
      ∀ p, (p.2 p.1 : ℂ) • inverseTwist (z p).obj.obj (z p).dual = 𝟙 (z p).obj.obj.1 := by
  refine ⟨charPuncture, fun p ↦ ⟨charBraiding p.1 p.2, rfl, fun X x y ↦ ?_⟩,
    fun p f ↦ exists_eq_smul_id f.f, fun p ↦ id_ne_zero (point p.1), fun p q hpq f ↦ ?_,
    fun p hp f ↦ ?_, fun p ↦ ?_⟩
  · have h : ((x.2, x.1) : (X ⊗ point p.1).ι) = y ↔ x.2 = y.1 :=
      ⟨fun h ↦ congrArg (fun q ↦ q.1) h, fun h ↦ Prod.ext h rfl⟩
    refine (isWeighted_charSwap p.1 p.2 X x y).trans ?_
    change (if (x.2, x.1) = y then (p.2 (X.deg x.2) : ℂ) else 0) = _
    exact if_congr h rfl rfl
  · exact f_eq_zero_of_ne hpq (b := charBraiding p.1 p.2) (b' := charBraiding q.1 q.2)
      (isWeighted_charSwap _ _) (isWeighted_charSwap _ _) f
  · exact f_eq_zero_of_ne (g := 1) (χ := 1) hp.symm (b' := charBraiding p.1 p.2)
      isWeighted_unit (isWeighted_charSwap _ _) f
  · refine (congrArg _ (inverseTwist_charPuncture p.1 p.2)).trans ?_
    exact smul_inv_smul₀ (Circle.coe_ne_zero _) (𝟙 (point p.1))

/-- Punctures of pairwise different pairs `(g, χ) ≠ (1, 1)`, together with the unit puncture, match
the spins `s` with `χ g = e^{2πi s}` and the spin `0`. `module: cyclic-punctures.matching` -/
theorem exists_isTwistMatching_of_character {G : Type*} [CommGroup G] [Finite G] {ι : Type*}
    (p : ι → G × (G →* Circle))
    (hp : Function.Injective p) (h1 : ∀ i, p i ≠ 1) (s : ι → ℝ)
    (hs : ∀ i, ((p i).2 (p i).1 : ℂ) = Complex.exp (2 * Real.pi * s i * Complex.I)) :
    ∃ ζ : ι → Puncture (GradedHilb G), (∀ i, (ζ i).obj.obj.1 = point (p i).1) ∧
      IsTwistMatching (fun o : Option ι ↦ o.elim Puncture.unit ζ) fun o ↦ o.elim 0 s := by
  obtain ⟨z, hz, hs', h0, hd, hu, ht⟩ := exists_punctures_of_character (G := G)
  refine ⟨fun i ↦ z (p i), fun i ↦ ?_, IsTwistMatching.option ⟨fun i ↦ hs' _, fun i ↦ h0 _,
    fun i j hij ↦ hd _ _ (hp.ne hij), fun i ↦ ?_⟩ fun i ↦ hu _ (h1 i)⟩
  · obtain ⟨b, hb, -⟩ := hz (p i)
    rw [hb]
  · rw [← hs]
    exact ht _

/-- Finitely many rational numbers have a common denominator that is at least `2`. -/
private theorem exists_common_denominator {ι : Type*} [Finite ι] (s : ι → ℚ) :
    ∃ n : ℕ, 1 < n ∧ ∀ i, ∃ k : ℤ, (s i : ℝ) = k / n := by
  have := Fintype.ofFinite ι
  have hpos : 0 < ∏ i, (s i).den := Finset.prod_pos fun i _ ↦ (s i).den_pos
  refine ⟨2 * ∏ i, (s i).den, by omega, fun i ↦ ?_⟩
  obtain ⟨c, hc⟩ : (s i).den ∣ 2 * ∏ i, (s i).den :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left 2
  have hc0 : (c : ℝ) ≠ 0 := by
    rintro h
    rw [Nat.cast_eq_zero.1 h] at hc
    omega
  refine ⟨(s i).num * c, ?_⟩
  rw [hc, Rat.cast_def]
  push_cast
  exact (mul_div_mul_right _ _ hc0).symm

/-- Every finite family of rational spins, repetitions and `0` allowed, is matched together with the
unit puncture over the graded Hilbert spaces of some finite commutative group.
`module: cyclic-punctures.rational` -/
theorem exists_isTwistMatching_of_rat {ι : Type*} [Finite ι] (s : ι → ℚ) :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (ζ : ι → Puncture (GradedHilb G)),
      IsTwistMatching (fun o : Option ι ↦ o.elim Puncture.unit ζ)
        fun o ↦ o.elim 0 fun i ↦ (s i : ℝ) := by
  obtain ⟨n, hn, hk⟩ := exists_common_denominator s
  choose k hk using hk
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have : NeZero n := ⟨by omega⟩
  let r (i : ι) : ZMod (m + 1) := (e i).castSucc
  have hr : Function.Injective r := (Fin.castSucc_injective m).comp e.injective
  let χ : Multiplicative (ZMod n × ZMod (m + 1)) →* Circle :=
    (ZMod.toCircle.compAddMonoidHom (AddMonoidHom.fst (ZMod n) (ZMod (m + 1)))).toMonoidHom
  have hχ : χ ≠ 1 := fun h ↦ by
    have h' : ZMod.toCircle (1 : ZMod n) = ZMod.toCircle (0 : ZMod n) :=
      (DFunLike.congr_fun h (Multiplicative.ofAdd (1, 0))).trans (AddChar.map_zero_eq_one _).symm
    have : Fact (1 < n) := ⟨hn⟩
    exact one_ne_zero (ZMod.injective_toCircle h')
  obtain ⟨ζ, -, hζ⟩ := exists_isTwistMatching_of_character
    (fun i ↦ (Multiplicative.ofAdd ((k i : ZMod n), r i), χ))
    (fun i j h ↦ hr (congrArg (fun q ↦ (Multiplicative.toAdd q.1).2) h))
    (fun i h ↦ hχ (congrArg (fun q ↦ q.2) h)) (fun i ↦ (s i : ℝ)) fun i ↦ by
      refine (ZMod.toCircle_intCast (k i)).trans (congrArg _ ?_)
      rw [hk]
      push_cast
      ring
  exact ⟨_, _, inferInstance, ζ, hζ⟩

/-- The character `k ↦ e^{2πi k/16}` of `ℤ/16`. -/
private noncomputable def stdChar : Multiplicative (ZMod 16) →* Circle :=
  ZMod.toCircle.toMonoidHom

/-- Over `ℤ/16` there are a generating unit site of power one and punctures of degrees `8` and `1`
that match the spins `1/2` and `1/16`, together with the unit puncture and the spin `0`.
`module: cyclic-punctures.sixteen` -/
theorem exists_isTwistMatching_half_sixteenth :
    ∃ (u : UnitSite (GradedHilb (Multiplicative (ZMod 16))))
      (ζ : Fin 2 → Puncture (GradedHilb (Multiplicative (ZMod 16)))),
      u.power = 1 ∧ IsGeneratingSite u.unitaryObj.obj.1 ∧
      (ζ 0).obj.obj.1 = point (Multiplicative.ofAdd 8) ∧
      (ζ 1).obj.obj.1 = point (Multiplicative.ofAdd 1) ∧
      IsTwistMatching (fun o : Option (Fin 2) ↦ o.elim Puncture.unit ζ)
        fun o ↦ o.elim 0 ![1 / 2, 1 / 16] := by
  obtain ⟨u, hu, hu'⟩ :=
    exists_generating_unitSite (C := GradedHilb (Multiplicative (ZMod 16)))
  obtain ⟨ζ, hζ, h⟩ := exists_isTwistMatching_of_character
    ![(Multiplicative.ofAdd (8 : ZMod 16), stdChar), (Multiplicative.ofAdd 1, stdChar)]
    (fun i j h ↦ by
      have h' := congrArg (fun q ↦ q.1) h
      revert h'
      fin_cases i <;> fin_cases j <;> decide)
    (fun i h ↦ by
      have h' := congrArg (fun q ↦ q.1) h
      revert h'
      fin_cases i <;> decide)
    ![1 / 2, 1 / 16] fun i ↦ by
      fin_cases i
      · refine (ZMod.toCircle_natCast (N := 16) 8).trans (congrArg _ ?_)
        simp
        ring
      · refine (ZMod.toCircle_natCast (N := 16) 1).trans (congrArg _ ?_)
        simp
        ring
  exact ⟨u, ζ, hu, hu', hζ 0, hζ 1, h⟩

/-- One puncture matches the spin `s` if the value of the character is `e^{2πi s}`. -/
private theorem isTwistMatching_charPuncture {G : Type*} [CommGroup G] {g : G} {χ : G →* Circle}
    {s : ℝ} (h : (χ g : ℂ) = Complex.exp (2 * Real.pi * s * Complex.I)) :
    IsTwistMatching (fun _ : Unit ↦ charPuncture (g, χ)) fun _ ↦ s where
  simple _ f := exists_eq_smul_id f.f
  ne_zero _ := id_ne_zero (point g)
  disjoint s t hst := (hst (Subsingleton.elim s t)).elim
  twist _ := by
    rw [← h]
    exact (congrArg _ (inverseTwist_charPuncture g χ)).trans
      (smul_inv_smul₀ (Circle.coe_ne_zero _) (𝟙 (point g)))

private theorem exp_sixteenth_ne : Complex.exp (-(2 * Real.pi / 16) * Complex.I) ≠
    Complex.exp (2 * Real.pi / 16 * Complex.I) := fun h ↦ by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hn' : ((16 * n + 2 : ℤ) : ℂ) * (Real.pi * Complex.I) = 0 := by
    push_cast
    linear_combination -8 * hn
  have h0 := (mul_eq_zero.1 hn').resolve_right
    (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero)
  have : 16 * n + 2 = 0 := by exact_mod_cast h0
  omega

/-- A test of the sign convention. Over `ℤ/16` the line `a` of degree `1` carries a puncture with
the half-braiding `e^{2πi/16}` at `a` itself, which matches the spin `1/16`, and one with the
half-braiding `e^{-2πi/16}`, which matches `-1/16`. No spin is matched by both. Over `{1, -1}` the
line of degree `-1` carries a puncture with inverse twist `-1`. `module: cyclic-punctures.signs` -/
theorem exists_punctures_inverseTwist_exp :
    (∃ (b b' : HalfBraiding (point (Multiplicative.ofAdd (1 : ZMod 16))))
        (z z' : Puncture (GradedHilb (Multiplicative (ZMod 16)))),
      z.obj.obj = ⟨point (Multiplicative.ofAdd 1), b⟩ ∧
      z'.obj.obj = ⟨point (Multiplicative.ofAdd 1), b'⟩ ∧
      (∀ x y, mat (b.β (point (Multiplicative.ofAdd 1))).hom x y =
        Complex.exp (2 * Real.pi / 16 * Complex.I)) ∧
      (∀ x y, mat (b'.β (point (Multiplicative.ofAdd 1))).hom x y =
        Complex.exp (-(2 * Real.pi / 16) * Complex.I)) ∧
      IsTwistMatching (fun _ : Unit ↦ z) (fun _ ↦ 1 / 16) ∧
      IsTwistMatching (fun _ : Unit ↦ z') (fun _ ↦ -(1 / 16)) ∧
      ¬∃ spin : ℝ, IsTwistMatching (fun _ : Unit ↦ z) (fun _ ↦ spin) ∧
        IsTwistMatching (fun _ : Unit ↦ z') fun _ ↦ spin) ∧
    ∃ z : Puncture (GradedHilb ℤˣ), z.obj.obj.1 = point (-1) ∧
      inverseTwist z.obj.obj z.dual = -𝟙 z.obj.obj.1 := by
  let a : Multiplicative (ZMod 16) := Multiplicative.ofAdd 1
  have h1 : (stdChar a : ℂ) = Complex.exp (2 * Real.pi / 16 * Complex.I) := by
    refine (ZMod.toCircle_natCast (N := 16) 1).trans (congrArg _ ?_)
    simp
    ring
  have h1' : (stdChar⁻¹ a : ℂ) = Complex.exp (-(2 * Real.pi / 16) * Complex.I) := by
    rw [MonoidHom.inv_apply, Circle.coe_inv, h1, ← Complex.exp_neg, neg_mul]
  obtain ⟨w, hw, -, -, hw'⟩ := exists_puncture_inverseTwist_eq_neg
  refine ⟨⟨charBraiding a stdChar, charBraiding a stdChar⁻¹, charPuncture (a, stdChar),
    charPuncture (a, stdChar⁻¹), rfl, rfl,
    fun x y ↦ (isWeighted_charSwap _ _ _ x y).trans ((ite_eq_left rfl).trans h1),
    fun x y ↦ (isWeighted_charSwap _ _ _ x y).trans ((ite_eq_left rfl).trans h1'),
    isTwistMatching_charPuncture (h1.trans (congrArg _ ?_)),
    isTwistMatching_charPuncture (h1'.trans (congrArg _ ?_)), fun ⟨s, h, h'⟩ ↦ ?_⟩, w, hw, hw'⟩
  · push_cast
    ring
  · push_cast
    ring
  · have e := (h.twist ()).trans (h'.twist ()).symm
    rw [inverseTwist_charPuncture, inverseTwist_charPuncture, h1, h1'] at e
    exact exp_sixteenth_ne (inv_injective (smul_left_injective ℂ (id_ne_zero (point a))
      (smul_right_injective _ (Complex.exp_ne_zero _) e))).symm

end CategoryTheory.Center
