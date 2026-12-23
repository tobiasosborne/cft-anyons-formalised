/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CategoryTheory.DaggerSemisimple
public import CftAnyons.Results.Carrier.InducedHalfBraiding
public import CftAnyons.Results.Fusion.CentreFusion.Sums
public import CftAnyons.Results.Fusion.DualHalfBraiding
public import CftAnyons.Results.Fusion.StandardDuals

/-!
# The unitary centre of a unitary fusion category is a unitary fusion category

Module `centre-semisimple`. The unitary centre is the full subcategory of the Drinfeld centre on the
objects with a unitary half-braiding. It is semisimple: every object is a finite direct sum of
simple objects. It has finitely many simple objects up to isomorphism, because every simple object
is a quotient of the induced object of a simple object of the category.

Nothing is said on half-braidings that are not unitary.

## Main results

* `CategoryTheory.Center.isUnitaryFusionCategory`: the unitary centre is a unitary fusion category.
* `CategoryTheory.Center.exists_simple_objects`: the finite list of its simple objects.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory
open scoped DaggerCategory ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The hom spaces of the unitary centre are finite dimensional. -/
theorem finiteDimensional_hom (z w : (isUnitary C).FullSubcategory) :
    FiniteDimensional ℂ (z ⟶ w) :=
  FiniteDimensional.of_injective (((isUnitary C).ι ⋙ Center.forget C).mapLinearMap ℂ)
    fun _ _ h ↦ ObjectProperty.hom_ext _ (Center.ext _ _ h)

variable (C) in
/-- The trace of the underlying endomorphism, for a chosen dual of the underlying object, is a
positive faithful functional on the endomorphisms of every object of the unitary centre. -/
private theorem exists_functional :
    ∃ τ : ∀ z : (isUnitary C).FullSubcategory, (z ⟶ z) →ₗ[ℂ] ℂ,
      (∀ {z w : (isUnitary C).FullSubcategory} (f : z ⟶ w), 0 ≤ τ z (f ≫ f†)) ∧
      ∀ {z w : (isUnitary C).FullSubcategory} (f : z ⟶ w), τ z (f ≫ f†) = 0 → f = 0 := by
  choose d p _ using hasStandardDuals C
  let F := (isUnitary C).ι ⋙ Center.forget C
  let t (X : C) : (X ⟶ X) →ₗ[ℂ] ℂ := unitScalar ∘ₗ
    { toFun f := @ExactPairing.trace C _ _ _ X (d X) (p X) f
      map_add' f g := by simp [ExactPairing.trace]
      map_smul' c f := by simp [ExactPairing.trace] }
  refine ⟨fun z ↦ t z.obj.1 ∘ₗ F.mapLinearMap ℂ, fun {z w} f ↦ ?_, fun {z w} f h ↦ ?_⟩
  · let := p z.obj.1
    exact ExactPairing.traceForm_self_nonneg (d z.obj.1) f.hom.f
  · let := p z.obj.1
    exact ObjectProperty.hom_ext _ (Center.ext _ _
      ((ExactPairing.traceForm_self_eq_zero_iff (d z.obj.1) (f := f.hom.f)).1 h))

/-- The adjoint of the unitary centre is positive. -/
theorem daggerPositive : DaggerPositive (isUnitary C).FullSubcategory := by
  obtain ⟨τ, hτ, hτ₀⟩ := exists_functional C
  exact daggerPositive_of_functional finiteDimensional_hom τ hτ hτ₀

/-- The unitary centre is semisimple. -/
theorem isSemisimpleCategory : IsSemisimpleCategory (isUnitary C).FullSubcategory := by
  obtain ⟨τ, hτ, hτ₀⟩ := exists_functional C
  exact isSemisimpleCategory_of_dagger finiteDimensional_hom τ hτ hτ₀
    exists_isometry_of_projection exists_orthogonal_sum

/-- An object of the unitary centre is simple if its endomorphisms are the scalars. -/
private theorem simple_of_forall_smul {z : (isUnitary C).FullSubcategory} (h₀ : 𝟙 z ≠ 0)
    (h : ∀ f : z ⟶ z, ∃ c : ℂ, f = c • 𝟙 z) : Simple z := by
  sorry

/-- The unit object of the unitary centre is simple. -/
theorem simple_unit : Simple (𝟙_ (isUnitary C).FullSubcategory) := by
  refine simple_of_forall_smul (fun h ↦ id_ne_zero (𝟙_ C) ?_) fun f ↦ ⟨unitScalar f.hom.f, ?_⟩
  · exact congrArg (fun g ↦ g.hom.f) h
  · exact ObjectProperty.hom_ext _ (Center.ext _ _ (unitScalar_smul_id (C := C) f.hom.f).symm)

/-- Every object of the unitary centre is an orthogonal sum of simple objects. -/
private theorem exists_decomposition (z : (isUnitary C).FullSubcategory) :
    ∃ (n : ℕ) (Z : Fin n → (isUnitary C).FullSubcategory) (u : ∀ i, Z i ⟶ z),
      (∀ i, Simple (Z i)) ∧ (∀ i, u i ≫ (u i)† = 𝟙 (Z i)) ∧
      (∀ i j, i ≠ j → u i ≫ (u j)† = 0) ∧ ∑ i, (u i)† ≫ u i = 𝟙 z := by
  sorry

/-- A nonzero object of a unitary fusion category has a nonzero morphism from a member of any
list of representatives of the simple objects. -/
private theorem exists_ne_zero_of_id_ne_zero {ι : Type*} {S : ι → C}
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) {X : C} (hX : 𝟙 X ≠ 0) :
    ∃ (i : ι) (f : S i ⟶ X), f ≠ 0 := by
  obtain ⟨n, T, u, hT, -, -, hu⟩ := exists_orthogonal_decomposition X
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra! h
    exact hX (by simp [← hu, h])
  obtain ⟨i, ⟨e⟩⟩ := hall (T k) (hT k)
  exact ⟨i, e.inv ≫ u k, fun h ↦ hk ((cancel_epi e.inv).1 (h.trans Limits.comp_zero.symm))⟩

/-- Finitely many simple objects of the unitary centre represent all of them. -/
theorem exists_simple_representatives :
    ∃ (n : ℕ) (S : Fin n → (isUnitary C).FullSubcategory), (∀ i, Simple (S i)) ∧
      ∀ X : (isUnitary C).FullSubcategory, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  have := isSemisimpleCategory (C := C)
  obtain ⟨n, S, S', p, hS, hp, hinj, hall⟩ := exists_standard_representatives C
  choose D _ η _ _ _ _ hD using fun i ↦ exists_induced S S' hS hinj hall (S i)
  choose m T u hT _ _ hu using fun i ↦ exists_decomposition (D i)
  let e := (Fintype.equivFin (Σ i, Fin (m i))).symm
  refine ⟨_, fun k ↦ T (e k).1 (e k).2, fun k ↦ hT _ _, fun z hz ↦ ?_⟩
  obtain ⟨i, f, hf⟩ := exists_ne_zero_of_id_ne_zero hall (X := z.obj.1) fun h ↦
    id_ne_zero z (ObjectProperty.hom_ext _ (Center.ext _ _ h))
  obtain ⟨g, hg, -⟩ := hD i z.obj f
  let g' : D i ⟶ z := ObjectProperty.homMk g
  obtain ⟨j, hj⟩ : ∃ j, u i j ≫ g' ≠ 0 := by
    by_contra! h
    have hg' : g' = 0 := by
      rw [← Category.id_comp g', ← hu i, Preadditive.sum_comp]
      simp [h]
    refine hf (hg.symm.trans ?_)
    rw [show g.f = 0 from congrArg (fun q ↦ q.hom.f) hg', Limits.comp_zero]
  have := hT i j
  have := isIso_of_hom_simple hj
  obtain ⟨k, hk⟩ := e.surjective ⟨i, j⟩
  refine ⟨k, ?_⟩
  beta_reduce
  rw [hk]
  exact ⟨(asIso (u i j ≫ g')).symm⟩

/-- Every object of the unitary centre has a dual on both sides. -/
theorem nonempty_duals (z : (isUnitary C).FullSubcategory) :
    Nonempty (HasRightDual z) ∧ Nonempty (HasLeftDual z) := by
  obtain ⟨E', _, _⟩ := hasStandardDuals C z.obj.1
  obtain ⟨e', he', -, P, -⟩ := HalfBraiding.exists_dual (E' := E') z.obj.2 z.property
  exact ⟨⟨@HasRightDual.mk _ _ _ z ⟨⟨E', e'⟩, he'⟩ P⟩,
    ⟨@HasLeftDual.mk _ _ _ z ⟨⟨E', e'⟩, he'⟩ (@ExactPairing.daggerSwap _ _ _ _ _ _ P _)⟩⟩

/-- The unitary centre of a unitary fusion category is a unitary fusion category.
`module: centre-semisimple.fusion` -/
theorem isUnitaryFusionCategory (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    IsUnitaryFusionCategory (Center.isUnitary C).FullSubcategory :=
  { isSemisimpleCategory, daggerPositive with
    finiteDimensional_hom := finiteDimensional_hom
    exists_simple_representatives := exists_simple_representatives
    simple_tensorUnit := simple_unit
    nonempty_hasRightDual := fun z ↦ (nonempty_duals z).1
    nonempty_hasLeftDual := fun z ↦ (nonempty_duals z).2 }

/-- The unitary centre has finitely many pairwise non-isomorphic simple objects with standard duals,
every simple object is isomorphic to one of them, every object is an orthogonal sum of simple ones,
and the endomorphisms of a simple object are the complex numbers.
`module: centre-semisimple.simples` -/
theorem exists_simple_objects (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    (∃ (n : ℕ) (Z Z' : Fin n → (Center.isUnitary C).FullSubcategory)
        (p : ∀ i, ExactPairing (Z i) (Z' i)),
      (∀ i, Simple (Z i)) ∧ (∀ i, @ExactPairing.IsStandard _ _ _ _ (Z i) (Z' i) (p i)) ∧
      (∀ i j, Nonempty (Z i ≅ Z j) → i = j) ∧
      ∀ z : (Center.isUnitary C).FullSubcategory, Simple z → ∃ i, Nonempty (z ≅ Z i)) ∧
    (∀ z : (Center.isUnitary C).FullSubcategory,
      ∃ (n : ℕ) (Z : Fin n → (Center.isUnitary C).FullSubcategory) (u : ∀ i, Z i ⟶ z),
        (∀ i, Simple (Z i)) ∧ (∀ i, u i ≫ (u i)† = 𝟙 (Z i)) ∧
        (∀ i j, i ≠ j → u i ≫ (u j)† = 0) ∧ ∑ i, (u i)† ≫ u i = 𝟙 z) ∧
    ∀ z : (Center.isUnitary C).FullSubcategory, Simple z ↔
      𝟙 z ≠ 0 ∧ ∀ h : z ⟶ z, ∃ c : ℂ, h = c • 𝟙 z := by
  have := isUnitaryFusionCategory C
  refine ⟨exists_standard_representatives _, exists_orthogonal_decomposition, fun z ↦
    ⟨fun hz ↦ ⟨id_ne_zero z, fun h ↦ ?_⟩, fun h ↦ simple_of_forall_smul h.1 h.2⟩⟩
  exact ⟨_, (endAlgEquivOfSimple_smul_id ℂ (End.of h)).symm⟩

end CategoryTheory.Center
