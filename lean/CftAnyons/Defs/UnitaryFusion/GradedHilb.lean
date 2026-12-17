/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.FusionCategory
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Graded Hilbert spaces form a unitary fusion category

For a finite group `G` we construct the category of finite-dimensional `G`-graded Hilbert spaces
and prove that it is a unitary fusion category, with no hypothesis left. An object is a finite set
with a degree map to `G`, and stands for the Hilbert space with that set as a homogeneous
orthonormal basis. A morphism `X ⟶ Y` is a complex matrix with rows indexed by the basis of `X` and
columns indexed by the basis of `Y` that vanishes between different degrees. Composition in
diagrammatic order is the matrix product, the tensor product is the Kronecker product, degrees
multiply, and the adjoint is the conjugate transpose.

For the trivial group this is the category of finite-dimensional Hilbert spaces. In general it has
one simple object for each element of `G`.

This file is a test of the definitions: it shows that `IsUnitaryFusionCategory` is satisfiable. No
definition file imports it.

## Main definitions

* `CategoryTheory.GradedHilb G`: the category.
* `CategoryTheory.GradedHilb.point g`: the one-dimensional space of degree `g`.

## Main results

* `CategoryTheory.GradedHilb.instIsUnitaryFusionCategory`: it is a unitary fusion category.
* `CategoryTheory.GradedHilb.nonempty_point_iso_iff`: the spaces `point g` are simple and pairwise
  non-isomorphic.
-/

@[expose] public section

open Matrix

namespace CategoryTheory

open MonoidalCategory Limits
open scoped DaggerCategory Kronecker

universe w

/-- A finite-dimensional `G`-graded Hilbert space with a chosen homogeneous orthonormal basis: a
finite type `ι` and the degree `deg x` of each basis vector `x`. `db: graded-hilbert-space` -/
structure GradedHilb (G : Type w) where
  /-- The index set of the orthonormal basis. -/
  ι : Type w
  [fintype : Fintype ι]
  [decidableEq : DecidableEq ι]
  /-- The degree of a basis vector. -/
  deg : ι → G

namespace GradedHilb

attribute [instance] fintype decidableEq

variable {G : Type w}

/-- The matrices that vanish between basis vectors of different degrees. They are the morphisms
`X ⟶ Y`. `db: graded-matrix` -/
def homSubmodule (X Y : GradedHilb G) : Submodule ℂ (Matrix X.ι Y.ι ℂ) where
  carrier := {A | ∀ x y, X.deg x ≠ Y.deg y → A x y = 0}
  add_mem' ha hb x y h := by simp [ha x y h, hb x y h]
  zero_mem' := by simp
  smul_mem' c A ha x y h := by simp [ha x y h]

instance : Category (GradedHilb G) where
  Hom X Y := homSubmodule X Y
  id X := ⟨1, fun x y h ↦ Matrix.one_apply_ne (by rintro rfl; exact h rfl)⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun x z h ↦ Finset.sum_eq_zero fun y _ ↦ by
    change f.1 x y * g.1 y z = 0
    by_cases hy : X.deg x = Y.deg y
    · rw [g.2 y z (hy ▸ h), mul_zero]
    · rw [f.2 x y hy, zero_mul]⟩
  id_comp f := Subtype.ext (Matrix.one_mul f.1)
  comp_id f := Subtype.ext (Matrix.mul_one f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc f.1 g.1 h.1)

variable {X Y Z : GradedHilb G}

/-- The morphism with a given matrix. `db: graded-matrix-hom` -/
def ofMatrix (A : Matrix X.ι Y.ι ℂ) (h : ∀ x y, X.deg x ≠ Y.deg y → A x y = 0) : X ⟶ Y :=
  ⟨A, h⟩

instance : Preadditive (GradedHilb G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.mul_add f.1 g.1 g'.1)

instance : Linear ℂ (GradedHilb G) where
  homModule X Y := inferInstanceAs (Module ℂ (homSubmodule X Y))
  smul_comp _ _ _ c f g := Subtype.ext (Matrix.smul_mul c f.1 g.1)
  comp_smul _ _ _ f c g := Subtype.ext (Matrix.mul_smul f.1 c g.1)

/-- The matrix of a morphism, as a linear map. `db: graded-hom-matrix` -/
def mat : (X ⟶ Y) →ₗ[ℂ] Matrix X.ι Y.ι ℂ := (homSubmodule X Y).subtype

theorem mat_injective : Function.Injective (mat : (X ⟶ Y) → _) := Subtype.val_injective

theorem mat_eq_zero (f : X ⟶ Y) {x : X.ι} {y : Y.ι} (h : X.deg x ≠ Y.deg y) : mat f x y = 0 :=
  f.2 x y h

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : ∀ x y, mat f x y = mat g x y) : f = g :=
  mat_injective (Matrix.ext h)

@[simp]
theorem mat_ofMatrix (A : Matrix X.ι Y.ι ℂ) (h) : mat (ofMatrix A h : X ⟶ Y) = A := rfl

@[simp]
theorem mat_id : mat (𝟙 X) = 1 := rfl

@[simp]
theorem mat_comp (f : X ⟶ Y) (g : Y ⟶ Z) : mat (f ≫ g) = mat f * mat g := rfl

instance : DaggerCategory (GradedHilb G) where
  dagger f := ofMatrix (mat f)ᴴ fun x y h ↦ by simp [mat_eq_zero f h.symm]
  dagger_comp f g := mat_injective (by simp)
  dagger_dagger f := mat_injective (by simp)

@[simp]
theorem mat_dagger (f : X ⟶ Y) : mat f† = (mat f)ᴴ := rfl

instance : DaggerPreadditive (GradedHilb G) where
  dagger_add f g := mat_injective (by simp)

instance : DaggerLinear ℂ (GradedHilb G) where
  dagger_smul c f := mat_injective (by simp)

instance (X Y : GradedHilb G) : FiniteDimensional ℂ (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional ℂ (homSubmodule X Y))

/-! ### Positivity -/

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
/-- `f f*` is positive and respects the degree, so it has a square root that respects the degree.
The root is taken in each degree separately. -/
theorem exists_comp_dagger_eq (f : X ⟶ Y) : ∃ g : X ⟶ X, g ≫ g† = f ≫ f† := by
  classical
  have hM (g : G) : ∃ B, (mat f * (mat f)ᴴ).submatrix (Subtype.val : {x // X.deg x = g} → X.ι)
      Subtype.val = B * star B :=
    CStarAlgebra.nonneg_iff_eq_mul_star_self.1
      ((posSemidef_self_mul_conjTranspose (mat f)).submatrix _).nonneg
  choose B hB using hM
  let A : Matrix X.ι X.ι ℂ := fun x x' ↦
    if h : X.deg x' = X.deg x then B (X.deg x) ⟨x, rfl⟩ ⟨x', h⟩ else 0
  have hA {g : G} {x : X.ι} (hx : X.deg x = g) (x' : X.ι) :
      A x x' = if h : X.deg x' = g then B g ⟨x, hx⟩ ⟨x', h⟩ else 0 := by subst hx; rfl
  refine ⟨ofMatrix A fun x y h ↦ dite_eq_right h.symm, ?_⟩
  ext x y
  by_cases h : X.deg x = X.deg y
  · have := congrFun₂ (hB (X.deg y)) ⟨x, h⟩ ⟨y, rfl⟩
    simp only [submatrix_apply, Matrix.mul_apply, star_apply] at this
    simp only [mat_comp, mat_dagger, mat_ofMatrix, Matrix.mul_apply, conjTranspose_apply] at this ⊢
    rw [this, ← Fintype.sum_subtype_add_sum_subtype (fun z ↦ X.deg z = X.deg y)]
    rw [Finset.sum_eq_zero (s := Finset.univ (α := {z // ¬ X.deg z = X.deg y})), add_zero]
    · exact Finset.sum_congr rfl fun z _ ↦ by rw [hA h, hA rfl, dite_eq_left z.2, dite_eq_left z.2]
    · exact fun z _ ↦ by rw [hA h, dite_eq_right z.2, zero_mul]
  · rw [mat_eq_zero _ h, mat_eq_zero _ h]

open scoped ComplexOrder in
instance : DaggerPositive (GradedHilb G) where
  eq_zero_of_comp_dagger_eq_zero f h := mat_injective <| by
    simpa only [mat_comp, mat_dagger, map_zero, Matrix.self_mul_conjTranspose_eq_zero] using
      congrArg mat h
  exists_end_comp_dagger_eq := exists_comp_dagger_eq

/-! ### Permutation matrices -/

/-- `f` maps the basis vector `x` to the basis vector `e x`. -/
private def IsPerm (f : X ⟶ Y) (e : X.ι → Y.ι) : Prop :=
  ∀ x y, mat f x y = if e x = y then 1 else 0

private theorem IsPerm.id (X : GradedHilb G) : IsPerm (𝟙 X) _root_.id := fun _ _ ↦ Matrix.one_apply

private theorem IsPerm.comp_apply {f : X ⟶ Y} {e : X.ι → Y.ι} (hf : IsPerm f e) (g : Y ⟶ Z) (x z) :
    mat (f ≫ g) x z = mat g (e x) z := by
  simp [Matrix.mul_apply, hf _ _]

private theorem IsPerm.comp {f : X ⟶ Y} {e : X.ι → Y.ι} (hf : IsPerm f e) {g : Y ⟶ Z}
    {e' : Y.ι → Z.ι} (hg : IsPerm g e') : IsPerm (f ≫ g) (e' ∘ e) := fun x z ↦ by
  rw [hf.comp_apply, hg]; rfl

private theorem IsPerm.hom_eq {f g : X ⟶ Y} {e : X.ι → Y.ι} (hf : IsPerm f e)
    (hg : IsPerm g e) : f = g :=
  hom_ext fun x y ↦ (hf x y).trans (hg x y).symm

/-- The morphism that maps the basis vector `x` to the basis vector `e x`.
`db: graded-permutation` -/
def permHom (e : X.ι → Y.ι) (h : ∀ x, X.deg x = Y.deg (e x)) : X ⟶ Y :=
  ofMatrix (.of fun x y ↦ if e x = y then 1 else 0) fun x y hxy ↦
    ite_eq_right fun hy ↦ hxy (by rw [h, hy])

private theorem isPerm_permHom (e : X.ι → Y.ι) (h) : IsPerm (permHom e h : X ⟶ Y) e := fun _ _ ↦ rfl

/-- The unitary isomorphism of a bijection of the bases that preserves the degree.
`db: graded-permutation-iso` -/
def permIso (e : X.ι ≃ Y.ι) (h : ∀ x, X.deg x = Y.deg (e x)) : X ≅ Y where
  hom := permHom e h
  inv := permHom e.symm fun y ↦ by rw [h, e.apply_symm_apply]
  hom_inv_id := by
    exact ((isPerm_permHom _ _).comp (isPerm_permHom _ _)).hom_eq
      (by rw [e.symm_comp_self]; exact .id X)
  inv_hom_id := by
    exact ((isPerm_permHom _ _).comp (isPerm_permHom _ _)).hom_eq
      (by rw [e.self_comp_symm]; exact .id Y)

private theorem isPerm_permIso (e : X.ι ≃ Y.ι) (h) : IsPerm (permIso e h : X ≅ Y).hom e :=
  fun _ _ ↦ rfl

theorem permIso_isUnitary (e : X.ι ≃ Y.ι) (h) : (permIso e h : X ≅ Y).IsUnitary := by
  ext y x
  have hinv : IsPerm (permIso e h).inv e.symm := fun _ _ ↦ rfl
  rw [mat_dagger, conjTranspose_apply, isPerm_permIso, hinv]
  simp [e.symm_apply_eq, eq_comm, apply_ite]

theorem mat_comp_permIso_hom (e : Y.ι ≃ Z.ι) (h) (f : X ⟶ Y) (x y) :
    mat (f ≫ (permIso e h : Y ≅ Z).hom) x (e y) = mat f x y := by
  simp [Matrix.mul_apply, isPerm_permIso e h _ _]

/-! ### Tensor product -/

variable [Group G]

@[simps]
instance : MonoidalCategoryStruct (GradedHilb G) where
  tensorObj X Y := { ι := X.ι × Y.ι, deg := fun p ↦ X.deg p.1 * Y.deg p.2 }
  whiskerLeft X {Y Z} f := ofMatrix (1 ⊗ₖ mat f) fun p q h ↦ by
    by_cases hp : p.1 = q.1
    · have := mat_eq_zero f fun h' ↦ h (congrArg₂ (· * ·) (congrArg X.deg hp) h')
      exact mul_eq_zero_of_right _ this
    · exact mul_eq_zero_of_left (Matrix.one_apply_ne hp) _
  whiskerRight {X Y} f Z := ofMatrix (mat f ⊗ₖ 1) fun p q h ↦ by
    by_cases hp : p.2 = q.2
    · have := mat_eq_zero f fun h' ↦ h (congrArg₂ (· * ·) h' (congrArg Z.deg hp))
      exact mul_eq_zero_of_left this _
    · exact mul_eq_zero_of_right _ (Matrix.one_apply_ne hp)
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ofMatrix (mat f ⊗ₖ mat g) fun p q h ↦ by
    by_cases hp : X₁.deg p.1 = Y₁.deg q.1
    · exact mul_eq_zero_of_right _ (mat_eq_zero g fun h' ↦ h (congrArg₂ (· * ·) hp h'))
    · exact mul_eq_zero_of_left (mat_eq_zero f hp) _
  tensorUnit := { ι := PUnit, deg := fun _ ↦ 1 }
  associator X Y Z := permIso (Equiv.prodAssoc _ _ _) fun _ ↦ mul_assoc _ _ _
  leftUnitor X := permIso (Equiv.punitProd _) fun _ ↦ one_mul _
  rightUnitor X := permIso (Equiv.prodPUnit _) fun _ ↦ mul_one _

@[simp]
theorem mat_tensorHom {X₁ Y₁ X₂ Y₂ : GradedHilb G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    mat (f ⊗ₘ g) = mat f ⊗ₖ mat g := rfl

@[simp]
theorem mat_whiskerLeft (X : GradedHilb G) {Y Z : GradedHilb G} (f : Y ⟶ Z) :
    mat (X ◁ f) = 1 ⊗ₖ mat f := rfl

@[simp]
theorem mat_whiskerRight {X Y : GradedHilb G} (f : X ⟶ Y) (Z : GradedHilb G) :
    mat (f ▷ Z) = mat f ⊗ₖ 1 := rfl

private theorem IsPerm.tensor {X₁ Y₁ X₂ Y₂ : GradedHilb G} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    {e : X₁.ι → Y₁.ι} {e' : X₂.ι → Y₂.ι} (hf : IsPerm f e) (hg : IsPerm g e') :
    IsPerm (f ⊗ₘ g) (Prod.map e e') := fun p q ↦ by
  rw [mat_tensorHom, kroneckerMap_apply, hf, hg]
  by_cases h₁ : e p.1 = q.1 <;> by_cases h₂ : e' p.2 = q.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

private theorem isPerm_associator (X Y Z : GradedHilb G) :
    IsPerm (α_ X Y Z).hom (Equiv.prodAssoc X.ι Y.ι Z.ι) := isPerm_permIso _ _

private theorem isPerm_leftUnitor (X : GradedHilb G) :
    IsPerm (λ_ X).hom (Equiv.punitProd X.ι) := isPerm_permIso _ _

private theorem isPerm_rightUnitor (X : GradedHilb G) :
    IsPerm (ρ_ X).hom (Equiv.prodPUnit X.ι) := isPerm_permIso _ _

instance : MonoidalCategory (GradedHilb G) :=
  .ofTensorHom
    (id_tensorHom_id := fun X Y ↦
      mat_injective (one_kronecker_one (m := X.ι) (n := Y.ι) (α := ℂ)))
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
      mat_injective (mul_kronecker_mul (mat f₁) (mat g₁) (mat f₂) (mat g₂)).symm)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      ext x y
      obtain ⟨y, rfl⟩ := (Equiv.prodAssoc Y₁.ι Y₂.ι Y₃.ι).surjective y
      rw [(isPerm_associator _ _ _).comp_apply]
      exact (mat_comp_permIso_hom _ _ _ _ _).trans (mul_assoc _ _ _))
    (leftUnitor_naturality := fun {X Y} f ↦ by
      ext x y
      obtain ⟨y, rfl⟩ := (Equiv.punitProd Y.ι).surjective y
      rw [(isPerm_leftUnitor _).comp_apply]
      exact (mat_comp_permIso_hom _ _ _ _ _).trans (one_mul _))
    (rightUnitor_naturality := fun {X Y} f ↦ by
      ext x y
      obtain ⟨y, rfl⟩ := (Equiv.prodPUnit Y.ι).surjective y
      rw [(isPerm_rightUnitor _).comp_apply]
      exact (mat_comp_permIso_hom _ _ _ _ _).trans (mul_one _))
    (pentagon := fun W X Y Z ↦ by
      exact (((isPerm_associator W X Y).tensor (.id Z)).comp ((isPerm_associator _ _ _).comp
        ((IsPerm.id W).tensor (isPerm_associator X Y Z)))).hom_eq
        ((isPerm_associator _ _ _).comp (isPerm_associator _ _ _)))
    (triangle := fun X Y ↦ by
      exact ((isPerm_associator _ _ _).comp ((IsPerm.id X).tensor (isPerm_leftUnitor Y))).hom_eq
        ((isPerm_rightUnitor X).tensor (.id Y)))

instance : MonoidalPreadditive (GradedHilb G) where
  whiskerLeft_zero := mat_injective (kronecker_zero _)
  zero_whiskerRight := mat_injective (zero_kronecker _)
  whiskerLeft_add _ _ := mat_injective (kronecker_add _ _ _)
  add_whiskerRight _ _ := mat_injective (add_kronecker _ _ _)

instance : MonoidalLinear ℂ (GradedHilb G) where
  whiskerLeft_smul _ _ _ c _ := mat_injective (kronecker_smul c _ _)
  smul_whiskerRight c _ _ _ _ := mat_injective (smul_kronecker c _ _)

instance : DaggerMonoidal (GradedHilb G) where
  dagger_whiskerLeft X _ _ f := mat_injective <| by
    rw [mat_dagger, mat_whiskerLeft, mat_whiskerLeft, conjTranspose_kronecker, mat_dagger,
      conjTranspose_one]
  dagger_whiskerRight f X := mat_injective <| by
    rw [mat_dagger, mat_whiskerRight, mat_whiskerRight, conjTranspose_kronecker, mat_dagger,
      conjTranspose_one]
  associator_isUnitary _ _ _ := permIso_isUnitary _ _
  leftUnitor_isUnitary _ := permIso_isUnitary _ _
  rightUnitor_isUnitary _ := permIso_isUnitary _ _

/-! ### Kernels -/

section Kernel

omit [Group G]

/-- The part of degree `g` of the kernel of `f`, as a space of row vectors. -/
private def kerSubmodule (f : X ⟶ Y) (g : G) : Submodule ℂ (X.ι → ℂ) where
  carrier := {v | (∀ x, X.deg x ≠ g → v x = 0) ∧ v ᵥ* mat f = 0}
  add_mem' ha hb :=
    ⟨fun x h ↦ by simp [ha.1 x h, hb.1 x h], by rw [Matrix.add_vecMul, ha.2, hb.2, add_zero]⟩
  zero_mem' := by simp
  smul_mem' c v hv := ⟨fun x h ↦ by simp [hv.1 x h], by rw [Matrix.smul_vecMul, hv.2, smul_zero]⟩

variable [Finite G]

/-- A basis of the part of degree `g` of the kernel. -/
private noncomputable def kerBasis (f : X ⟶ Y) (g : G) :
    Module.Basis (Fin (Module.finrank ℂ (kerSubmodule f g))) ℂ (kerSubmodule f g) :=
  Module.finBasis ℂ _

/-- The kernel of `f`, with the chosen bases of its homogeneous parts. -/
private noncomputable def kerObj (f : X ⟶ Y) : GradedHilb G :=
  letI := Fintype.ofFinite G
  letI := Classical.decEq G
  { ι := Σ g : G, Fin (Module.finrank ℂ (kerSubmodule f g))
    deg := Sigma.fst }

/-- The inclusion of the kernel. Its rows are the basis vectors. -/
private noncomputable def kerι (f : X ⟶ Y) : kerObj f ⟶ X :=
  ofMatrix (.of fun k x ↦ (kerBasis f k.1 k.2).1 x) fun k x h ↦ (kerBasis f k.1 k.2).2.1 x h.symm

private theorem mat_comp_kerι {f : X ⟶ Y} (A : Z ⟶ kerObj f) (z : Z.ι) :
    mat (A ≫ kerι f) z =
      (∑ i, mat A z ⟨Z.deg z, i⟩ • kerBasis f (Z.deg z) i : kerSubmodule f (Z.deg z)).1 := by
  let := Fintype.ofFinite G
  funext x
  have h₂ : mat (A ≫ kerι f) z x =
      ∑ g : G, ∑ i, mat A z ⟨g, i⟩ * (kerBasis f g i).1 x :=
    Fintype.sum_sigma (fun k : Σ g : G, Fin (Module.finrank ℂ (kerSubmodule f g)) ↦
      mat A z k * (kerBasis f k.1 k.2).1 x)
  rw [h₂, Finset.sum_eq_single (Z.deg z)]
  · simp [Finset.sum_apply]
  · intro g _ hg
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mat_eq_zero A (x := z) (y := ⟨g, i⟩) hg.symm, zero_mul]
  · simp

private theorem kerι_comp (f : X ⟶ Y) : kerι f ≫ f = 0 :=
  mat_injective <| by
    funext k
    exact (kerBasis f k.1 k.2).2.2

private theorem comp_kerι_injective {f : X ⟶ Y} {A B : Z ⟶ kerObj f} (h : A ≫ kerι f = B ≫ kerι f) :
    A = B := by
  ext z ⟨g, i⟩
  by_cases hg : Z.deg z = g
  · subst hg
    have := congrFun (congrArg mat h) z
    rw [mat_comp_kerι, mat_comp_kerι] at this
    have := congrArg (fun v ↦ (kerBasis f (Z.deg z)).repr v i) (Subtype.ext this)
    simpa only [Module.Basis.repr_sum_self] using this
  · exact (mat_eq_zero A hg).trans (mat_eq_zero B hg).symm

omit [Finite G] in
private theorem row_mem_kerSubmodule {f : X ⟶ Y} {t : Z ⟶ X} (ht : t ≫ f = 0) (z : Z.ι) :
    mat t z ∈ kerSubmodule f (Z.deg z) :=
  ⟨fun _ h ↦ mat_eq_zero t h.symm, congrFun (congrArg mat ht) z⟩

open scoped Classical in
/-- The factorisation through the kernel: expand each row of `t` in the chosen basis. -/
private noncomputable def kerLift {f : X ⟶ Y} (t : Z ⟶ X) (ht : t ≫ f = 0) : Z ⟶ kerObj f :=
  ofMatrix (.of fun z k ↦ if h : Z.deg z = k.1 then
    (kerBasis f k.1).repr ⟨mat t z, h ▸ row_mem_kerSubmodule ht z⟩ k.2 else 0)
    fun _ _ h ↦ dite_eq_right h

private theorem kerLift_comp {f : X ⟶ Y} (t : Z ⟶ X) (ht : t ≫ f = 0) :
    kerLift t ht ≫ kerι f = t := by
  refine mat_injective (funext fun z ↦ ?_)
  rw [mat_comp_kerι]
  have (i : Fin _) : mat (kerLift t ht) z ⟨Z.deg z, i⟩ =
      (kerBasis f (Z.deg z)).repr ⟨mat t z, row_mem_kerSubmodule ht z⟩ i := dite_eq_left rfl
  simp only [this, Module.Basis.sum_repr]

instance : HasKernels (GradedHilb G) where
  has_limit f := ⟨⟨_, KernelFork.IsLimit.ofι (kerι f) (kerι_comp f) (fun t ht ↦ kerLift t ht)
    (fun t ht ↦ kerLift_comp t ht)
    fun t ht _ hm ↦ comp_kerι_injective (hm.trans (kerLift_comp t ht).symm)⟩⟩

end Kernel

/-! ### Finite direct sums -/

section Biproduct

omit [Group G]

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The direct sum, with the disjoint union of the bases. -/
private abbrev sumObj (F : J → GradedHilb G) : GradedHilb G where
  ι := Σ i, (F i).ι
  deg p := (F p.1).deg p.2

/-- The inclusion of a summand. -/
private def sumι (F : J → GradedHilb G) (j : J) : F j ⟶ sumObj F :=
  permHom (fun y ↦ ⟨j, y⟩) fun _ ↦ rfl

private theorem isPerm_sumι (F : J → GradedHilb G) (j : J) :
    IsPerm (sumι F j) fun y ↦ (⟨j, y⟩ : Σ i, (F i).ι) :=
  isPerm_permHom _ _

private theorem mat_sumι_dagger (F : J → GradedHilb G) (j : J) (p : Σ i, (F i).ι) (y : (F j).ι) :
    mat (sumι F j)† p y = if (⟨j, y⟩ : Σ i, (F i).ι) = p then 1 else 0 := by
  rw [mat_dagger, conjTranspose_apply, isPerm_sumι, apply_ite star, star_one, star_zero]

/-- The direct sum with its inclusions and their adjoints. -/
private abbrev sumBicone (F : J → GradedHilb G) : Bicone F where
  pt := sumObj F
  π j := (sumι F j)†
  ι j := sumι F j
  ι_π j j' := by
    ext x y
    refine ((isPerm_sumι F j).comp_apply _ _ _).trans ((mat_sumι_dagger F _ _ _).trans ?_)
    by_cases h : j = j'
    · subst h
      simp [Matrix.one_apply, eq_comm]
    · have h' : ¬ (⟨j', y⟩ : Σ i, (F i).ι) = ⟨j, x⟩ := fun e ↦ h (congrArg Sigma.fst e).symm
      rw [dite_eq_right h, ite_eq_right h']
      rfl

private theorem sumBicone_total (F : J → GradedHilb G) :
    ∑ j, (sumBicone F).π j ≫ (sumBicone F).ι j = 𝟙 (sumBicone F).pt := by
  refine mat_injective (Matrix.ext fun p q ↦ ?_)
  rw [map_sum, Matrix.sum_apply]
  let φ (k : Σ j, (F j).ι) : ℂ := (if k = p then 1 else 0) * if k = q then 1 else 0
  have h (j : J) (y : (F j).ι) : mat (sumι F j)† p y * mat (sumι F j) y q = φ ⟨j, y⟩ :=
    congrArg₂ (· * ·) (mat_sumι_dagger F j p y) (isPerm_sumι F j y q)
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun y _ ↦ h j y).trans ?_
  refine (Fintype.sum_sigma φ).symm.trans ?_
  refine (Fintype.sum_eq_single p fun k hk ↦ by
    simp only [φ, ite_eq_right hk, zero_mul]).trans ?_
  simp only [φ, ite_eq_left, one_mul]
  exact Matrix.one_apply.symm

instance : HasFiniteBiproducts (GradedHilb G) where
  out _ := ⟨fun F ↦ hasBiproduct_of_total (sumBicone F) (sumBicone_total F)⟩

end Biproduct

/-! ### Simple objects -/

section Simple

omit [Group G]

/-- The one-dimensional graded Hilbert space of degree `g`. `db: graded-point` -/
abbrev point (g : G) : GradedHilb G where
  ι := PUnit
  deg _ := g

instance (g : G) : Simple (point g) where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨fun _ h ↦ ?_, fun h ↦ ?_⟩
    · have h₁ : 𝟙 (point g) = 0 := by
        rw [← IsIso.inv_hom_id f]
        exact (congrArg (inv f ≫ ·) h).trans comp_zero
      have h₂ : (1 : Matrix PUnit PUnit ℂ) ⟨⟩ ⟨⟩ = 0 := congrFun₂ (congrArg mat h₁) ⟨⟩ ⟨⟩
      simp at h₂
    · obtain ⟨y, hy⟩ : ∃ y, mat f y ⟨⟩ ≠ 0 := by
        by_contra! h'
        exact h (hom_ext fun y _ ↦ h' y)
      have hd : g = Y.deg y := by
        by_contra hg
        exact hy (mat_eq_zero f (Ne.symm hg))
      have : IsSplitEpi f := ⟨⟨(mat f y ⟨⟩)⁻¹ • permHom (fun _ ↦ y) fun _ ↦ hd, ?_⟩⟩
      · exact isIso_of_mono_of_isSplitEpi f
      · refine hom_ext fun a b ↦ ?_
        rw [Linear.smul_comp, map_smul, Matrix.smul_apply]
        exact (congrArg _ ((isPerm_permHom _ _).comp_apply f a b)).trans (inv_mul_cancel₀ hy)

/-- Every simple object is isomorphic to a one-dimensional space. -/
theorem exists_iso_point (X : GradedHilb G) [Simple X] : ∃ g, Nonempty (X ≅ point g) := by
  have : Nonempty X.ι := by
    by_contra! h
    exact id_ne_zero X (hom_ext fun x ↦ isEmptyElim x)
  obtain ⟨x⟩ := this
  let j : point (X.deg x) ⟶ X := permHom (fun _ ↦ x) fun _ ↦ rfl
  have hj : j ≫ j† = 𝟙 _ := hom_ext fun a b ↦ by
    have h : IsPerm j fun _ ↦ x := isPerm_permHom _ _
    rw [h.comp_apply, mat_dagger, conjTranspose_apply, h, ite_eq_left rfl, star_one]
    exact (Matrix.one_apply_eq _).symm
  have : IsSplitMono j := ⟨⟨j†, hj⟩⟩
  have : IsIso j := isIso_of_mono_of_ne_zero fun h ↦ by
    rw [h, zero_comp] at hj
    exact id_ne_zero _ hj.symm
  exact ⟨_, ⟨(asIso j).symm⟩⟩

/-- The one-dimensional spaces of different degrees are not isomorphic. -/
theorem nonempty_point_iso_iff {g h : G} : Nonempty (point g ≅ point h) ↔ g = h := by
  refine ⟨fun ⟨i⟩ ↦ ?_, fun e ↦ ⟨eqToIso (congrArg point e)⟩⟩
  by_contra hne
  have h₀ : i.hom = 0 := hom_ext fun x y ↦ mat_eq_zero i.hom (x := x) (y := y) hne
  have h₁ : 𝟙 (point g) = 0 := by rw [← i.hom_inv_id, h₀, zero_comp]
  exact id_ne_zero _ h₁

/-- Every object is the direct sum of the lines spanned by its basis vectors. -/
private noncomputable def isoSum (X : GradedHilb G) :
    X ≅ sumObj fun i : Fin (Fintype.card X.ι) ↦ point (X.deg ((Fintype.equivFin X.ι).symm i)) :=
  permIso ((Fintype.equivFin X.ι).trans (Equiv.sigmaPUnit _).symm) fun x ↦
    congrArg X.deg ((Fintype.equivFin X.ι).symm_apply_apply x).symm

instance [Finite G] : IsSemisimpleCategory (GradedHilb G) where
  exists_iso_biproduct_simple X := ⟨_, _, fun _ ↦ inferInstance, ⟨isoSum X ≪≫
    biproduct.uniqueUpToIso _ (isBilimitOfTotal (sumBicone _) (sumBicone_total _))⟩⟩

instance [Finite G] : IsFiniteLinearCategory ℂ (GradedHilb G) where
  finiteDimensional_hom _ _ := inferInstance
  exists_simple_representatives := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G
    refine ⟨n, fun i ↦ point (e.symm i), fun _ ↦ inferInstance, fun X _ ↦ ?_⟩
    obtain ⟨g, ⟨i⟩⟩ := exists_iso_point X
    exact ⟨e g, ⟨i ≪≫ eqToIso (congrArg point (e.symm_apply_apply g).symm)⟩⟩

end Simple

/-! ### Duals -/

section Dual

/-- The dual space, with the dual basis and inverse degrees. -/
private abbrev dual (X : GradedHilb G) : GradedHilb G where
  ι := X.ι
  deg x := (X.deg x)⁻¹

/-- The coevaluation `1 ↦ ∑ x, x ⊗ x*`. -/
private def coev (X : GradedHilb G) : 𝟙_ (GradedHilb G) ⟶ X ⊗ dual X :=
  ofMatrix (.of fun _ p ↦ if (p.1 : X.ι) = p.2 then 1 else 0) fun _ p h ↦ ite_eq_right fun h' ↦
    h (by change 1 = X.deg p.1 * (X.deg p.2)⁻¹; rw [h', mul_inv_cancel])

/-- The evaluation `x* ⊗ y ↦ δ x y`. -/
private def ev (X : GradedHilb G) : dual X ⊗ X ⟶ 𝟙_ (GradedHilb G) :=
  ofMatrix (.of fun p _ ↦ if (p.1 : X.ι) = p.2 then 1 else 0) fun p _ h ↦ ite_eq_right fun h' ↦
    h (by change (X.deg p.1)⁻¹ * X.deg p.2 = 1; rw [h', inv_mul_cancel])

private theorem isPerm_associator_inv (X Y Z : GradedHilb G) :
    IsPerm (α_ X Y Z).inv (Equiv.prodAssoc X.ι Y.ι Z.ι).symm := fun _ _ ↦ rfl

private theorem isPerm_leftUnitor_inv (X : GradedHilb G) :
    IsPerm (λ_ X).inv (Equiv.punitProd X.ι).symm := fun _ _ ↦ rfl

private theorem isPerm_rightUnitor_inv (X : GradedHilb G) :
    IsPerm (ρ_ X).inv (Equiv.prodPUnit X.ι).symm := fun _ _ ↦ rfl

/-- `dual X` is dual to `X`. -/
@[implicit_reducible]
private def exactPairing (X : GradedHilb G) : ExactPairing X (dual X) where
  coevaluation' := coev X
  evaluation' := ev X
  coevaluation_evaluation' := by
    refine hom_ext fun p q ↦ Eq.trans ?_
      (((isPerm_rightUnitor (dual X)).comp (isPerm_leftUnitor_inv (dual X))) p q).symm
    obtain ⟨y, ⟨⟩⟩ := p
    obtain ⟨⟨⟩, z⟩ := q
    have h (k : X.ι × X.ι × X.ι) :
        mat ((α_ (dual X) X (dual X)).inv ≫ ev X ▷ dual X) k (⟨⟩, z) =
          (if k.1 = k.2.1 then 1 else 0) * if k.2.2 = z then 1 else 0 :=
      (isPerm_associator_inv _ _ _).comp_apply _ _ _
    have h' (k : X.ι × X.ι × X.ι) : mat (dual X ◁ coev X) (y, ⟨⟩) k =
        (if y = k.1 then 1 else 0) * if k.2.1 = k.2.2 then 1 else 0 := rfl
    refine (Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· * ·) (h' k) (h k)).trans ?_
    refine (Fintype.sum_prod_type _).trans ?_
    simp [Fintype.sum_prod_type, Prod.ext_iff]
  evaluation_coevaluation' := by
    refine hom_ext fun p q ↦ Eq.trans ?_
      (((isPerm_leftUnitor X).comp (isPerm_rightUnitor_inv X)) p q).symm
    obtain ⟨⟨⟩, y⟩ := p
    obtain ⟨z, ⟨⟩⟩ := q
    have h (k : (X.ι × X.ι) × X.ι) :
        mat ((α_ X (dual X) X).hom ≫ X ◁ ev X) k (z, ⟨⟩) =
          (if k.1.1 = z then 1 else 0) * if k.1.2 = k.2 then 1 else 0 :=
      (isPerm_associator _ _ _).comp_apply _ _ _
    have h' (k : (X.ι × X.ι) × X.ι) : mat (coev X ▷ X) (⟨⟩, y) k =
        (if k.1.1 = k.1.2 then 1 else 0) * if y = k.2 then 1 else 0 := rfl
    refine (Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· * ·) (h' k) (h k)).trans ?_
    refine (Fintype.sum_prod_type _).trans ?_
    simp [Fintype.sum_prod_type, Prod.ext_iff, eq_comm (a := z)]

end Dual

instance [Finite G] : IsFusionCategory (GradedHilb G) where
  simple_tensorUnit := inferInstanceAs (Simple (point 1))
  nonempty_hasRightDual X := ⟨@HasRightDual.mk _ _ _ X (dual X) (exactPairing X)⟩
  nonempty_hasLeftDual X := ⟨@HasLeftDual.mk _ _ _ X (dual X)
    (@ExactPairing.daggerSwap _ _ _ _ X (dual X) (exactPairing X) _)⟩

/-- **Graded Hilbert spaces form a unitary fusion category**, for every finite group. No hypothesis
is left. -/
instance instIsUnitaryFusionCategory [Finite G] : IsUnitaryFusionCategory (GradedHilb G) where

/-- The trivial group: finite-dimensional Hilbert spaces form a unitary fusion category. -/
example : IsUnitaryFusionCategory (GradedHilb Unit) := inferInstance

/-- An example with two simple objects that are not isomorphic. -/
example : ∃ X Y : GradedHilb (Multiplicative (ZMod 2)),
    Simple X ∧ Simple Y ∧ IsEmpty (X ≅ Y) :=
  ⟨point 1, point (.ofAdd 1), inferInstance, inferInstance,
    not_nonempty_iff.1 fun h ↦ absurd (nonempty_point_iso_iff.1 h) (by decide)⟩

end GradedHilb

end CategoryTheory
