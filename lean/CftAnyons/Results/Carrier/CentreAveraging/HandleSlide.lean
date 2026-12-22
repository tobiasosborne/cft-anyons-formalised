/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CategoryTheory.CenterCarry
public import CftAnyons.Results.Carrier.InducedHalfBraiding

/-!
# The handle slide for the average over the simple objects

Part of the module `centre-averaging`. Let `z` and `q` be objects of the centre and `f` a morphism
between the underlying objects. Create a simple object `T i` with its dual, carry `f` round `T i`
and close the pair. The sum over `i` with the dimensions as weights passes every object `W`
unchanged, so it is a morphism of the centre. The proof decomposes `W ⊗ T i` into simple objects
`T j` and turns the inclusions into morphisms between `T' j ⊗ W` and `T' i`. With the weights these
rotated morphisms are again complete.

## Main results

* `CategoryTheory.dual_representatives`: the duals of representatives of the simple objects are
  representatives of the simple objects.
* `CategoryTheory.sum_rotate_comp_dagger`: completeness of the rotated decompositions.
* `CategoryTheory.Center.carry_sum_slab`: the weighted sum passes every object unchanged.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

/-- Every morphism `A' ⊗ W ⟶ B'` is a rotation. -/
theorem rotate_surjective {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B W : C}
    (A' B' : C) [ExactPairing A A'] [ExactPairing B B'] :
    Function.Surjective (rotate A' B' : (W ⊗ B ⟶ A) → _) := by
  intro w
  refine ⟨𝟙 _ ⊗≫ η_ A A' ▷ (W ⊗ B) ⊗≫ A ◁ (w ▷ B ≫ ε_ B B') ⊗≫ 𝟙 _,
    whiskerRight_comp_evaluation_injective (X := B) ?_⟩
  simp only [rotate_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ A' ◁ η_ A A' ▷ (W ⊗ B) ⊗≫
          ((A' ⊗ A) ◁ (w ▷ B ≫ ε_ B B') ≫ ε_ A A' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A' ◁ η_ A A' ⊗≫ ε_ A A' ▷ A') ▷ (W ⊗ B) ⊗≫ w ▷ B ≫ ε_ B B' := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Dual

/-- The right dual of a simple object is simple. -/
theorem simple_of_exactPairing (X X' : C) [ExactPairing X X'] [Simple X] : Simple X' := by
  obtain ⟨n, T, u, hT, hu, -, hu₁⟩ := exists_orthogonal_decomposition X'
  have scalar (k : X' ⟶ X') : ∃ c : ℂ, k = c • 𝟙 X' := by
    obtain ⟨f, rfl⟩ := transpose_surjective (X := X) (Y := X) X' X' k
    obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id ℂ f
    exact ⟨c, whiskerRight_comp_evaluation_injective (X := X) (by simp [transpose_comp_evaluation])⟩
  have hX : 𝟙 X' ≠ 0 := fun h ↦ id_ne_zero X <| by
    have key : 𝟙 X = (λ_ X).inv ≫ (η_ X X' ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ (𝟙 X' ▷ X ≫ ε_ X X')) ≫
      (ρ_ X).hom := by simp
    rw [key, h]; simp
  obtain ⟨i⟩ : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hX (by rw [← hu₁, Finset.univ_eq_empty, Finset.sum_empty])
  have := hT i
  obtain ⟨c, hc⟩ := scalar ((u i)† ≫ u i)
  have hc₁ : (c - 1) • 𝟙 (T i) = 0 := by
    have : u i ≫ ((u i)† ≫ u i) ≫ (u i)† = 𝟙 _ := by simp [hu i]
    rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, hu i] at this
    rw [sub_smul, one_smul, this, sub_self]
  have hc₂ : c = 1 := sub_eq_zero.1 ((smul_eq_zero.1 hc₁).resolve_right (id_ne_zero _))
  exact Simple.of_iso ⟨(u i)†, u i, by rw [hc, hc₂, one_smul], hu i⟩

variable {n : ℕ} {S S' : Fin n → C} [∀ i, ExactPairing (S i) (S' i)]

/-- The duals of pairwise non-isomorphic representatives of the simple objects are again pairwise
non-isomorphic representatives of the simple objects. -/
theorem dual_representatives (hS : ∀ i, Simple (S i)) (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) :
    (∀ i, Simple (S' i)) ∧ (∀ i j, Nonempty (S' i ≅ S' j) → i = j) ∧
      ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S' i) := by
  refine ⟨fun i ↦ ?_, fun i j ⟨e⟩ ↦ ?_, fun s hs ↦ ?_⟩
  · have := hS i
    exact simple_of_exactPairing (S i) (S' i)
  · exact hinj i j ⟨leftDualIso (Y := S' i) inferInstance (exactPairingCongrRight e)⟩
  · obtain ⟨⟨L⟩⟩ := IsFusionCategory.nonempty_hasLeftDual s
    have : Simple L := by
      let := daggerSwap L s
      exact simple_of_exactPairing s L
    obtain ⟨i, ⟨e⟩⟩ := hall L this
    exact ⟨i, ⟨rightDualIso (X := L) inferInstance (exactPairingCongrLeft e)⟩⟩

end Dual

section Frame

variable {n : ℕ} {S : Fin n → C}

/-- Every object has a frame whose index set is sorted by the representatives. It expands every
morphism from a representative. -/
theorem exists_sorted_frame (hS : ∀ i, Simple (S i))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) (A : C) :
    ∃ (K : Fin n → Type) (_ : ∀ i, Fintype (K i)) (α : ∀ i, K i → (S i ⟶ A)),
      ∑ p : Σ i, K i, (α p.1 p.2)† ≫ α p.1 p.2 = 𝟙 A ∧
      ∀ i (x : S i ⟶ A), ∑ k, (x ≫ (α i k)†) ≫ α i k = x := by
  obtain ⟨m, c, β, -, -, hβ⟩ := exists_frame hS hall A
  let α (i : Fin n) (k : {k // c k = i}) : S i ⟶ A := eqToHom (by rw [k.2]) ≫ β k
  have h : ∑ p : Σ i, {k // c k = i}, (α p.1 p.2)† ≫ α p.1 p.2 = 𝟙 A := by
    rw [← hβ, ← (Equiv.sigmaFiberEquiv c).sum_comp]
    refine Finset.sum_congr rfl fun ⟨i, k, hk⟩ _ ↦ ?_
    subst hk
    simp [α, Equiv.sigmaFiberEquiv]
  refine ⟨fun i ↦ {k // c k = i}, fun i ↦ inferInstance, α, h, fun i x ↦ ?_⟩
  conv_rhs => rw [← Category.comp_id x, ← h, Preadditive.comp_sum, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Category.assoc, eq_zero_of_ne_label hS hinj hj.symm (x ≫ (α j k)†), Limits.zero_comp]
  · simp

end Frame

section Rotation

variable {n : ℕ} {T T' : Fin n → C} [∀ i, ExactPairing (T i) (T' i)] {r : Fin n → ℝ} {W : C}

/-- The adjoint of the rotation of the adjoint, as a linear map. -/
private noncomputable def turn (T T' : Fin n → C) [∀ i, ExactPairing (T i) (T' i)] (W : C)
    (j i : Fin n) : (T j ⟶ W ⊗ T i) →ₗ[ℂ] (T' i ⟶ T' j ⊗ W) where
  toFun x := (rotate (T' j) (T' i) x†)†
  map_add' x y := by simp [rotate_add]
  map_smul' c x := by simp [rotate_smul]

/-- **Completeness of the rotated frames.** Let `α i` be a frame of `W ⊗ T i`, restricted to its
members with source `T j`. The rotations are morphisms between `T' j ⊗ W` and `T' i`. With the
squared norms of the evaluations as weights they are complete. -/
theorem sum_rotate_comp_dagger (hT : ∀ i, Simple (T i)) (hinj : ∀ i j, Nonempty (T i ≅ T j) → i = j)
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ T i)) (hr : ∀ i, 0 < r i)
    (hε : ∀ i, (ε_ (T i) (T' i))† ≫ ε_ (T i) (T' i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C)) (j : Fin n)
    {K : Fin n → Type} [∀ i, Fintype (K i)] (α : ∀ i, K i → (T j ⟶ W ⊗ T i))
    (hα : ∀ i (x : T j ⟶ W ⊗ T i), ∑ k, (x ≫ (α i k)†) ≫ α i k = x) :
    ∑ i, ((r i : ℂ) ^ 2) • ∑ k, rotate (T' j) (T' i) (α i k)† ≫
      (rotate (T' j) (T' i) (α i k)†)† = ((r j : ℂ) ^ 2) • 𝟙 (T' j ⊗ W) := by
  obtain ⟨hT', hinj', hall'⟩ := dual_representatives (S' := T') hT hinj hall
  obtain ⟨m, c, β, -, -, hβ⟩ := exists_frame hT' hall' (T' j ⊗ W)
  refine eq_of_forall_comp_left hβ fun l ↦ ?_
  generalize c l = m, β l = y
  obtain ⟨x, rfl⟩ : ∃ x, turn T T' W j m x = y := by
    obtain ⟨w, hw⟩ := rotate_surjective (A := T j) (B := T m) (T' j) (T' m) y†
    exact ⟨w†, by simp [turn, hw]⟩
  have hj := hT j
  choose s hs using fun k ↦ endomorphism_simple_eq_smul_id ℂ (x ≫ (α m k)†)
  have hrm : (r m : ℂ) ≠ 0 := by exact_mod_cast (hr m).ne'
  have hx : ∑ k, s k • α m k = x := by
    conv_rhs => rw [← hα m x]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hs k]; simp
  simp only [Preadditive.comp_sum, Linear.comp_smul]
  rw [Finset.sum_eq_single m]
  · calc
      _ = ∑ k, ((r j : ℂ) ^ 2 * s k) • turn T T' W j m (α m k) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have := dagger_rotate_comp_rotate (S' := T') hT hr hε x (α m k) (hs k).symm
        rw [← Category.assoc]
        change _ • ((rotate (T' j) (T' m) x†)† ≫ rotate (T' j) (T' m) (α m k)†) ≫
          turn T T' W j m (α m k) = _
        rw [this, Linear.smul_comp, Category.id_comp, smul_smul]
        congr 1
        field_simp
      _ = _ := by
        simp only [mul_smul, ← Finset.smul_sum, ← map_smul, ← map_sum, hx, Category.comp_id]
  · intro i _ hi
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
    rw [← Category.assoc, eq_zero_of_ne_label hT' hinj' hi.symm
      (turn T T' W j m x ≫ rotate (T' j) (T' i) (α i k)†), Limits.zero_comp]
  · simp

end Rotation

namespace Center

variable {n : ℕ} {T T' : Fin n → C} [∀ i, ExactPairing (T i) (T' i)] {r : Fin n → ℝ}
  {z q : Center C}

/-- One member of a frame of `W ⊗ T i`, inserted into the slab for `W ⊗ T i`, turns it into a slab
for `T j` next to `W`. -/
private theorem slab_insert {A A' B B' W : C} [ExactPairing A A'] [ExactPairing B B']
    (f : z.1 ⟶ q.1) (x : A ⟶ W ⊗ B) :
    slab f (((ρ_ W).inv ≫ W ◁ η_ B B' ≫ (α_ _ _ _).inv) ≫ x† ▷ B')
        (x ▷ B' ≫ (α_ _ _ _).hom ≫ W ◁ (η_ B B')† ≫ (ρ_ W).hom) =
      slab f ((λ_ W).inv ≫ η_ A A' ▷ W ≫ (α_ _ _ _).hom)
        (A ◁ (rotate A' B' x† ≫ (rotate A' B' x†)†) ≫ (α_ _ _ _).inv ≫ (η_ A A')† ▷ W ≫
          (λ_ W).hom) := by
  have h : ((ρ_ W).inv ≫ W ◁ η_ B B' ≫ (α_ _ _ _).inv) ≫ x† ▷ B' =
      ((λ_ W).inv ≫ η_ A A' ▷ W ≫ (α_ _ _ _).hom) ≫ A ◁ rotate A' B' x† := by
    calc
      _ = (λ_ W).inv ≫ (𝟙 _ ⊗≫ W ◁ η_ B B' ⊗≫ x† ▷ B') := by monoidal
      _ = _ := by rw [← coevaluation_comp_rotate A' B' x†]; monoidal
  have h' := congrArg DaggerCategory.dagger h
  simp only [DaggerCategory.dagger_comp, DaggerMonoidal.dagger_whiskerLeft,
    DaggerMonoidal.dagger_whiskerRight, DaggerCategory.dagger_dagger,
    DaggerCategory.dagger_associator_inv, DaggerCategory.dagger_associator_hom,
    DaggerCategory.dagger_leftUnitor_inv, DaggerCategory.dagger_rightUnitor_inv,
    Category.assoc] at h'
  rw [h, h', slab_comp_whiskerLeft, whiskerLeft_comp_assoc]

/-- **The handle slide.** The sum over the simple objects of the morphism `f` carried round `T i`,
with the squared norms of the evaluations as weights, passes every object `W` unchanged. -/
theorem carry_sum_slab (hT : ∀ i, Simple (T i)) (hinj : ∀ i j, Nonempty (T i ≅ T j) → i = j)
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ T i)) (hr : ∀ i, 0 < r i)
    (hε : ∀ i, (ε_ (T i) (T' i))† ≫ ε_ (T i) (T' i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C))
    (f : z.1 ⟶ q.1) (W : C) :
    carry W (∑ i, ((r i : ℂ) ^ 2) • (ρ_ _).inv ≫
        slab f (η_ (T i) (T' i)) (η_ (T i) (T' i))† ≫ (ρ_ _).hom) =
      (∑ i, ((r i : ℂ) ^ 2) • (ρ_ _).inv ≫
        slab f (η_ (T i) (T' i)) (η_ (T i) (T' i))† ≫ (ρ_ _).hom) ▷ W := by
  choose K hK α hα hα' using fun i ↦ exists_sorted_frame hT hinj hall (W ⊗ T i)
  let N (j : Fin n) := (λ_ W).inv ≫ η_ (T j) (T' j) ▷ W ≫ (α_ _ _ _).hom
  let E (j : Fin n) := (α_ _ _ _).inv ≫ (η_ (T j) (T' j))† ▷ W ≫ (λ_ W).hom
  calc
    _ = ∑ i, ((r i : ℂ) ^ 2) • ∑ j, ∑ k, slab f (N j) (T j ◁ (rotate (T' j) (T' i) (α i j k)† ≫
          (rotate (T' j) (T' i) (α i j k)†)†) ≫ E j) := by
      simp only [carry_sum, carry_smul]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      rw [carry_slab, slab_eq_sum (hα i), Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ slab_insert f _
    _ = ∑ j, slab f (N j) (T j ◁ (∑ i, ((r i : ℂ) ^ 2) • ∑ k, rotate (T' j) (T' i) (α i j k)† ≫
          (rotate (T' j) (T' i) (α i j k)†)†) ≫ E j) := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      simp only [whiskerLeft_sum, Preadditive.sum_comp, slab_sum_right,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, slab_smul_right]
    _ = ∑ j, ((r j : ℂ) ^ 2) • slab f (N j) (E j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_rotate_comp_dagger hT hinj hall hr hε j (fun i ↦ α i j) fun i ↦ hα' i j]
      simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, slab_smul_right, whiskerLeft_id,
        Category.id_comp]
    _ = _ := by
      simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, slab_whiskerRight, N, E]

end Center

end CategoryTheory
