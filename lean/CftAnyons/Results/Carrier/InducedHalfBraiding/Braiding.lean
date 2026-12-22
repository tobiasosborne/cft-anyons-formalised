/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitaryCentre
public import CftAnyons.ForMathlib.CategoryTheory.HalfBraidingOfSplit
public import CftAnyons.Results.Carrier.InducedHalfBraiding.Frames

/-!
# The unitary half-braiding on the sum of `S i ⊗ X ⊗ S' i`

Part of the module `induced-half-braiding`. Let `Y` be the orthogonal direct sum of the objects
`S i ⊗ (X ⊗ S' i)` over the simple objects. For a frame `α k : S (c k) ⟶ W ⊗ S j` the block of the
half-braiding from the summand `c k` to the summand `j` is `α k ⊗ 𝟙 X ⊗ (rotation of (α k)†)`, times
a ratio of norms. The exchange rule for frames gives naturality, independence of the frame and
multiplicativity. The orthogonality of the rotations gives `β† ≫ β = 𝟙`.

## Main results

* `CategoryTheory.Center.exists_unitary_sum`: the object of the unitary centre, with the formula for
  its half-braiding in terms of any frame.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

section Sandwich

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' B B' D D' U V W : C}

/-- The morphism `x ⊗ 𝟙 X ⊗ v` with the parentheses that the half-braiding needs. -/
private def sandwich (X : C) (x : A ⟶ V ⊗ B) (v : A' ⊗ W ⟶ B') :
    (A ⊗ (X ⊗ A')) ⊗ W ⟶ V ⊗ (B ⊗ (X ⊗ B')) :=
  (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).hom ≫ (x ⊗ₘ X ◁ v) ≫ (α_ _ _ _).hom

private theorem sandwich_comp_whiskerRight (X : C) (x : A ⟶ V ⊗ B) (v : A' ⊗ W ⟶ B') (f : V ⟶ U) :
    sandwich X x v ≫ f ▷ (B ⊗ (X ⊗ B')) = sandwich X (x ≫ f ▷ B) v := by
  simp only [sandwich, Category.assoc, ← associator_naturality_left]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

private theorem whiskerLeft_comp_sandwich (X : C) (x : A ⟶ V ⊗ B) (v : A' ⊗ W ⟶ B') (f : U ⟶ W) :
    (A ⊗ (X ⊗ A')) ◁ f ≫ sandwich X x v = sandwich X x (A' ◁ f ≫ v) := by
  simp only [sandwich, tensorHom_def']
  monoidal

private theorem sandwich_comp_sandwich (X : C) (x : A ⟶ U ⊗ B) (v : A' ⊗ U ⟶ B') (y : B ⟶ V ⊗ D)
    (w : B' ⊗ V ⟶ D') :
    (α_ _ _ _).inv ≫ sandwich X x v ▷ V ≫ (α_ _ _ _).hom ≫ U ◁ sandwich X y w ≫ (α_ _ _ _).inv =
      sandwich X (x ≫ U ◁ y ≫ (α_ _ _ _).inv) ((α_ _ _ _).inv ≫ v ▷ V ≫ w) := by
  calc
    _ = 𝟙 _ ⊗≫ x ▷ (X ⊗ (A' ⊗ U) ⊗ V) ⊗≫ ((U ⊗ B) ◁ (X ◁ v ▷ V) ≫ (U ◁ y) ▷ (X ⊗ B' ⊗ V)) ⊗≫
          ((U ⊗ V) ⊗ D ⊗ X) ◁ w ⊗≫ 𝟙 _ := by
      simp only [sandwich, tensorHom_def]; monoidal
    _ = _ := by
      rw [whisker_exchange]; simp only [sandwich, tensorHom_def]; monoidal

private theorem dagger_sandwich_comp_sandwich [DaggerCategory C] [DaggerMonoidal C] (X : C)
    (x : A ⟶ V ⊗ B) (v : A' ⊗ W ⟶ B') (y : A ⟶ U ⊗ D) (w : A' ⊗ W ⟶ D') :
    (sandwich X x v)† ≫ sandwich X y w =
      (α_ _ _ _).inv ≫ ((x† ≫ y) ⊗ₘ X ◁ (v† ≫ w)) ≫ (α_ _ _ _).hom := by
  simp [sandwich, ← whiskerLeft_comp_assoc]

end Sandwich

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {n : ℕ} {S S' : Fin n → C} [∀ i, ExactPairing (S i) (S' i)]

section Piece

variable {X Y : C} (r : Fin n → ℝ) (u : ∀ i, S i ⊗ (X ⊗ S' i) ⟶ Y) {U V W : C}

/-- The contribution of `x : S i ⟶ V ⊗ S j` and `y : W ⊗ S j ⟶ S i` to the block of the
half-braiding into the summand `j`, as a bilinear map. -/
private noncomputable def piece (V W : C) (j i : Fin n) :
    (S i ⟶ V ⊗ S j) →ₗ[ℂ] (W ⊗ S j ⟶ S i) →ₗ[ℂ] (Y ⊗ W ⟶ V ⊗ (S j ⊗ (X ⊗ S' j))) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ((r j : ℂ) / r i) •
      (u i)† ▷ W ≫ sandwich X x (rotate (S' i) (S' j) y))
    (fun x x' y ↦ by simp [sandwich, MonoidalPreadditive.add_tensor])
    (fun c x y ↦ by simp [sandwich, tensorHom_def, smul_comm c])
    (fun x y y' ↦ by simp [sandwich, rotate_add, MonoidalPreadditive.tensor_add])
    (fun c x y ↦ by simp [sandwich, tensorHom_def, rotate_smul, smul_comm c])

private theorem piece_apply {j i : Fin n} (x : S i ⟶ V ⊗ S j) (y : W ⊗ S j ⟶ S i) :
    piece r u V W j i x y =
      ((r j : ℂ) / r i) • (u i)† ▷ W ≫ sandwich X x (rotate (S' i) (S' j) y) := rfl

private theorem piece_comp_whiskerRight {j i : Fin n} (x : S i ⟶ V ⊗ S j) (y : W ⊗ S j ⟶ S i)
    (f : V ⟶ U) : piece r u V W j i x y ≫ f ▷ _ = piece r u U W j i (x ≫ f ▷ _) y := by
  simp only [piece_apply, Linear.smul_comp, Category.assoc, sandwich_comp_whiskerRight]

private theorem whiskerLeft_comp_piece {j i : Fin n} (x : S i ⟶ V ⊗ S j) (y : W ⊗ S j ⟶ S i)
    (f : U ⟶ W) : Y ◁ f ≫ piece r u V W j i x y = piece r u V U j i x (f ▷ _ ≫ y) := by
  simp only [piece_apply, Linear.comp_smul, rotate_whiskerRight_comp, ← whiskerLeft_comp_sandwich,
    whisker_exchange_assoc]

variable {r u}

private theorem piece_comp_piece (hr : ∀ i, 0 < r i) (hu : ∀ i, u i ≫ (u i)† = 𝟙 _) {k j i : Fin n}
    (x : S i ⟶ U ⊗ S j) (y : U ⊗ S j ⟶ S i) (x' : S j ⟶ V ⊗ S k) (y' : V ⊗ S k ⟶ S j) :
    (α_ _ _ _).inv ≫ (piece r u U U j i x y ≫ U ◁ u j) ▷ V ≫ (α_ _ _ _).hom ≫
        U ◁ piece r u V V k j x' y' ≫ (α_ _ _ _).inv =
      piece r u (U ⊗ V) (U ⊗ V) k i (x ≫ U ◁ x' ≫ (α_ _ _ _).inv)
        ((α_ _ _ _).hom ≫ U ◁ y' ≫ y) := by
  have h : ((r k : ℂ) / r j) * ((r j : ℂ) / r i) = (r k : ℂ) / r i := by
    have : (r j : ℂ) ≠ 0 := by exact_mod_cast (hr j).ne'
    field_simp
  have h' : (U ◁ u j) ▷ V ≫ (α_ _ _ _).hom ≫ U ◁ (u j)† ▷ V = (α_ _ _ _).hom := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, ← comp_whiskerRight, hu]
    simp
  rw [piece_apply, piece_apply, piece_apply, rotate_whiskerLeft_comp (S' i) (S' j) (S' k),
    ← sandwich_comp_sandwich, ← h]
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, smul_smul, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    reassoc_of% h', associator_inv_naturality_left_assoc]

private theorem whiskerRight_comp_piece (hu : ∀ i, u i ≫ (u i)† = 𝟙 _) {j i : Fin n}
    (x : S i ⟶ V ⊗ S j) (y : W ⊗ S j ⟶ S i) :
    ((u i)† ≫ u i) ▷ W ≫ piece r u V W j i x y = piece r u V W j i x y := by
  rw [piece_apply, Linear.comp_smul, ← comp_whiskerRight_assoc, Category.assoc, hu,
    Category.comp_id]

private theorem dagger_piece_comp_piece_of_ne (hu' : ∀ i j, i ≠ j → u i ≫ (u j)† = 0)
    {i i' j l : Fin n} (h : i ≠ i') (x : S i ⟶ V ⊗ S j) (y : W ⊗ S j ⟶ S i)
    (x' : S i' ⟶ V ⊗ S l) (y' : W ⊗ S l ⟶ S i') :
    (piece r u V W j i x y)† ≫ piece r u V W l i' x' y' = 0 := by
  have : u i ▷ W ≫ (u i')† ▷ W = 0 := by
    rw [← comp_whiskerRight, hu' i i' h, MonoidalPreadditive.zero_whiskerRight]
  simp [piece_apply, reassoc_of% this]

private theorem dagger_piece_comp_piece (hu : ∀ i, u i ≫ (u i)† = 𝟙 _)
    {i j l : Fin n} (x : S i ⟶ V ⊗ S j) (y : W ⊗ S j ⟶ S i)
    (x' : S i ⟶ V ⊗ S l) (y' : W ⊗ S l ⟶ S i) :
    (piece r u V W j i x y)† ≫ piece r u V W l i x' y' =
      ((r l : ℂ) / r i * (r j / r i)) • (α_ _ _ _).inv ≫ ((x† ≫ x') ⊗ₘ
        X ◁ ((rotate (S' i) (S' j) y)† ≫ rotate (S' i) (S' l) y')) ≫ (α_ _ _ _).hom := by
  have : u i ▷ W ≫ (u i)† ▷ W = 𝟙 _ := by rw [← comp_whiskerRight, hu i, id_whiskerRight]
  simp [piece_apply, reassoc_of% this, dagger_sandwich_comp_sandwich, smul_smul]

private theorem dagger_piece_comp_piece_eq_zero (hS : ∀ i, Simple (S i)) (hr : ∀ i, 0 < r i)
    (hε : ∀ i, (ε_ (S i) (S' i))† ≫ ε_ (S i) (S' i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C))
    (hu : ∀ i, u i ≫ (u i)† = 𝟙 _) (hu' : ∀ i j, i ≠ j → u i ≫ (u j)† = 0)
    {i i' j : Fin n} (x : S i ⟶ W ⊗ S j) (x' : S i' ⟶ W ⊗ S j) (h : x ≫ x'† = 0) :
    (piece r u W W j i x x†)† ≫ piece r u W W j i' x' x'† = 0 := by
  by_cases hi : i = i'
  · subst hi
    rw [dagger_piece_comp_piece hu, dagger_rotate_comp_rotate hS hr hε x x' (s := 0) (by simp [h])]
    simp
  · exact dagger_piece_comp_piece_of_ne hu' hi _ _ _ _

private theorem dagger_piece_comp_piece_self (hS : ∀ i, Simple (S i)) (hr : ∀ i, 0 < r i)
    (hε : ∀ i, (ε_ (S i) (S' i))† ≫ ε_ (S i) (S' i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C))
    (hu : ∀ i, u i ≫ (u i)† = 𝟙 _) {i j : Fin n} (x : S i ⟶ W ⊗ S j) (h : x ≫ x† = 𝟙 _) :
    (piece r u W W j i x x†)† ≫ piece r u W W j i x x† =
      (α_ _ _ _).inv ≫ (x† ≫ x) ▷ _ ≫ (α_ _ _ _).hom := by
  have h' : (r j : ℂ) / r i * (r j / r i) * (1 * (r i : ℂ) ^ 2 / (r j : ℂ) ^ 2) = 1 := by
    have hi : (r i : ℂ) ≠ 0 := by exact_mod_cast (hr i).ne'
    have hj : (r j : ℂ) ≠ 0 := by exact_mod_cast (hr j).ne'
    field_simp
  rw [dagger_piece_comp_piece hu, dagger_rotate_comp_rotate hS hr hε x x (s := 1) (by simp [h])]
  simp only [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, tensorHom_def, Linear.comp_smul,
    Linear.smul_comp, smul_smul, h', one_smul, Category.comp_id]

private theorem dagger_piece_comp_piece_eq_zero_of_ne (hS : ∀ i, Simple (S i))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hu : ∀ i, u i ≫ (u i)† = 𝟙 _) (hu' : ∀ i j, i ≠ j → u i ≫ (u j)† = 0)
    {i i' j l : Fin n} (h : j ≠ l) (x : S i ⟶ W ⊗ S j) (x' : S i' ⟶ W ⊗ S l) :
    (piece r u W W j i x x†)† ≫ piece r u W W l i' x' x'† = 0 := by
  by_cases hi : i = i'
  · subst hi
    rw [dagger_piece_comp_piece hu, dagger_rotate_comp_rotate_of_ne hS hinj h]
    simp
  · exact dagger_piece_comp_piece_of_ne hu' hi _ _ _ _

end Piece

/-- The orthogonal direct sum of the objects `S i ⊗ (X ⊗ S' i)` has a unitary half-braiding. Its
block from the summand `c k` to the summand `j` is `α k ⊗ 𝟙 X ⊗ (rotation of (α k)†)`, up to a ratio
of norms, for any complete family `α k : S (c k) ⟶ W ⊗ S j`. `module: induced-half-braiding` -/
theorem Center.exists_unitary_sum (hS : ∀ i, Simple (S i))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hε : ∀ i, (ε_ (S i) (S' i))† ≫ ε_ (S i) (S' i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C)) (X : C) :
    ∃ (D : (Center.isUnitary C).FullSubcategory) (u : ∀ i, S i ⊗ (X ⊗ S' i) ⟶ D.obj.1),
      (∀ i, u i ≫ (u i)† = 𝟙 _) ∧ (∀ i j, i ≠ j → u i ≫ (u j)† = 0) ∧
      ∑ i, (u i)† ≫ u i = 𝟙 D.obj.1 ∧
      ∀ (W : C) (j : Fin n) {K : Type} [Fintype K] (c : K → Fin n)
        (α : ∀ k, S (c k) ⟶ W ⊗ S j), ∑ k, (α k)† ≫ α k = 𝟙 _ →
        (D.obj.2.β W).hom ≫ W ◁ (u j)† =
          ∑ k, ((r j : ℂ) / r (c k)) • (u (c k))† ▷ W ≫ (α_ _ _ _).hom ≫
            S (c k) ◁ (α_ _ _ _).hom ≫ (α k ⊗ₘ X ◁ rotate (S' (c k)) (S' j) (α k)†) ≫
              (α_ _ _ _).hom := by
  obtain ⟨Y, u, hu, hu', hu₁⟩ := exists_orthogonal_biproduct n fun i ↦ S i ⊗ (X ⊗ S' i)
  choose m c α hα hα' hα₁ using exists_frame hS hall
  -- the part of the half-braiding with values in the summand `j`
  let T (W : C) (j : Fin n) : Y ⊗ W ⟶ W ⊗ (S j ⊗ (X ⊗ S' j)) :=
    ∑ k, piece r u W W j (c (W ⊗ S j) k) (α _ k) (α _ k)†
  have T_eq (W : C) (j : Fin n) {K : Type} [Fintype K] (c' : K → Fin n)
      (β : ∀ k, S (c' k) ⟶ W ⊗ S j) (hβ : ∑ k, (β k)† ≫ β k = 𝟙 _) :
      T W j = ∑ k, piece r u W W j (c' k) (β k) (β k)† := by
    simpa using sum_frame_exchange hS hinj (α _) β (hα₁ _) hβ (𝟙 _) (piece r u W W j)
  have T_natural {W V : C} (f : W ⟶ V) (j : Fin n) : Y ◁ f ≫ T V j = T W j ≫ f ▷ _ := by
    simp only [T, Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_comp_piece,
      piece_comp_whiskerRight]
    exact (sum_frame_exchange hS hinj (α _) (α _) (hα₁ _) (hα₁ _) (f ▷ S j) (piece r u V W j)).symm
  let e (W : C) : Y ⊗ W ⟶ W ⊗ Y := ∑ j, T W j ≫ W ◁ u j
  have e_comp (W : C) (j : Fin n) : e W ≫ W ◁ (u j)† = T W j := by
    simp only [e, Preadditive.sum_comp, Category.assoc, ← whiskerLeft_comp]
    rw [Finset.sum_eq_single j]
    · rw [hu, whiskerLeft_id, Category.comp_id]
    · intro i _ hi
      rw [hu' i j hi, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
    · simp
  have ext_sum {Z W : C} {f g : Z ⟶ W ⊗ Y} (h : ∀ j, f ≫ W ◁ (u j)† = g ≫ W ◁ (u j)†) : f = g := by
    have h₁ : ∑ j, W ◁ (u j)† ≫ W ◁ u j = 𝟙 (W ⊗ Y) := by
      simp only [← whiskerLeft_comp, ← whiskerLeft_sum, hu₁, whiskerLeft_id]
    rw [← Category.comp_id f, ← Category.comp_id g, ← h₁, Preadditive.comp_sum,
      Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [reassoc_of% h j]
  have e_natural {W V : C} (f : W ⟶ V) : Y ◁ f ≫ e V = e W ≫ f ▷ Y := by
    refine ext_sum fun j ↦ ?_
    rw [Category.assoc, Category.assoc, e_comp, ← whisker_exchange, reassoc_of% e_comp, T_natural]
  have e_monoidal (U V : C) : e (U ⊗ V) = (α_ Y U V).inv ≫ e U ▷ V ≫ (α_ U Y V).hom ≫
      U ◁ e V ≫ (α_ U V Y).inv := by
    refine ext_sum fun k ↦ ?_
    -- the composites of the frames of `V ⊗ S k` and of all `U ⊗ S j` are complete
    let γ (p : Σ b : Fin (m (V ⊗ S k)), Fin (m (U ⊗ S (c _ b)))) :
        S (c _ p.2) ⟶ (U ⊗ V) ⊗ S k := α _ p.2 ≫ U ◁ α _ p.1 ≫ (α_ _ _ _).inv
    have hγ : ∑ p, (γ p)† ≫ γ p = 𝟙 _ := by
      have (b : Fin (m (V ⊗ S k))) : ∑ a, (γ ⟨b, a⟩)† ≫ γ ⟨b, a⟩ =
          (α_ _ _ _).hom ≫ U ◁ ((α _ b)† ≫ α _ b) ≫ (α_ _ _ _).inv := by
        have h := congrArg (fun f ↦ (α_ _ _ _).hom ≫ U ◁ (α _ b)† ≫ f ≫ U ◁ α _ b ≫
          (α_ _ _ _).inv) (hα₁ (U ⊗ S (c _ b)))
        simpa [γ, Preadditive.comp_sum, Preadditive.sum_comp] using h
      rw [Fintype.sum_sigma]
      simp only [this, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum, hα₁]
      simp
    calc
      _ = ∑ b, ∑ a, piece r u (U ⊗ V) (U ⊗ V) k (c _ a) (γ ⟨b, a⟩) (γ ⟨b, a⟩)† := by
        rw [e_comp, T_eq _ k _ γ hγ, Fintype.sum_sigma]
      _ = ∑ b, (α_ _ _ _).inv ≫ (T U (c _ b) ≫ U ◁ u (c _ b)) ▷ V ≫ (α_ _ _ _).hom ≫
            U ◁ piece r u V V k (c _ b) (α _ b) (α _ b)† ≫ (α_ _ _ _).inv := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [T, Preadditive.sum_comp, Preadditive.comp_sum, sum_whiskerRight,
          piece_comp_piece hr hu]
        simp [γ]
      _ = ∑ b, (α_ _ _ _).inv ≫ e U ▷ V ≫ (α_ _ _ _).hom ≫
            U ◁ piece r u V V k (c _ b) (α _ b) (α _ b)† ≫ (α_ _ _ _).inv := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← e_comp, Category.assoc, ← whiskerLeft_comp, comp_whiskerRight_assoc,
          associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, whiskerRight_comp_piece hu]
      _ = _ := by
        simp only [Category.assoc, ← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
          e_comp]
        simp only [T, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  have T_isometry (W : C) (j : Fin n) : (T W j)† ≫ T W j = 𝟙 _ := by
    simp only [T, DaggerCategory.dagger_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    have (k : Fin (m (W ⊗ S j))) : ∑ l, (piece r u W W j _ (α _ k) (α _ k)†)† ≫
        piece r u W W j _ (α _ l) (α _ l)† =
          (α_ _ _ _).inv ≫ ((α _ k)† ≫ α _ k) ▷ _ ≫ (α_ _ _ _).hom := by
      rw [Finset.sum_eq_single k, dagger_piece_comp_piece_self hS hr hε hu _ (hα _ k)]
      · intro l _ hl
        exact dagger_piece_comp_piece_eq_zero hS hr hε hu hu' _ _ (hα' _ k l hl.symm)
      · simp
    rw [Finset.sum_comm]
    simp only [this, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight, hα₁]
    simp
  have T_orthogonal (W : C) {j l : Fin n} (h : j ≠ l) : (T W j)† ≫ T W l = 0 := by
    simp only [T, DaggerCategory.dagger_sum, Preadditive.sum_comp, Preadditive.comp_sum,
      dagger_piece_comp_piece_eq_zero_of_ne hS hinj hu hu' h, Finset.sum_const_zero]
  have e_isometry (W : C) : (e W)† ≫ e W = 𝟙 (W ⊗ Y) := by
    refine ext_sum fun j ↦ ?_
    rw [Category.assoc, e_comp]
    simp only [e, DaggerCategory.dagger_sum, DaggerCategory.dagger_comp, Preadditive.sum_comp,
      Category.assoc]
    rw [Finset.sum_eq_single j]
    · simp [T_isometry]
    · intro l _ hl
      rw [T_orthogonal W hl, Limits.comp_zero]
    · simp
  have (W : C) : Nonempty (HasLeftDual W) := IsFusionCategory.nonempty_hasLeftDual W
  obtain ⟨b, hb, hb'⟩ := HalfBraiding.exists_of_comp_eq_id e e_natural e_monoidal _ e_isometry
  refine ⟨⟨⟨Y, b⟩, fun W ↦ ?_⟩, u, hu, hu', hu₁, fun W j K _ c' β hβ ↦ ?_⟩
  · rw [Iso.IsUnitary, hb, hb']
  · rw [hb, e_comp, T_eq W j c' β hβ]
    rfl

end CategoryTheory
