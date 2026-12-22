/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CategoryTheory.Rotation
public import CftAnyons.Results.Fusion.SphericalTrace
public import CftAnyons.Results.Fusion.StandardDuals

/-!
# Representatives of the simple objects and frames

Part of the module `induced-half-braiding`. Let `S i` be pairwise non-isomorphic simple objects that
represent all simple objects. A frame of an object `A` is a finite family of isometries
`α k : S (c k) ⟶ A` with orthogonal ranges that sum to the identity. The label map `c` is part of
the family, so no index set depends on a label.

## Main results

* `CategoryTheory.exists_standard_representatives`: representatives with standard duals exist.
* `CategoryTheory.exists_frame`: every object has a frame.
* `CategoryTheory.sum_frame_exchange`: a bilinear expression in `S i ⟶ B` and `A ⟶ S i`, summed over
  a frame, does not depend on the frame, and a morphism `A ⟶ B` moves from one slot to the other.
* `CategoryTheory.dagger_rotate_comp_rotate`: the rotations of a frame are orthogonal.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

variable (C) in
/-- A unitary fusion category has finitely many pairwise non-isomorphic simple objects with standard
duals that represent all simple objects. `module: induced-half-braiding.representatives` -/
theorem exists_standard_representatives :
    ∃ (n : ℕ) (S S' : Fin n → C) (p : ∀ i, ExactPairing (S i) (S' i)),
      (∀ i, Simple (S i)) ∧ (∀ i, @IsStandard C _ _ _ (S i) (S' i) (p i)) ∧
      (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧ ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i) := by
  classical
  obtain ⟨m, T, hT, hall⟩ := IsFiniteLinearCategory.exists_simple_representatives (K := ℂ) (C := C)
  -- keep the first representative of every isomorphism class
  let I := {a : Fin m // ∀ b < a, ¬ Nonempty (T b ≅ T a)}
  let ι := (Fintype.equivFin I).symm
  choose S' p hp using fun i ↦ hasStandardDuals C (T (ι i))
  refine ⟨Fintype.card I, fun i ↦ T (ι i), S', p, fun i ↦ hT _, hp, fun i j ⟨h⟩ ↦ ?_,
    fun s hs ↦ ?_⟩
  · refine ι.injective (Subtype.ext ?_)
    rcases lt_trichotomy (ι i).1 (ι j).1 with hij | hij | hij
    · exact absurd ⟨h⟩ ((ι j).2 _ hij)
    · exact hij
    · exact absurd ⟨h.symm⟩ ((ι i).2 _ hij)
  · obtain ⟨a, ha, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin m))
      {a | Nonempty (s ≅ T a)} (hall s hs)
    let a' : I := ⟨a, fun b hb ⟨h⟩ ↦ hmin b (ha.map (· ≪≫ h.symm)) hb⟩
    exact ⟨ι.symm a', by simpa using ha⟩

variable {n : ℕ} {S : Fin n → C}

/-- Every object has a frame: an orthogonal decomposition into the given representatives of the
simple objects. -/
theorem exists_frame (hS : ∀ i, Simple (S i)) (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i))
    (A : C) : ∃ (m : ℕ) (c : Fin m → Fin n) (α : ∀ k, S (c k) ⟶ A),
      (∀ k, α k ≫ (α k)† = 𝟙 _) ∧ (∀ k l, k ≠ l → α k ≫ (α l)† = 0) ∧
      ∑ k, (α k)† ≫ α k = 𝟙 A := by
  obtain ⟨m, T, w, hT, hw, hw', hw₁⟩ := exists_orthogonal_decomposition A
  choose c hc using fun a ↦ hall (T a) (hT a)
  have (a : Fin m) : ∃ y : S (c a) ≅ T a, y.IsUnitary :=
    have := hS (c a)
    have := hT a
    exists_isUnitary_of_simple ((hc a).map Iso.symm)
  choose y hy using this
  refine ⟨m, c, fun a ↦ (y a).hom ≫ w a, fun a ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · simp [reassoc_of% hw a, (hy a).dagger_hom]
  · simp [reassoc_of% hw' a b hab]
  · simp [(hy _).dagger_hom, hw₁]

section Schur

variable (hS : ∀ i, Simple (S i)) (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
include hS hinj

/-- **Schur's lemma** for a morphism between two representatives. -/
theorem eq_zero_of_ne_label {i j : Fin n} (h : i ≠ j) (t : S i ⟶ S j) : t = 0 := by
  have := hS i
  have := hS j
  by_contra ht
  have := isIso_of_hom_simple ht
  exact h (hinj i j ⟨asIso t⟩)

variable {E : Type w} [AddCommGroup E] [Module ℂ E] {A B : C}

/-- A bilinear expression in `S i ⟶ B` and `A ⟶ S i` is balanced over the morphisms between the
representatives. -/
theorem balanced_of_bilinear (Φ : ∀ i, (S i ⟶ B) →ₗ[ℂ] (A ⟶ S i) →ₗ[ℂ] E) {i j : Fin n}
    (t : S i ⟶ S j) (x : S j ⟶ B) (y : A ⟶ S i) : Φ i (t ≫ x) y = Φ j x (y ≫ t) := by
  by_cases h : i = j
  · subst h
    have := hS i
    obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id ℂ t
    simp
  · simp [eq_zero_of_ne_label hS hinj h t]

/-- The exchange rule for two complete families. A morphism `f : A ⟶ B` moves from the first slot of
a bilinear expression to the second. For `f = 𝟙 A` the sum does not depend on the family.
`module: induced-half-braiding` -/
theorem sum_frame_exchange {K L : Type*} [Fintype K] [Fintype L] {c : K → Fin n} {c' : L → Fin n}
    (α : ∀ k, S (c k) ⟶ A) (β : ∀ l, S (c' l) ⟶ B) (hα : ∑ k, (α k)† ≫ α k = 𝟙 A)
    (hβ : ∑ l, (β l)† ≫ β l = 𝟙 B) (f : A ⟶ B)
    (Φ : ∀ i, (S i ⟶ B) →ₗ[ℂ] (A ⟶ S i) →ₗ[ℂ] E) :
    ∑ k, Φ (c k) (α k ≫ f) (α k)† = ∑ l, Φ (c' l) (β l) (f ≫ (β l)†) := by
  calc
    _ = ∑ k, ∑ l, Φ (c k) ((α k ≫ f ≫ (β l)†) ≫ β l) (α k)† := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => rw [← Category.comp_id f, ← hβ]
      simp [Preadditive.comp_sum]
    _ = ∑ l, ∑ k, Φ (c' l) (β l) (((α k)† ≫ α k) ≫ f ≫ (β l)†) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [balanced_of_bilinear hS hinj Φ, Category.assoc]
    _ = _ := by
      simp only [← map_sum, ← Preadditive.sum_comp, hα, Category.id_comp]

end Schur

section Rotation

variable {S' : Fin n → C} [∀ i, ExactPairing (S i) (S' i)] {r : Fin n → ℝ}

/-- For standard pairings of simple objects the evaluation and the coevaluation have the same
positive norm. The square `r i ^ 2` is the dimension of `S i`. -/
theorem exists_evaluation_norm [∀ i, IsStandard (S i) (S' i)] (hS : ∀ i, Simple (S i)) :
    ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧
      (∀ i, (ε_ (S i) (S' i))† ≫ ε_ (S i) (S' i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C)) ∧
      ∀ i, η_ (S i) (S' i) ≫ (η_ (S i) (S' i))† = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C) := by
  have key (i : Fin n) : ∃ s : ℝ, 0 < s ∧
      (ε_ (S i) (S' i))† ≫ ε_ (S i) (S' i) = ((s : ℂ) ^ 2) • 𝟙 (𝟙_ C) := by
    have := hS i
    have h := traceForm_pos (S' i) (𝟙 (S i))
    have h₀ : traceForm (S' i) (𝟙 (S i)) (𝟙 (S i)) ≠ 0 := fun h' ↦ id_ne_zero _ (h.2.1 h')
    obtain ⟨hre, him⟩ := Complex.pos_iff.1 (lt_of_le_of_ne h.1 h₀.symm)
    refine ⟨√(traceForm (S' i) (𝟙 (S i)) (𝟙 (S i))).re, Real.sqrt_pos.2 hre, ?_⟩
    have hd : ((√(traceForm (S' i) (𝟙 (S i)) (𝟙 (S i))).re : ℂ)) ^ 2 =
        traceForm (S' i) (𝟙 (S i)) (𝟙 (S i)) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hre.le]
      exact Complex.ext rfl him
    rw [hd, traceForm, unitScalar_smul_id]
    simp [trace]
  choose r hr hε using key
  refine ⟨r, hr, hε, fun i ↦ ?_⟩
  have h := IsStandard.trace_eq (X' := S' i) (𝟙 (S i))
  simpa [trace, hε i] using h.symm

/-- The rotations of morphisms into tensor products with different representatives are
orthogonal. -/
theorem dagger_rotate_comp_rotate_of_ne (hS : ∀ i, Simple (S i))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j) {W : C} {i j l : Fin n} (h : j ≠ l)
    (x : S i ⟶ W ⊗ S j) (w : S i ⟶ W ⊗ S l) :
    (rotate (S' i) (S' j) x†)† ≫ rotate (S' i) (S' l) w† = 0 := by
  obtain ⟨f, hf⟩ := transpose_surjective (X := S l) (Y := S j) (S' l) (S' j)
    ((rotate (S' i) (S' j) x†)† ≫ rotate (S' i) (S' l) w†)
  rw [← hf, eq_zero_of_ne_label hS hinj h.symm f, ← sub_self (0 : S l ⟶ S j), transpose_sub,
    sub_self]

/-- Rotation multiplies the inner product by a ratio of the squared norms of the evaluations. -/
theorem dagger_rotate_comp_rotate (hS : ∀ i, Simple (S i)) (hr : ∀ i, 0 < r i)
    (hε : ∀ i, (ε_ (S i) (S' i))† ≫ ε_ (S i) (S' i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C))
    {W : C} {i j : Fin n} (x w : S i ⟶ W ⊗ S j) {s : ℂ} (hs : x ≫ w† = s • 𝟙 _) :
    (rotate (S' i) (S' j) x†)† ≫ rotate (S' i) (S' j) w† =
      (s * (r i : ℂ) ^ 2 / (r j : ℂ) ^ 2) • 𝟙 _ := by
  have := hS j
  obtain ⟨f, hf⟩ := transpose_surjective (X := S j) (Y := S j) (S' j) (S' j)
    ((rotate (S' i) (S' j) x†)† ≫ rotate (S' i) (S' j) w†)
  obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id ℂ f
  have hc : transpose (S' j) (S' j) (c • 𝟙 (S j)) = c • 𝟙 _ := by
    refine whiskerRight_comp_evaluation_injective (X := S j) ?_
    simp [transpose_comp_evaluation]
  rw [hc] at hf
  have h : (c * (r j : ℂ) ^ 2) • 𝟙 (𝟙_ C) = (s * (r i : ℂ) ^ 2) • 𝟙 (𝟙_ C) := by
    calc
      _ = (ε_ (S j) (S' j))† ≫ (c • 𝟙 (S' j)) ▷ S j ≫ ε_ (S j) (S' j) := by simp [hε, smul_smul]
      _ = (rotate (S' i) (S' j) x† ▷ S j ≫ ε_ _ _)† ≫ rotate (S' i) (S' j) w† ▷ S j ≫ ε_ _ _ := by
        rw [hf]; simp
      _ = (ε_ (S i) (S' i))† ≫ S' i ◁ (x ≫ w†) ≫ ε_ (S i) (S' i) := by
        rw [rotate_comp_evaluation, rotate_comp_evaluation]; simp
      _ = _ := by rw [hs]; simp [hε, smul_smul]
  have hrj : (r j : ℂ) ≠ 0 := by exact_mod_cast (hr j).ne'
  have h' : c * (r j : ℂ) ^ 2 = s * (r i : ℂ) ^ 2 := by
    simpa using congrArg unitScalar h
  rw [← hf, eq_div_iff (pow_ne_zero 2 hrj) |>.2 h']

end Rotation

end CategoryTheory
