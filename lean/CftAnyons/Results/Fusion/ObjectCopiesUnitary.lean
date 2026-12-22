/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Results.Fusion.OrthogonalDecomposition
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Orthonormal copies of objects have a complement and extend to a unitary

Module `object-copies-unitary`. Let `v i : A i ⟶ X` be a finite family of orthonormal copies of
objects of a unitary fusion category. The kernel of `∑ i, (v i)† ≫ v i` becomes an isometry by a
polar decomposition and is a complement. The complements of two families of copies of the same
objects have the same multiplicities, so a unitary between them exists, and with it a unitary of `X`
that carries one family to the other.

## Main results

* `CategoryTheory.IsObjectCopies.exists_complement`: the orthogonal complement of the copies.
* `CategoryTheory.IsObjectCopies.exists_isUnitary`: the unitary that carries `v` to `w`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits
open scoped DaggerCategory

section Copies

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] {ι : Type*} [Fintype ι]
  {A : ι → C} {X Y : C} {v : ∀ i, A i ⟶ X} {w : ∀ i, A i ⟶ Y}

/-- The sum of `(v i)† ≫ g i` takes the value `g j` on the copy `v j`. -/
private theorem IsObjectCopies.comp_sum (hv : IsObjectCopies v) (g : ∀ i, A i ⟶ Y) (j : ι) :
    v j ≫ ∑ i, (v i)† ≫ g i = g j := by
  classical
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← Category.assoc, hv.1, Category.id_comp]
  · intro i _ hij
    rw [← Category.assoc, hv.2 j i hij.symm, zero_comp]
  · simp

/-- Two complete families of copies of the same objects differ by a unitary. -/
private theorem IsObjectCopies.exists_isUnitary_of_sum_eq [DaggerPreadditive C]
    (hv : IsObjectCopies v) (hw : IsObjectCopies w) (hv₁ : ∑ i, (v i)† ≫ v i = 𝟙 X)
    (hw₁ : ∑ i, (w i)† ≫ w i = 𝟙 Y) : ∃ U : X ≅ Y, U.IsUnitary ∧ ∀ i, v i ≫ U.hom = w i := by
  refine ⟨⟨∑ i, (v i)† ≫ w i, ∑ i, (w i)† ≫ v i, ?_, ?_⟩, ?_, hv.comp_sum w⟩
  · simp only [Preadditive.sum_comp, Category.assoc, hw.comp_sum, hv₁]
  · simp only [Preadditive.sum_comp, Category.assoc, hv.comp_sum, hw₁]
  · simp [Iso.IsUnitary]

end Copies

/-- A finite family of orthonormal copies of objects has an orthogonal complement.
`module: object-copies-unitary.complement` -/
theorem IsObjectCopies.exists_complement {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {ι : Type*}
    [Fintype ι] {A : ι → C} {X : C} (v : ∀ i, A i ⟶ X) (hv : IsObjectCopies v) :
    ∃ (D : C) (d : D ⟶ X), d ≫ d† = 𝟙 D ∧ (∀ i, v i ≫ d† = 0) ∧
      ∑ i, (v i)† ≫ v i + d† ≫ d = 𝟙 X := by
  set Q : X ⟶ X := ∑ i, (v i)† ≫ v i with Q_def
  have hQ : Q† = Q := by simp [Q_def]
  have hvQ (j : ι) : v j ≫ Q = v j := hv.comp_sum v j
  have hQQ : Q ≫ Q = Q := by
    conv_lhs => enter [1]; rw [Q_def]
    simp only [Preadditive.sum_comp, Category.assoc, hvQ]
    rfl
  obtain ⟨h, hd⟩ := exists_iso_comp_isometry (kernel.ι Q) fun x hx ↦
    zero_of_comp_mono (kernel.ι Q) hx
  set d := h.hom ≫ kernel.ι Q with d_def
  have hdQ : d ≫ Q = 0 := by rw [d_def, Category.assoc, kernel.condition, comp_zero]
  have hQd : Q ≫ d† = 0 := by simpa [hQ] using congrArg DaggerCategory.dagger hdQ
  have hfac : (kernel.lift Q (𝟙 X - Q) (by simp [Preadditive.sub_comp, hQQ]) ≫ h.inv) ≫ d =
      𝟙 X - Q := by simp [d_def]
  refine ⟨kernel Q, d, hd, fun i ↦ ?_, ?_⟩
  · rw [← hvQ i, Category.assoc, hQd, comp_zero]
  · have key : (𝟙 X - Q) ≫ d† ≫ d = 𝟙 X - Q := by
      rw [← hfac, Category.assoc, reassoc_of% hd]
    rw [Preadditive.sub_comp, Category.id_comp, reassoc_of% hQd, zero_comp, sub_zero] at key
    rw [key, add_sub_cancel]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The dimension of `S ⟶ X` is the sum over the copies and the complement. -/
private theorem IsObjectCopies.finrank_hom {ι : Type*} [Fintype ι] {A : ι → C} {X D : C}
    {v : ∀ i, A i ⟶ X} (hv : IsObjectCopies v) {d : D ⟶ X} (hd : d ≫ d† = 𝟙 D)
    (hvd : ∀ i, v i ≫ d† = 0) (h₁ : ∑ i, (v i)† ≫ v i + d† ≫ d = 𝟙 X) (S : C) :
    Module.finrank ℂ (S ⟶ X) =
      ∑ i, Module.finrank ℂ (S ⟶ A i) + Module.finrank ℂ (S ⟶ D) := by
  classical
  have hdv (i : ι) : d ≫ (v i)† = 0 := by
    simpa using congrArg DaggerCategory.dagger (hvd i)
  let e : (S ⟶ X) ≃ₗ[ℂ] (∀ i, S ⟶ A i) × (S ⟶ D) :=
    { toFun := fun g ↦ (fun i ↦ g ≫ (v i)†, g ≫ d†)
      map_add' := fun f g ↦ by ext <;> simp
      map_smul' := fun c g ↦ by ext <;> simp
      invFun := fun p ↦ ∑ i, p.1 i ≫ v i + p.2 ≫ d
      left_inv := fun g ↦ by
        simpa [Preadditive.comp_sum] using g ≫= h₁
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun j ↦ ?_) ?_
        · change (∑ i, p.1 i ≫ v i + p.2 ≫ d) ≫ (v j)† = p.1 j
          rw [Preadditive.add_comp, Category.assoc, hdv, comp_zero, add_zero,
            Preadditive.sum_comp, Finset.sum_eq_single j]
          · rw [Category.assoc, hv.1, Category.comp_id]
          · intro i _ hij
            rw [Category.assoc, hv.2 i j hij, comp_zero]
          · simp
        · change (∑ i, p.1 i ≫ v i + p.2 ≫ d) ≫ d† = p.2
          simp [Preadditive.sum_comp, hvd, hd] }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype]

/-- Objects with the same multiplicity of every simple object are unitarily isomorphic. -/
private theorem exists_isUnitary_of_finrank_hom_eq {D E : C}
    (h : ∀ S : C, Module.finrank ℂ (S ⟶ D) = Module.finrank ℂ (S ⟶ E)) :
    ∃ u : D ≅ E, u.IsUnitary := by
  classical
  obtain ⟨n, S, s, hS, hs, hs', hs₁⟩ := exists_orthogonal_decomposition D
  obtain ⟨m, T, t, hT, ht, ht', ht₁⟩ := exists_orthogonal_decomposition E
  have count {k : ℕ} {R : Fin k → C} (hR : ∀ i, Simple (R i)) {Y : C} {r : ∀ i, R i ⟶ Y}
      (hr : IsObjectCopies r) (hr₁ : ∑ i, (r i)† ≫ r i = 𝟙 Y) (P : C) (hP : Simple P) :
      Module.finrank ℂ (P ⟶ Y) = Fintype.card {i // Nonempty (P ≅ R i)} := by
    have := hasZeroObject_of_hasFiniteBiproducts C
    open ZeroObject in
    rw [hr.finrank_hom (d := (0 : (0 : C) ⟶ Y)) ((isZero_zero C).eq_of_src _ _) (by simp)
      (by simpa using hr₁) P, Fintype.card_subtype, Finset.card_filter]
    have h0 : Module.finrank ℂ (P ⟶ (0 : C)) = 0 := by
      have : Subsingleton (P ⟶ (0 : C)) := ⟨(isZero_zero C).eq_of_tgt⟩
      exact Module.finrank_zero_of_subsingleton
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hR i
    split_ifs with hi
    · exact (finrank_hom_simple_simple_eq_one_iff ℂ P (R i)).2 hi
    · exact (finrank_hom_simple_simple_eq_zero_iff ℂ P (R i)).2 (not_nonempty_iff.1 hi)
  have fibre (c : Quotient (isIsomorphicSetoid C)) :
      Nonempty ({a // (⟦S a⟧ : Quotient (isIsomorphicSetoid C)) = c} ≃
        {b // (⟦T b⟧ : Quotient (isIsomorphicSetoid C)) = c}) := by
    induction c using Quotient.inductionOn with | h P => ?_
    have hP {R : C} : (⟦R⟧ : Quotient (isIsomorphicSetoid C)) = ⟦P⟧ ↔ Nonempty (P ≅ R) :=
      Quotient.eq.trans ⟨fun ⟨i⟩ ↦ ⟨i.symm⟩, fun ⟨i⟩ ↦ ⟨i.symm⟩⟩
    simp only [hP]
    by_cases hP' : Simple P
    · rw [← Fintype.card_eq, ← count hS ⟨hs, hs'⟩ hs₁ P hP', ← count hT ⟨ht, ht'⟩ ht₁ P hP', h]
    · have hempty {k : ℕ} {R : Fin k → C} (hR : ∀ i, Simple (R i)) :
          IsEmpty {i // Nonempty (P ≅ R i)} :=
        ⟨fun ⟨i, ⟨j⟩⟩ ↦ hP' (have := hR i; Simple.of_iso j)⟩
      have := hempty hS
      have := hempty hT
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  let σ : Fin n ≃ Fin m := Equiv.ofFiberEquiv fun c ↦ (fibre c).some
  have hσ (a : Fin n) : Nonempty (S a ≅ T (σ a)) :=
    Quotient.exact (Equiv.ofFiberEquiv_map (fun c ↦ (fibre c).some) a).symm
  choose e he using fun a ↦ exists_isUnitary_of_iso (hσ a).some
  have he₁ (a) : (e a).hom ≫ (e a).hom† = 𝟙 _ := by rw [(he a).dagger_hom, Iso.hom_inv_id]
  have he₂ (a) : (e a).hom† ≫ (e a).hom = 𝟙 _ := by rw [(he a).dagger_hom, Iso.inv_hom_id]
  obtain ⟨u, hu, -⟩ := IsObjectCopies.exists_isUnitary_of_sum_eq (v := s)
    (w := fun a ↦ (e a).hom ≫ t (σ a)) ⟨hs, hs'⟩
    ⟨fun a ↦ by simp [reassoc_of% (ht (σ a)), he₁],
      fun a b hab ↦ by simp [reassoc_of% (ht' _ _ (σ.injective.ne hab))]⟩ hs₁
    (by simpa [reassoc_of% he₂] using (σ.sum_comp fun b ↦ (t b)† ≫ t b).trans ht₁)
  exact ⟨u, hu⟩

/-- Two families of orthonormal copies of the same objects in `X` differ by a unitary of `X`.
`module: object-copies-unitary.unitary` -/
theorem IsObjectCopies.exists_isUnitary {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {ι : Type*}
    [Finite ι] {A : ι → C} {X : C} (v w : ∀ i, A i ⟶ X) (hv : IsObjectCopies v)
    (hw : IsObjectCopies w) :
    ∃ U : X ≅ X, U.IsUnitary ∧ ∀ i, v i ≫ U.hom = w i := by
  have := Fintype.ofFinite ι
  obtain ⟨D, d, hd, hvd, hd₁⟩ := hv.exists_complement
  obtain ⟨E, c, hc, hwc, hc₁⟩ := hw.exists_complement
  obtain ⟨u, hu⟩ := exists_isUnitary_of_finrank_hom_eq fun S ↦ Nat.add_left_cancel <|
    (hv.finrank_hom hd hvd hd₁ S).symm.trans (hw.finrank_hom hc hwc hc₁ S)
  have hu₁ : u.hom ≫ u.hom† = 𝟙 D := by rw [hu.dagger_hom, u.hom_inv_id]
  have hu₂ : u.hom† ≫ u.hom = 𝟙 E := by rw [hu.dagger_hom, u.inv_hom_id]
  -- the copies together with the complement, indexed by `Option ι`
  let A' (o : Option ι) : C := o.elim D A
  have copies {x : ∀ i, A i ⟶ X} (hx : IsObjectCopies x) {y : D ⟶ X} (hy : y ≫ y† = 𝟙 D)
      (hxy : ∀ i, x i ≫ y† = 0) :
      IsObjectCopies (A := A') (Option.rec y x : ∀ o, A' o ⟶ X) := by
    refine ⟨?_, ?_⟩
    · rintro (_ | i)
      exacts [hy, hx.1 i]
    · rintro (_ | i) (_ | j) hij
      · exact absurd rfl hij
      · exact (by simpa using congrArg DaggerCategory.dagger (hxy j) : y ≫ (x j)† = 0)
      · exact hxy i
      · exact hx.2 i j fun h ↦ hij (congrArg some h)
  obtain ⟨U, hU, hUv⟩ := (copies hv hd hvd).exists_isUnitary_of_sum_eq
    (copies hw (y := u.hom ≫ c) (by simp [reassoc_of% hc, hu₁]) fun i ↦ by simp [reassoc_of% hwc])
    (by rw [Fintype.sum_option, add_comm]; exact hd₁)
    (by
      rw [Fintype.sum_option, add_comm]
      change ∑ i, (w i)† ≫ w i + (u.hom ≫ c)† ≫ u.hom ≫ c = 𝟙 X
      simpa [reassoc_of% hu₂] using hc₁)
  exact ⟨U, hU, fun i ↦ hUv (some i)⟩

end CategoryTheory
