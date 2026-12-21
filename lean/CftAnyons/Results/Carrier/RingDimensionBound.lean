/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FusionCategory
public import CftAnyons.Defs.TensorPower
public import CftAnyons.Results.Fusion.OrthogonalDecomposition
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimension bound for hom spaces into tensor powers
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits MonoidalCategory
open scoped BigOperators DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

private theorem finrank_hom_le_of_resolution {A B : C} {ι : Type*} [Fintype ι]
    {S : ι → C} (a : ∀ i, S i ⟶ B) (b : ∀ i, B ⟶ S i)
    (h : ∑ i, b i ≫ a i = 𝟙 B) :
    Module.finrank ℂ (A ⟶ B) ≤ ∑ i, Module.finrank ℂ (A ⟶ S i) := by
  let L : (A ⟶ B) →ₗ[ℂ] (∀ i, A ⟶ S i) := LinearMap.pi fun i ↦ Linear.rightComp ℂ A (b i)
  have hL : Function.Injective L := by
    intro f g hfg
    have apply_resolution (k : A ⟶ B) : ∑ i, L k i ≫ a i = k := by
      change ∑ i, (k ≫ b i) ≫ a i = k
      simp only [Category.assoc, ← Preadditive.comp_sum, h, Category.comp_id]
    rw [← apply_resolution f, ← apply_resolution g, hfg]
  simpa only [Module.finrank_pi_fintype] using L.finrank_le_finrank_of_injective hL

/-- Hom spaces into the tensor powers of a fixed object grow at most exponentially.
`module: ring-dimension-bound.bound` -/
theorem exists_finrank_hom_tensorPow_le
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (X Y : C) :
    ∃ c : ℕ, ∀ M : ℕ, Module.finrank ℂ (X ⟶ tensorPow Y M) ≤ c ^ (M + 1) := by
  classical
  obtain ⟨m, S, _, hS⟩ := IsFiniteLinearCategory.exists_simple_representatives (K := ℂ) (C := C)
  have steps (i : Fin m) :
      ∃ (n : ℕ) (r : Fin n → Fin m) (a : ∀ j, S (r j) ⟶ Y ⊗ S i)
        (b : ∀ j, Y ⊗ S i ⟶ S (r j)), ∑ j, b j ≫ a j = 𝟙 (Y ⊗ S i) := by
    obtain ⟨n, T, t, hT, _, _, ht⟩ := exists_orthogonal_decomposition (Y ⊗ S i)
    choose r hr using fun j ↦ hS (T j) (hT j)
    let e (j : Fin n) : T j ≅ S (r j) := (hr j).some
    refine ⟨n, r, fun j ↦ (e j).inv ≫ t j, fun j ↦ (t j)† ≫ (e j).hom, ?_⟩
    simpa using ht
  choose n r a b hab using steps
  let d (i : Fin m) := Module.finrank ℂ (X ⟶ S i)
  let c := 1 + ∑ i, (n i + d i)
  have limits (i : Fin m) : n i + d i ≤ c :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ Nat.zero_le (n j + d j))
      (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  have hn (i) : n i ≤ c := (Nat.le_add_right _ _).trans (limits i)
  have hd (i) : d i ≤ c := (Nat.le_add_left _ _).trans (limits i)
  have resolution (M : ℕ) :
      ∃ (q : ℕ) (label : Fin q → Fin m) (i : ∀ t, S (label t) ⟶ tensorPow Y M)
        (p : ∀ t, tensorPow Y M ⟶ S (label t)),
        q ≤ c ^ M ∧ ∑ t, p t ≫ i t = 𝟙 (tensorPow Y M) := by
    induction M with
    | zero =>
      rw [tensorPow_zero]
      obtain ⟨j, ⟨e⟩⟩ := hS (𝟙_ C) inferInstance
      refine ⟨1, fun _ ↦ j, fun _ ↦ e.inv, fun _ ↦ e.hom, by simp, ?_⟩
      rw [Fin.sum_univ_one]
      exact e.hom_inv_id
    | succ M ih =>
      rw [tensorPow_succ]
      obtain ⟨q, label, i, p, hq, hp⟩ := ih
      let J := Σ t : Fin q, Fin (n (label t))
      let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
      let incl (j : J) : S (r (label j.1) j.2) ⟶ Y ⊗ tensorPow Y M :=
        a (label j.1) j.2 ≫ Y ◁ i j.1
      let proj (j : J) : Y ⊗ tensorPow Y M ⟶ S (r (label j.1) j.2) :=
        Y ◁ p j.1 ≫ b (label j.1) j.2
      refine ⟨Fintype.card J, fun j ↦ r (label (e j).1) (e j).2,
        fun j ↦ incl (e j), fun j ↦ proj (e j), ?_, ?_⟩
      · calc
          Fintype.card J = ∑ t, n (label t) := by simp [J, Fintype.card_sigma]
          _ ≤ ∑ _t : Fin q, c := Finset.sum_le_sum fun t _ ↦ hn (label t)
          _ = q * c := by simp
          _ ≤ c ^ (M + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right c hq
      · change ∑ j, proj (e j) ≫ incl (e j) = 𝟙 (Y ⊗ tensorPow Y M)
        calc
          ∑ j, proj (e j) ≫ incl (e j) = ∑ j, proj j ≫ incl j :=
            Fintype.sum_equiv e _ _ fun _ ↦ rfl
          _ = ∑ t, (Y ◁ p t) ≫ Y ◁ i t := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            change ∑ j, ((Y ◁ p t) ≫ b (label t) j) ≫ a (label t) j ≫ Y ◁ i t =
              (Y ◁ p t) ≫ Y ◁ i t
            calc
              _ = (Y ◁ p t) ≫ (∑ j, b (label t) j ≫ a (label t) j) ≫ Y ◁ i t := by
                simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
              _ = _ := by rw [hab, Category.id_comp]
          _ = 𝟙 (Y ⊗ tensorPow Y M) := by
            simp only [← whiskerLeft_comp, ← whiskerLeft_sum, hp, whiskerLeft_id]
  refine ⟨c, fun M ↦ ?_⟩
  obtain ⟨q, label, i, p, hq, hp⟩ := resolution M
  calc
    Module.finrank ℂ (X ⟶ tensorPow Y M) ≤ ∑ t, d (label t) := finrank_hom_le_of_resolution i p hp
    _ ≤ ∑ _t : Fin q, c := Finset.sum_le_sum fun t _ ↦ hd (label t)
    _ = q * c := by simp
    _ ≤ c ^ (M + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right c hq

end CategoryTheory
