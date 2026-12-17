/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! # Adjacent pairs move through a wedge without a sign

In an exterior algebra the product of two vectors commutes with every vector. Hence a wedge over a
set of slots that come in adjacent pairs can be sorted into any other ordered wedge without a sign.
This holds over every commutative ring, also in characteristic two.
-/

@[expose] public section

open ExteriorAlgebra Set.powersetCard

namespace CftAnyons.Modes

variable {L : Type*} [LinearOrder L]

section Monoid

variable {M : Type*} [Monoid M] (f : L → M)

/-- Inserting an adjacent pair into a sorted product, when the product of the pair commutes with
all factors. -/
private theorem prod_sort_mul_pair {a b : L} (hab : a < b) (hadj : ∀ z, ¬ (a < z ∧ z < b))
    (hc : ∀ z, Commute (f a * f b) (f z)) {J : Finset L} (ha : a ∉ J) (hb : b ∉ J) :
    (J.sort.map f).prod * (f a * f b) = ((insert a (insert b J)).sort.map f).prod := by
  let A := J.filter (· < a)
  let B := J.filter (b < ·)
  have hA {z} (hz : z ∈ A) : z < a := (Finset.mem_filter.mp hz).2
  have hB {z} (hz : z ∈ B) : b < z := (Finset.mem_filter.mp hz).2
  have split {z} (hz : z ∈ J) : z < a ∨ b < z := by
    by_contra! h
    exact hadj z ⟨h.1.lt_of_ne fun e ↦ ha (e ▸ hz), h.2.lt_of_ne fun e ↦ hb (e ▸ hz)⟩
  have hJ : J.sort = A.sort ++ B.sort := by
    have hl : (A.sort ++ B.sort).toFinset = J := by
      ext z
      simp only [List.mem_toFinset, List.mem_append, Finset.mem_sort, A, B, Finset.mem_filter]
      exact ⟨by tauto, fun h ↦ (split h).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
    have hp : (A.sort ++ B.sort).Pairwise (· < ·) := List.pairwise_append.mpr
      ⟨A.sortedLT_sort.pairwise, B.sortedLT_sort.pairwise, fun x hx y hy ↦
        (hA ((Finset.mem_sort _).mp hx)).trans (hab.trans (hB ((Finset.mem_sort _).mp hy)))⟩
    conv_lhs => rw [← hl]
    exact (List.toFinset_sort (· ≤ ·) (hp.imp ne_of_lt)).mpr (hp.imp le_of_lt)
  have hJ' : (insert a (insert b J)).sort = A.sort ++ a :: b :: B.sort := by
    have hl : (A.sort ++ a :: b :: B.sort).toFinset = insert a (insert b J) := by
      rw [← J.sort_toFinset (· ≤ ·), hJ]
      ext z
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_insert]
      tauto
    have hp : (A.sort ++ a :: b :: B.sort).Pairwise (· < ·) := by
      refine List.pairwise_append.mpr ⟨A.sortedLT_sort.pairwise, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
          ⟨fun z hz ↦ hB ((Finset.mem_sort _).mp hz), B.sortedLT_sort.pairwise⟩⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hab
        · exact hab.trans (hB ((Finset.mem_sort _).mp hz))
      · intro x hx y hy
        have hx := hA ((Finset.mem_sort _).mp hx)
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx.trans hab
        · exact hx.trans (hab.trans (hB ((Finset.mem_sort _).mp hy)))
    conv_lhs => rw [← hl]
    exact (List.toFinset_sort (· ≤ ·) (hp.imp ne_of_lt)).mpr (hp.imp le_of_lt)
  have hcomm : Commute (f a * f b) (B.sort.map f).prod :=
    Commute.list_prod_right _ _ fun x hx ↦ by
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
      exact hc z
  rw [hJ, hJ', List.map_append, List.prod_append, List.map_append, List.prod_append, List.map_cons,
    List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, ← hcomm.eq, mul_assoc (f a)]

/-- Adjacent pairs can be sorted into a sorted product one after the other. -/
private theorem prod_sort_mul_pairs (hc : ∀ a b z, Commute (f a * f b) (f z)) :
    ∀ {D : ℕ} (y : Fin (2 * D) → L) (_ : StrictMono y)
      (_ : ∀ l : Fin D, ∀ z, ¬ (y ⟨2 * l, by omega⟩ < z ∧ z < y ⟨2 * l + 1, by omega⟩))
      {J : Finset L} (_ : Disjoint J (Finset.univ.image y)),
      (J.sort.map f).prod * (List.ofFn fun i ↦ f (y i)).prod =
        ((J ∪ Finset.univ.image y).sort.map f).prod
  | 0, _, _, _, J, _ => by simp
  | D + 1, y, hy, hadj, J, hJ => by
    let y₀ : L := y ⟨0, by omega⟩
    let y₁ : L := y ⟨1, by omega⟩
    let y' : Fin (2 * D) → L := fun i ↦ y ⟨i + 2, by omega⟩
    have himage : Finset.univ.image y = insert y₀ (insert y₁ (Finset.univ.image y')) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨⟨_ | _ | i, hi⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨⟨i, by omega⟩, rfl⟩)
      · rintro (rfl | rfl | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩
    have hlist : (List.ofFn fun i ↦ f (y i)).prod =
        f y₀ * f y₁ * (List.ofFn fun i ↦ f (y' i)).prod := by
      have h : (List.ofFn fun i ↦ f (y i)) = f y₀ :: f y₁ :: List.ofFn fun i ↦ f (y' i) :=
        List.ofFn_succ.trans (congrArg _ List.ofFn_succ)
      rw [h, List.prod_cons, List.prod_cons, mul_assoc]
    have hy' : StrictMono y' := fun i j h ↦ hy (Nat.add_lt_add_right h 2)
    have hne (i : Fin (2 * D)) : y₀ ≠ y' i ∧ y₁ ≠ y' i :=
      ⟨hy.injective.ne (by simp [Fin.ext_iff]), hy.injective.ne (by simp [Fin.ext_iff])⟩
    rw [himage, Finset.disjoint_insert_right, Finset.disjoint_insert_right] at hJ
    rw [hlist, ← mul_assoc, prod_sort_mul_pair f (hy (by simp))
      (by simpa using hadj 0) (hc _ _) hJ.1 hJ.2.1, prod_sort_mul_pairs hc y' hy', himage]
    · congr 3
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    · intro l z
      have := hadj l.succ z
      simpa [y', mul_add] using this
    · simp only [Finset.disjoint_insert_left]
      refine ⟨?_, ?_, hJ.2.2⟩ <;>
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exacts [fun i h ↦ (hne i).1 h.symm, fun i h ↦ (hne i).2 h.symm]

end Monoid

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- The product of two vectors commutes with every vector in the exterior algebra. -/
private theorem commute_ι_mul_ι (x y z : E) : Commute (ι R x * ι R y) (ι R z) := by
  have hxz := eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := R) x z)
  have hyz := eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := R) y z)
  rw [commute_iff_eq, mul_assoc, hyz, mul_neg, ← mul_assoc, hxz, neg_mul, neg_neg, mul_assoc]

/-- An ordered wedge is the product of its vectors along the sorted list of indices. -/
private theorem ιMulti_family_eq_prod {n : ℕ} (v : L → E) (J : Set.powersetCard L n) :
    ιMulti_family R n v J = (J.1.sort.map fun z ↦ ι R (v z)).prod := by
  rw [ιMulti_family, ιMulti_apply, List.ofFn_eq_map, ← J.1.listMap_orderEmbOfFin_finRange J.2,
    List.map_map]
  rfl

/-- Let the `2 D` elements of `Y` in increasing order come in pairs, the elements of numbers `2 l`
and `2 l + 1`, such that no element of `L` lies strictly between the two elements of a pair. Then
for every `J` disjoint from `Y` the increasing wedge of `v` over `J` times the increasing wedge of
`v` over `Y` is the increasing wedge of `v` over `J ∪ Y`, without a sign. Here
`ofFinEmbEquiv.symm Y` is the increasing enumeration of `Y` by `Fin (2 * D)`, and `J`, `Y` and `D`
may be empty or zero. `module: wedge-pairs.pairs` -/
theorem wedge_mul_wedge_pairs {m D : ℕ} (v : L → E) (J : Set.powersetCard L m)
    (Y : Set.powersetCard L (2 * D))
    (hadj : ∀ l : Fin D, ∀ z : L, ¬ (ofFinEmbEquiv.symm Y ⟨2 * l, by omega⟩ < z ∧
      z < ofFinEmbEquiv.symm Y ⟨2 * l + 1, by omega⟩))
    (hJ : Disjoint J.1 Y.1) :
    ιMulti_family R m v J * ιMulti_family R (2 * D) v Y =
      ιMulti_family R (m + 2 * D) v (disjUnion hJ) := by
  have hY : Finset.univ.image (ofFinEmbEquiv.symm Y) = Y.1 := Y.1.image_orderEmbOfFin_univ Y.2
  have h := prod_sort_mul_pairs (fun z ↦ ι R (v z)) (fun a b z ↦ commute_ι_mul_ι _ _ _)
    (ofFinEmbEquiv.symm Y) (ofFinEmbEquiv.symm Y).strictMono hadj (J := J.1) (by rwa [hY])
  rw [hY] at h
  rw [ιMulti_family_eq_prod v J, ιMulti_family_eq_prod v (disjUnion hJ), ιMulti_family,
    ιMulti_apply, coe_disjUnion, Finset.disjUnion_eq_union]
  exact h

end CftAnyons.Modes
