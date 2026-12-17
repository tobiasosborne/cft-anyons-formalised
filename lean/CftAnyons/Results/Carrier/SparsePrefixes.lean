/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SparseWord
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting sparse words and their prefixes

A sparse prefix is witnessed by an offset and a spin word on the whole ring. Counting those
witnesses bounds the number of prefixes, and the cyclic shift permutes the full sparse words.
-/

@[expose] public section

namespace CftAnyons

variable {n R k : ℕ} {V : Type*}

private theorem sparseWord_position (s r : Fin R) (x : Fin n → V) (j : Fin n) :
    sparseWord s x (finProdFinEquiv (j, r)) = if r = s then some (x j) else none := by
  simp only [sparseWord, Equiv.symm_apply_apply]

private theorem sparseWord_injective (hn : 1 ≤ n) :
    Function.Injective (fun p : Fin R × (Fin n → V) ↦ sparseWord p.1 p.2) := by
  rintro ⟨s, x⟩ ⟨r, y⟩ h
  have hs : s = r := by
    let j : Fin n := ⟨0, hn⟩
    have hletter := congrFun h (finProdFinEquiv (j, s))
    by_contra hne
    simp [sparseWord_position, hne] at hletter
  subst r
  refine Prod.ext rfl (funext fun j ↦ ?_)
  simpa [sparseWord_position] using congrFun h (finProdFinEquiv (j, s))

/-- The offset and spin word determine distinct sparse words, of which there are `R * d ^ n`.
`module: sparse-prefixes.card_words` -/
theorem card_sparseWords [Fintype V] (hn : 1 ≤ n) (_hR : 1 ≤ R) :
    let word := fun p : Fin R × (Fin n → V) ↦ sparseWord p.1 p.2
    Function.Injective word ∧ Nat.card (Set.range word) = R * Fintype.card V ^ n := by
  intro word
  have hinj : Function.Injective word := sparseWord_injective hn
  refine ⟨hinj, ?_⟩
  rw [← Nat.card_congr (Equiv.ofInjective word hinj), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_pi_const]

/-- Restricting by one site preserves sparse prefixes. Full-length prefixes are sparse words, and
with two offsets and a spin letter, every letter occurs as a one-site prefix.
`module: sparse-prefixes.prefix_restrict` -/
theorem sparsePrefix_restrict [Fintype V] (hn : 1 ≤ n) :
    (∀ (hk : k + 1 ≤ n * R) (p : Fin (k + 1) → Option V),
      (∃ (s : Fin R) (x : Fin n → V), p = sparseWord s x ∘ Fin.castLE hk) →
        ∃ (s : Fin R) (x : Fin n → V),
          p ∘ Fin.castSucc = sparseWord s x ∘ Fin.castLE (Nat.le_of_succ_le hk)) ∧
    (∀ (p : Fin (n * R) → Option V),
      (∃ (s : Fin R) (x : Fin n → V), p = sparseWord s x ∘ Fin.castLE le_rfl) ↔
        p ∈ Set.range (fun q : Fin R × (Fin n → V) ↦ sparseWord q.1 q.2)) ∧
    (∀ (hR : 2 ≤ R), 1 ≤ Fintype.card V → ∀ a : Option V,
      ∃ (s : Fin R) (x : Fin n → V), (fun _ : Fin 1 ↦ a) =
        sparseWord s x ∘ Fin.castLE (Nat.mul_pos hn (by omega))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro hk p ⟨s, x, rfl⟩
    exact ⟨s, x, rfl⟩
  · intro p
    simp only [Fin.castLE_rfl, Function.comp_id]
    constructor
    · rintro ⟨s, x, rfl⟩
      exact ⟨(s, x), rfl⟩
    · rintro ⟨⟨s, x⟩, rfl⟩
      exact ⟨s, x, rfl⟩
  · intro hR hd a
    let j : Fin n := ⟨0, hn⟩
    let r : Fin R := ⟨0, by omega⟩
    have hpos (i : Fin 1) :
        Fin.castLE (Nat.mul_pos hn (show 0 < R by omega)) i = finProdFinEquiv (j, r) := by
      have hi := i.isLt
      apply Fin.ext
      change i.val = 0 + R * 0
      omega
    cases a with
    | none =>
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp hd
        let s : Fin R := ⟨1, hR⟩
        have hrs : r ≠ s := by simp [Fin.ext_iff, r, s]
        exact ⟨s, fun _ ↦ v, funext fun i ↦ by
          simp [Function.comp_apply, hpos, sparseWord_position, hrs]⟩
    | some v =>
        exact ⟨r, fun _ ↦ v, funext fun i ↦ by
          simp [Function.comp_apply, hpos, sparseWord_position]⟩

/-- The count of sparse prefixes is bounded by the count of offset and spin word pairs. If there are
at most `n * R` spin words, there are at most `(n * R) ^ 2` prefixes.
`module: sparse-prefixes.card_prefix` -/
theorem card_sparsePrefixes_le [Fintype V] (hn : 1 ≤ n) (hk : k ≤ n * R) :
    let prefixes := {p : Fin k → Option V //
      ∃ (s : Fin R) (x : Fin n → V), p = sparseWord s x ∘ Fin.castLE hk}
    Nat.card prefixes ≤ R * Fintype.card V ^ n ∧
      (Fintype.card V ^ n ≤ n * R → Nat.card prefixes ≤ (n * R) ^ 2) := by
  intro prefixes
  let restrict (q : Fin R × (Fin n → V)) : prefixes :=
    ⟨sparseWord q.1 q.2 ∘ Fin.castLE hk, q.1, q.2, rfl⟩
  have hsurj : Function.Surjective restrict := by
    rintro ⟨p, s, x, rfl⟩
    exact ⟨(s, x), rfl⟩
  have hcount := Nat.card_le_card_of_surjective restrict hsurj
  rw [Nat.card_eq_fintype_card (α := Fin R × (Fin n → V)), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_pi_const] at hcount
  refine ⟨hcount, fun hd ↦ hcount.trans ?_⟩
  rw [pow_two]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left R hn) hd

private theorem finRotate_val {m : ℕ} (i : Fin m) : (finRotate m i).val = (i.val + 1) % m := by
  let := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem finRotate_position (j : Fin n) (r : Fin R) :
    finRotate (n * R) (finProdFinEquiv (j, r)) =
      if h : r.val + 1 < R then finProdFinEquiv (j, ⟨r.val + 1, h⟩)
      else finProdFinEquiv (finRotate n j, ⟨0, r.pos⟩) := by
  have hj := j.isLt
  have hr := r.isLt
  by_cases h : r.val + 1 < R
  · rw [dite_eq_left h]
    apply Fin.ext
    rw [finRotate_val]
    change (r.val + R * j.val + 1) % (n * R) = r.val + 1 + R * j.val
    have hlt : r.val + R * j.val + 1 < n * R := by
      calc
        r.val + R * j.val + 1 < R * (j.val + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ n * R := by rw [Nat.mul_comm n R]; exact Nat.mul_le_mul_left R hj
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [dite_eq_right h]
    apply Fin.ext
    rw [finRotate_val]
    change (r.val + R * j.val + 1) % (n * R) = 0 + R * (finRotate n j).val
    rw [Nat.zero_add, finRotate_val]
    have hinput : r.val + R * j.val + 1 = R * (j.val + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [hinput, Nat.mul_comm n R, Nat.mul_mod_mul_left]

private theorem sparseWord_shift (s : Fin R) (x : Fin n → V) :
    sparseWord s x ∘ (finRotate (n * R)).symm =
      if h : s.val + 1 < R then sparseWord ⟨s.val + 1, h⟩ x
      else sparseWord ⟨0, s.pos⟩ (x ∘ (finRotate n).symm) := by
  funext t
  obtain ⟨⟨j, r⟩, rfl⟩ := ((finProdFinEquiv (m := n) (n := R)).trans (finRotate _)).surjective t
  change sparseWord s x ((finRotate _).symm (finRotate _ (finProdFinEquiv (j, r)))) =
    (if h : s.val + 1 < R then sparseWord ⟨s.val + 1, h⟩ x
      else sparseWord ⟨0, s.pos⟩ (x ∘ (finRotate n).symm))
      (finRotate _ (finProdFinEquiv (j, r)))
  rw [Equiv.symm_apply_apply, sparseWord_position, finRotate_position]
  have hr := r.isLt
  have hs := s.isLt
  by_cases hR : r.val + 1 < R <;> by_cases hS : s.val + 1 < R
  · rw [dite_eq_left hR, dite_eq_left hS, sparseWord_position]
    simp [Fin.ext_iff]
  · have hrs : r ≠ s := by rintro rfl; exact hS hR
    rw [dite_eq_left hR, dite_eq_right hS, sparseWord_position, ite_eq_right hrs]
    simp [Fin.ext_iff]
  · have hrs : r ≠ s := by rintro rfl; exact hR hS
    rw [dite_eq_right hR, dite_eq_left hS, sparseWord_position, ite_eq_right hrs]
    simp [Fin.ext_iff]
  · have hrs : r = s := Fin.ext (by omega)
    rw [dite_eq_right hR, dite_eq_right hS, sparseWord_position, ite_eq_left hrs]
    simp only [ite_true, Function.comp_apply, Equiv.symm_apply_apply]

/-- The cyclic right shift increments the offset, rotating the spin word when the offset wraps,
and permutes the set of sparse words. `module: sparse-prefixes.shift` -/
theorem sparseWords_shift [Finite V] (_hn : 1 ≤ n) :
    (∀ (s : Fin R) (x : Fin n → V),
      sparseWord s x ∘ (finRotate (n * R)).symm =
        if h : s.val + 1 < R then sparseWord ⟨s.val + 1, h⟩ x
        else sparseWord ⟨0, s.pos⟩ (x ∘ (finRotate n).symm)) ∧
    (let words := Set.range (fun p : Fin R × (Fin n → V) ↦ sparseWord p.1 p.2)
     Set.BijOn (fun w ↦ w ∘ (finRotate (n * R)).symm) words words) := by
  refine ⟨sparseWord_shift, ?_⟩
  intro words
  have hmaps : Set.MapsTo (fun w ↦ w ∘ (finRotate (n * R)).symm) words words := by
    rintro _ ⟨⟨s, x⟩, rfl⟩
    change sparseWord s x ∘ (finRotate (n * R)).symm ∈ words
    rw [sparseWord_shift]
    split
    · exact ⟨(⟨s.val + 1, ‹_›⟩, x), rfl⟩
    · exact ⟨(⟨0, s.pos⟩, x ∘ (finRotate n).symm), rfl⟩
  have hinj : Function.Injective
      (fun w : Fin (n * R) → Option V ↦ w ∘ (finRotate (n * R)).symm) := by
    intro w v hwv
    funext t
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      congrFun hwv (finRotate (n * R) t)
  exact ((Set.finite_range _).injOn_iff_bijOn_of_mapsTo hmaps).mp hinj.injOn

end CftAnyons
