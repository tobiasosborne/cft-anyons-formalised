/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators

/-! # Partitioning bounded-length lists by parity into a base and its one-letter extensions -/

@[expose] public section

namespace List

/-- Lists with length at most `n`. Auxiliary to `module: alternating-register.exists_register`. -/
abbrev Bounded (α : Type*) (n : ℕ) := {u : List α // u.length ≤ n}

namespace Bounded

variable {α : Type*} {n : ℕ}

/-- The length and the associated tuple present a bounded list.
Auxiliary to `module: alternating-register.exists_register`. -/
def equivSigma : Bounded α n ≃ Σ r : Fin (n + 1), Fin r.val → α :=
  (List.equivSigmaTuple.subtypeEquiv (q := fun s ↦ s.1 < n + 1) fun _ ↦ Nat.lt_succ_iff.symm).trans
    ((Equiv.subtypeSigmaEquiv _ _).trans (Equiv.sigmaCongrLeft'
      (show {r : ℕ // r < n + 1} ≃ Fin (n + 1) from
        ⟨fun r ↦ ⟨r.val, r.property⟩, fun r ↦ ⟨r.val, r.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)))

/-- Bounded lists over a finite alphabet form a finite type.
Auxiliary to `module: alternating-register.exists_register`. -/
noncomputable instance [Fintype α] : Fintype (Bounded α n) :=
  Fintype.ofEquiv _ equivSigma.symm

/-- Count bounded lists by length. Auxiliary to `module: alternating-register.exists_register`. -/
theorem card [Fintype α] :
    Fintype.card (Bounded α n) = ∑ r : Fin (n + 1), Fintype.card α ^ r.val := by
  rw [Fintype.card_congr equivSigma, Fintype.card_sigma]
  simp

/-- A base has the prescribed parity and room for one more letter.
Auxiliary to `module: alternating-register.exists_register`. -/
abbrev Base (α : Type*) (n : ℕ) (c : Fin 2) :=
  {u : Bounded α n // u.val.length < n ∧ u.val.length % 2 = c.val}

/-- A singleton is the empty list of the opposite parity or a terminal list of the given parity.
Auxiliary to `module: alternating-register.exists_register`. -/
abbrev Singleton (α : Type*) (n : ℕ) (c : Fin 2) :=
  {u : Bounded α n // ¬(u.val.length < n ∧ u.val.length % 2 = c.val) ∧
    (u.val = [] ∨ u.val.length % 2 = c.val)}

/-- Each base gives a block, and each unmatched list gives a singleton block.
Auxiliary to `module: alternating-register.exists_register`. -/
abbrev Block (α : Type*) (n : ℕ) (c : Fin 2) := Base α n c ⊕ Singleton α n c

variable {q : ℕ} {c : Fin 2}

/-- A block has a coordinate for its base and one per letter, or one singleton coordinate.
Auxiliary to `module: alternating-register.exists_register`. -/
abbrev size : Block (Fin q) n c → ℕ
  | .inl _ => q + 1
  | .inr _ => 1

/-- Within a block, index zero is the base and index `s.succ` prepends the letter `s`.
Auxiliary to `module: alternating-register.exists_register`. -/
def blockWord : (Σ i : Block (Fin q) n c, Fin (size i)) → Bounded (Fin q) n
  | ⟨.inl u, j⟩ => Fin.cases u.val
      (fun s ↦ ⟨s :: u.val.val, by simpa using Nat.succ_le_of_lt u.property.1⟩) j
  | ⟨.inr u, _⟩ => u.val

private def wordBlock (u : Bounded (Fin q) n) :
    Σ i : Block (Fin q) n c, Fin (size i) :=
  if h : u.val.length < n ∧ u.val.length % 2 = c.val then
    ⟨.inl ⟨u, h⟩, 0⟩
  else if h' : u.val = [] ∨ u.val.length % 2 = c.val then
    ⟨.inr ⟨u, h, h'⟩, 0⟩
  else
    match hu : u.val with
    | [] => False.elim (h' (Or.inl hu))
    | s :: v =>
      have hn := u.property
      have hc := c.isLt
      have hv : v.length < n := by simp [hu] at hn; omega
      have hpar : v.length % 2 = c.val := by
        have hne := mt Or.inr h'
        simp [hu] at hne
        omega
      ⟨.inl ⟨⟨v, hv.le⟩, hv, hpar⟩, s.succ⟩

private theorem blockWord_wordBlock (u : Bounded (Fin q) n) :
    blockWord (wordBlock (c := c) u) = u := by
  unfold wordBlock
  split
  · rfl
  · split
    · rfl
    · split
      · contradiction
      · apply Subtype.ext
        next s v heq => exact heq.symm

private theorem wordBlock_blockWord (i : Σ i : Block (Fin q) n c, Fin (size i)) :
    wordBlock (blockWord i) = i := by
  rcases i with ⟨u | u, j⟩
  · refine Fin.cases ?_ (fun s ↦ ?_) j
    · change wordBlock (c := c) u.val = _
      simp [wordBlock, u.property]
    · have hpar : (u.val.val.length + 1) % 2 ≠ c.val := by
        have hu := u.property.2
        omega
      have hlen : (s :: u.val.val).length ≤ n := Nat.succ_le_of_lt u.property.1
      change wordBlock (c := c) ⟨s :: u.val.val, hlen⟩ = _
      simp [wordBlock, hpar]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change wordBlock (c := c) u.val = _
    simp [wordBlock, u.property.1, u.property.2]

/-- Partition the bounded lists into the prescribed blocks and their coordinates.
Auxiliary to `module: alternating-register.exists_register`. -/
@[no_expose] def equivBlocks : (Σ i : Block (Fin q) n c, Fin (size i)) ≃ Bounded (Fin q) n where
  toFun := blockWord
  invFun := wordBlock
  left_inv := wordBlock_blockWord
  right_inv := blockWord_wordBlock

/-- The forward map uses the base or prepended letter in each block.
Auxiliary to `module: alternating-register.exists_register`. -/
@[simp] theorem equivBlocks_apply (i : Σ i : Block (Fin q) n c, Fin (size i)) :
    equivBlocks i = blockWord i := by unfold equivBlocks; rfl

end Bounded
end List
