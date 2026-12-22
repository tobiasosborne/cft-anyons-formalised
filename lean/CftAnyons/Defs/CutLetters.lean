/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensorPow
public import Mathlib.Topology.Instances.AddCircle.Real
import CftAnyons.ForMathlib.HilbertBasisEmbedding
import Mathlib.Basic.Countable.Basic

/-! # Letters and words of labelled cuts

A ring of `n` bins with `g` offsets in each bin carries labelled cuts. The letter of one bin says
which labels lie in it, at which offset, and with which basis letter. A tensor power is written into
the words with the labels at given places. -/

@[expose] public section

open Function

namespace CftAnyons

open HilbertTensorPow

/-- The letter of one bin: for each label either nothing, or an offset in the bin and a basis
letter. `db: cut-letter` -/
abbrev CutLetter (ι : Type*) (g : ℕ) (J : Type*) := ι → Option (Fin g × J)

/-- Example: for finitely many labels and countably many basis letters the alphabet is countable. -/
example (N g : ℕ) (J : Type) [Countable J] : Countable (CutLetter (Fin N) g J) := inferInstance

section words

variable {ι J : Type*} {n g : ℕ}

/-- The word with the label `l` at the place `x l` (a bin and an offset) and the letter `e l`.
`db: placed-word` -/
def placedWord (x : ι → ZMod n × Fin g) (e : ι → J) : ZMod n → CutLetter ι g J :=
  fun j l ↦ if (x l).1 = j then some ((x l).2, e l) else none

/-- Places and letters can be read off the word. `db: placed-word` -/
theorem placedWord_injective :
    Injective fun p : (ι → ZMod n × Fin g) × (ι → J) ↦ placedWord p.1 p.2 := by
  rintro ⟨x, e⟩ ⟨y, f⟩ h
  have key (l : ι) : x l = y l ∧ e l = f l := by
    have := congrFun (congrFun h (x l).1) l
    simp only [placedWord, ite_true] at this
    split_ifs at this with h₁
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨Prod.ext h₁.symm this.1, this.2⟩
  exact Prod.ext (funext fun l ↦ (key l).1) (funext fun l ↦ (key l).2)

/-- Moving all places by one bin shifts the word, as in `IsBinShift`. `db: placed-word` -/
theorem placedWord_shift (x : ι → ZMod n × Fin g) (e : ι → J) :
    placedWord (fun l ↦ ((x l).1 + 1, (x l).2)) e = fun j ↦ placedWord x e (j - 1) := by
  funext j l
  simp only [placedWord, eq_sub_iff_add_eq]

/-- Example: two labels in the bins 0 and 2 of a ring of three bins; bin 1 is empty. -/
example : let w := placedWord (n := 3) (g := 4) ![(0, 3), (2, 1)] ![true, false]
    w 0 = ![some (3, true), none] ∧ w 1 = ![none, none] ∧ w 2 = ![none, some (1, false)] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext l <;> fin_cases l <;> rfl

/-- The point of the circle at a place: offset `o` of bin `j` on a ring of `n` bins with `g` places
each. `db: grid-point` -/
noncomputable def gridPoint [NeZero n] (p : ZMod n × Fin g) : UnitAddCircle :=
  ZMod.toAddCircle p.1 + ((p.2.val / (n * g) : ℝ) : UnitAddCircle)

/-- One bin further is `1 / n` of a turn further. `db: grid-point` -/
theorem gridPoint_shift [NeZero n] (p : ZMod n × Fin g) :
    gridPoint (p.1 + 1, p.2) = gridPoint p + ((1 / n : ℝ) : UnitAddCircle) := by
  have h : ZMod.toAddCircle (1 : ZMod n) = ((1 / n : ℝ) : UnitAddCircle) := by
    simpa using ZMod.toAddCircle_natCast (N := n) 1
  simp only [gridPoint, map_add, h]
  abel

/-- Example: the offset 1 of 2 in the bin 1 of 2 is at three quarters of a turn. -/
example : gridPoint (n := 2) (g := 2) (1, 1) = ((3 / 4 : ℝ) : UnitAddCircle) := by
  have h : ZMod.toAddCircle (1 : ZMod 2) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    simpa using ZMod.toAddCircle_natCast (N := 2) 1
  rw [gridPoint, h, ← AddCircle.coe_add]
  norm_num

end words

section fibre

variable {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ}

private theorem exists_wordFibre (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (x : Fin N → ZMod n × Fin g) :
    ∃ f : HilbertTensorPow H N →ₗᵢ[ℂ] 𝒟,
      ∀ e : Fin N → J, f (ptmul (b ∘ e)) = B (placedWord x e) := by
  obtain ⟨f, hf, -⟩ := (b.tensorPow N).exists_isometry_of_embedding B
    ⟨placedWord x, fun e e' h ↦
      congrArg Prod.snd (placedWord_injective (a₁ := (x, e)) (a₂ := (x, e')) h)⟩
  exact ⟨f, fun e ↦ by rw [← HilbertBasis.tensorPow_apply]; exact hf e⟩

/-- The isometry that writes the basis letter of slot `l` at the place of label `l`.
`db: word-fibre` -/
@[no_expose] noncomputable def wordFibre (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (x : Fin N → ZMod n × Fin g) :
    HilbertTensorPow H N →ₗᵢ[ℂ] 𝒟 :=
  (exists_wordFibre b B x).choose

/-- The encoding on products of basis vectors, which determines it. `db: word-fibre` -/
@[simp] theorem wordFibre_ptmul (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (x : Fin N → ZMod n × Fin g)
    (e : Fin N → J) : wordFibre b B x (ptmul (b ∘ e)) = B (placedWord x e) :=
  (exists_wordFibre b B x).choose_spec e

/-- Example: a space with a word basis exists over every alphabet, the square-summable functions of
the words. -/
noncomputable example (β : Type) :
    HilbertBasis (ZMod n → β) ℂ (lp (fun _ : ZMod n → β ↦ ℂ) 2) :=
  .ofRepr (LinearIsometryEquiv.refl ℂ _)

end fibre

end CftAnyons
