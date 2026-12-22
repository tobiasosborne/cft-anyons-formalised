/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutLetters
public import CftAnyons.Defs.RunOperator
public import CftAnyons.ForMathlib.FamilyBlock
import CftAnyons.ForMathlib.HilbertBasisEmbedding

/-! # Window operators

On a set `A` of bins a word shows a mask: which labels lie in which bin, at which offset. A window
operator acts on the basis letters by an operator that may depend on the mask, and it keeps the
places. It is the run operator of an operator in blocks, one block for each mask. -/

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace CftAnyons

open HilbertTensorPow

variable {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] {N n g : ℕ}

/-! ### Masks -/

/-- What a word shows on `A` besides the basis letters: for every bin and label nothing, or an
offset. A label may occur never, once or several times. `db: label-mask` -/
abbrev Mask {n : ℕ} (A : Set (ZMod n)) (N g : ℕ) := A → Fin N → Option (Fin g)

/-- Example: there are finitely many masks. -/
example [NeZero n] (A : Set (ZMod n)) : Finite (Mask A N g) := inferInstance

/-- The mask of the configuration `x`. `db: placement-mask` -/
def placeMask (A : Set (ZMod n)) (x : Fin N → ZMod n × Fin g) : Mask A N g :=
  fun j l ↦ if (x l).1 = j then some (x l).2 else none

/-- A configuration shows the label `l` nowhere in `A` exactly if `l` lies outside `A`.
`db: placement-mask` -/
theorem placeMask_eq_none_iff {A : Set (ZMod n)} {x : Fin N → ZMod n × Fin g} {l : Fin N} :
    (∀ j, placeMask A x j l = none) ↔ (x l).1 ∉ A := by
  refine ⟨fun h hl ↦ by simpa [placeMask] using h ⟨_, hl⟩, fun h j ↦ ?_⟩
  exact ite_eq_right fun hj : (x l).1 = j ↦ h (by rw [hj]; exact j.2)

/-- The mask is what the word of `x` shows, whatever the letters are. `db: placement-mask` -/
theorem map_fst_placedWord (A : Set (ZMod n)) (x : Fin N → ZMod n × Fin g) (e : Fin N → J) (j : A)
    (l : Fin N) : (placedWord x e j l).map Prod.fst = placeMask A x j l := by
  rw [placedWord, placeMask]
  split_ifs <;> rfl

/-- Example: the first label lies in the window `{0}` at the offset 2, the second one outside. -/
example : placeMask (n := 3) (g := 4) {0} ![(0, 2), (1, 3)] ⟨0, rfl⟩ = ![some 2, none] := by
  funext l; fin_cases l <;> rfl

/-! ### Slot-local operators -/

/-- The operator acts only on the slots of the labels that the mask shows. `db: slot-local` -/
def IsSlotLocal {A : Set (ZMod n)} (c : Mask A N g)
    (S : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N) : Prop :=
  ∀ l, (∀ j, c j l = none) → ∀ a : H →L[ℂ] H, Commute S (place l a)

namespace IsSlotLocal

variable {A : Set (ZMod n)} {c : Mask A N g}
  {S T : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N}

/-- The identity is slot local for every mask. `db: slot-local` -/
theorem one : IsSlotLocal c (1 : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N) :=
  fun _ _ _ ↦ Commute.one_left _

/-- Products of slot-local operators are slot local. `db: slot-local` -/
theorem mul (hS : IsSlotLocal c S) (hT : IsSlotLocal c T) : IsSlotLocal c (S * T) :=
  fun l hl a ↦ (hS l hl a).mul_left (hT l hl a)

/-- Adjoints of slot-local operators are slot local. `db: slot-local` -/
theorem star (hS : IsSlotLocal c S) : IsSlotLocal c (star S) := fun l hl a ↦ by
  simpa only [map_star, star_star] using (hS l hl (Star.star a)).star_star

/-- Example: an operator in the slot of a label that the mask shows is slot local. -/
example {l : Fin N} {j : A} (h : c j l ≠ none) (a : H →L[ℂ] H) : IsSlotLocal c (place l a) :=
  fun k hk b ↦ place_commute (fun hlk : l = k ↦ h (by rw [hlk]; exact hk j)) a b

end IsSlotLocal

/-! ### The window operator -/

section window

variable {A : Set (ZMod n)}

private def maskWord (c : Mask A N g) (e : Fin N → J) : A → CutLetter (Fin N) g J :=
  fun j l ↦ (c j l).map fun o ↦ (o, e l)

private abbrev RunLetters (j₀ : J) (c : Mask A N g) :=
  {e : Fin N → J // ∀ l, (∀ j, c j l = none) → e l = j₀}

private theorem maskWord_injective (j₀ : J) (c : Mask A N g) :
    Function.Injective fun e : RunLetters j₀ c ↦ maskWord c e.1 := fun e f h ↦ by
  refine Subtype.ext (funext fun l ↦ ?_)
  by_cases hl : ∀ j, c j l = none
  · rw [e.2 l hl, f.2 l hl]
  · obtain ⟨j, hj⟩ := not_forall.1 hl
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hj
    simpa [maskWord, ho] using congrFun (congrFun h j) l

private theorem exists_runFibre (j₀ : J) (c : Mask A N g) :
    ∃ V : lp (fun _ : RunLetters j₀ c ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : A → CutLetter (Fin N) g J ↦ ℂ) 2,
      ∀ e, V (ell2Basis _ e) = ell2Basis _ (maskWord c e.1) := by
  obtain ⟨V, hV, -⟩ := (ell2Basis _).exists_isometry_of_embedding (ell2Basis _)
    ⟨_, maskWord_injective j₀ c⟩
  exact ⟨V, hV⟩

omit [CompleteSpace H] in
private theorem exists_slotFibre (b : HilbertBasis J ℂ H) (j₀ : J) (c : Mask A N g) :
    ∃ S : lp (fun _ : RunLetters j₀ c ↦ ℂ) 2 →ₗᵢ[ℂ] HilbertTensorPow H N,
      ∀ e, S (ell2Basis _ e) = ptmul (b ∘ e.1) := by
  obtain ⟨S, hS, -⟩ := (ell2Basis (RunLetters j₀ c)).exists_isometry_of_embedding (b.tensorPow N)
    ⟨Subtype.val, Subtype.val_injective⟩
  exact ⟨S, fun e ↦ (hS e).trans (HilbertBasis.tensorPow_apply _ _ _)⟩

/-- The window operator: when the word shows the mask `c` on `A`, the operator `T c` acts on the
basis letters, where the labels that `c` does not show have the letter `j₀`. Words in which a label
occurs with two different letters get the scalar `z`. For missing or doubled labels the caller
chooses `T c`. `db: window-operator` -/
@[no_expose] def windowOp [NeZero n] (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (j₀ : J)
    (T : Mask A N g → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)) (z : ℂ) : 𝒟 →L[ℂ] 𝒟 :=
  letI : Fintype (Mask A N g) := Fintype.ofFinite _
  onRun B A (familyBlock (fun c ↦ (exists_runFibre j₀ c).choose)
    (fun c ↦ adjoint (exists_slotFibre b j₀ c).choose.toContinuousLinearMap ∘L T c ∘L
      (exists_slotFibre b j₀ c).choose.toContinuousLinearMap) z)

omit [CompleteSpace H] in
/-- The window operator is the run operator of an operator in blocks. For a mask `c` let `e` run
through the letters with `e l = j₀` for all labels `l` that `c` does not show. The isometry `V c`
sends `e` to the word with the places of `c` and the letters `e`, and `S c` sends `e` to the product
of the basis vectors `b (e l)`. The block of `c` is the compression of `T c` by `S c`, and off all
blocks the operator is `z`. The isometries do not depend on `T` and `z`. `db: window-operator` -/
theorem exists_windowOp [NeZero n] (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (j₀ : J) :
    letI : Fintype (Mask A N g) := Fintype.ofFinite _
    ∃ (V : ∀ c : Mask A N g, lp (fun _ : {e : Fin N → J // ∀ l, (∀ j, c j l = none) → e l = j₀} ↦
          ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : A → CutLetter (Fin N) g J ↦ ℂ) 2)
      (S : ∀ c : Mask A N g, lp (fun _ : {e : Fin N → J // ∀ l, (∀ j, c j l = none) → e l = j₀} ↦
          ℂ) 2 →ₗᵢ[ℂ] HilbertTensorPow H N),
      (∀ c e, V c (ell2Basis _ e) = ell2Basis _ fun j l ↦ (c j l).map fun o ↦ (o, e.1 l)) ∧
      (∀ c e, S c (ell2Basis _ e) = ptmul (b ∘ e.1)) ∧
      ∀ (T : Mask A N g → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)) (z : ℂ),
        windowOp b B j₀ T z = onRun B A (familyBlock V (fun c ↦
          adjoint (S c).toContinuousLinearMap ∘L T c ∘L (S c).toContinuousLinearMap) z) :=
  ⟨fun c ↦ (exists_runFibre j₀ c).choose, fun c ↦ (exists_slotFibre b j₀ c).choose,
    fun c ↦ (exists_runFibre j₀ c).choose_spec, fun c ↦ (exists_slotFibre b j₀ c).choose_spec,
    fun _ _ ↦ rfl⟩

/-- Example: the identity for every mask, with the scalar one, gives the identity. -/
example [NeZero n] (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (j₀ : J) :
    windowOp (A := A) b B j₀ (fun _ ↦ 1) 1 = 1 := by
  let _ : Fintype (Mask A N g) := Fintype.ofFinite _
  obtain ⟨V, S, -, -, h⟩ := exists_windowOp (A := A) b B j₀
  have hS (c : Mask A N g) : adjoint (S c).toContinuousLinearMap ∘L
      (1 : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N) ∘L (S c).toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext fun ξ ↦ adjoint_apply_self (S c) ξ
  rw [h, funext hS, familyBlock_one, onRun_one]

end window

end CftAnyons
