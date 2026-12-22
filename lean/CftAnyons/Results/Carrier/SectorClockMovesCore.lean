/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorWord
public import CftAnyons.Results.Fusion.RingRotation

/-!
# Partial matchings of orthonormal copies on two cells of the ring

The part of the module `sector-clock-moves` that does not mention letters. Let `p x : P ⟶ X²` and
`p' y : P' ⟶ X²` be two finite families of orthonormal copies, let `k : P ⟶ P'` be a morphism, and
let `x` be matched with `y` if they have the same data `d x = d' y`. The gate of the matching sends
the copy `p x` to the copy `p' y` through `k`. The rows compare the components of two ring states
on matched copies.

## Main results

* `CategoryTheory.Center.exists_isometry_of_matching`: if all copies are matched and `k` is an
  isometry, the gate is an isometry of the two sectors, and the rows measure the distance of its
  graph.
* `CategoryTheory.Center.exists_isometry_of_matching_dagger`: if `k` is unitary and every target
  copy is matched, the same holds for the adjoint gate, from the target to the source.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Form

variable {a : C} (a' : C) [ExactPairing a a'] {Y Y' : C}

/-- The square of the norm of the trace form. -/
private noncomputable abbrev normSq (f : a ⟶ Y) : ℝ := (traceForm a' f f).re

private theorem traceForm_comp_left (f : a ⟶ Y) (m : Y ⟶ Y') (g : a ⟶ Y') :
    traceForm a' (f ≫ m) g = traceForm a' f (g ≫ m†) := by
  simp [traceForm]

private theorem traceForm_sum_right {ι : Type*} (s : Finset ι) (f : a ⟶ Y) (g : ι → (a ⟶ Y)) :
    traceForm a' f (∑ i ∈ s, g i) = ∑ i ∈ s, traceForm a' f (g i) := by
  simp [traceForm, trace, Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_sum]

private theorem normSq_comp {m : Y ⟶ Y'} (hm : m ≫ m† = 𝟙 Y) (f : a ⟶ Y) :
    normSq a' (f ≫ m) = normSq a' f := by
  rw [normSq, traceForm_comp_left, Category.assoc, hm, Category.comp_id]

private theorem normSq_whiskerRight_comp {P P' M : C} {k : P ⟶ P'} (hk : k ≫ k† = 𝟙 P)
    (f : a ⟶ P ⊗ M) : normSq a' (f ≫ k ▷ M) = normSq a' f :=
  normSq_comp a' (by simp [← comp_whiskerRight, hk]) f

end Form

section Core

variable {a : C} (a' : C) [ExactPairing a a'] {W P P' : C} (M : C) {S S' D : Type*} [Fintype S]
  [Fintype S'] {p : S → (P ⟶ W)} {p' : S' → (P' ⟶ W)} {k : P ⟶ P'} {d : S → D} {d' : S' → D}

/-- The norm by the components on orthonormal copies. -/
private theorem normSq_eq_sum {f : a ⟶ W ⊗ M} (hf : f ≫ (∑ x, (p x)† ≫ p x) ▷ M = f) :
    normSq a' f = ∑ x, normSq a' (f ≫ (p x)† ▷ M) := by
  have h : traceForm a' f f = traceForm a' f (f ≫ (∑ x, (p x)† ≫ p x) ▷ M) := by rw [hf]
  rw [normSq, h, sum_whiskerRight, Preadditive.comp_sum, traceForm_sum_right, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [normSq, traceForm_comp_left]
  simp

variable (p p' k d d') in
open Classical in
/-- The gate of a matching: the copy `p x` goes to the copy `p' y` with the same data. -/
private noncomputable abbrev matchGate : W ⟶ W :=
  ∑ x, ∑ y, if d' y = d x then (p x)† ≫ k ≫ p' y else 0

open Classical in
private theorem copy_comp_matchGate (hp : IsObjectCopies p) (x : S) :
    p x ≫ matchGate p p' k d d' = ∑ y, if d' y = d x then k ≫ p' y else 0 := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single x (fun x' _ hx ↦ ?_) (by simp)]
  · rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · rw [← Category.assoc, hp.1, Category.id_comp]
    · simp
  · rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs
    · rw [← Category.assoc, hp.2 x x' hx.symm, Limits.zero_comp]
    · simp

open Classical in
/-- The adjoint of the gate is the gate of the reversed matching. -/
private theorem dagger_matchGate : (matchGate p p' k d d')† = matchGate p' p (k†) d' d := by
  simp only [DaggerCategory.dagger_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : d' y = d x <;> simp [h, Ne.symm, eq_comm]

open Classical in
private theorem matchGate_comp_dagger (hp' : IsObjectCopies p') (y : S') :
    matchGate p p' k d d' ≫ (p' y)† = ∑ x, if d' y = d x then (p x)† ≫ k else 0 := by
  apply DaggerCategory.dagger_injective
  rw [DaggerCategory.dagger_comp, dagger_matchGate, DaggerCategory.dagger_dagger,
    copy_comp_matchGate hp', DaggerCategory.dagger_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : d' y = d x <;> simp [h, eq_comm]

private theorem copy_comp_proj (hp : IsObjectCopies p) (x : S) :
    p x ≫ ∑ x', (p x')† ≫ p x' = p x := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single x (fun x' _ hx ↦ ?_) (by simp)]
  · rw [← Category.assoc, hp.1, Category.id_comp]
  · rw [← Category.assoc, hp.2 x x' hx.symm, Limits.zero_comp]

private theorem matchGate_comp_proj (hp' : IsObjectCopies p') :
    matchGate p p' k d d' ≫ ∑ y, (p' y)† ≫ p' y = matchGate p p' k d d' := by
  simp only [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs
  · rw [Category.assoc, Category.assoc, copy_comp_proj hp']
  · simp

open Classical in
/-- The component of the pair `(g, -t f)` in the row of the copy `x`. -/
private noncomputable abbrev rowPart (p : S → (P ⟶ W)) (p' : S' → (P' ⟶ W)) (k : P ⟶ P') (d : S → D)
    (d' : S' → D) (f g : a ⟶ W ⊗ M) (t : ℂ) (x : S) : a ⟶ P' ⊗ M :=
  g ≫ (∑ y, if d' y = d x then (p' y)† else 0) ▷ M - t • f ≫ ((p x)† ≫ k) ▷ M

/-- The rows of a full matching. -/
private theorem sum_rowPart (hp' : IsObjectCopies p') (hd : d.Injective)
    (hd' : d'.Injective) (h : ∀ x, ∃ y, d' y = d x) (h' : ∀ y, ∃ x, d' y = d x) {f g : a ⟶ W ⊗ M}
    (hg : g ≫ (∑ y, (p' y)† ≫ p' y) ▷ M = g) (t : ℂ) :
    ∑ x, normSq a' (rowPart M p p' k d d' f g t x) =
      normSq a' (g - t • f ≫ matchGate p p' k d d' ▷ M) := by
  classical
  choose τ hτ using h
  have hb : τ.Bijective := by
    refine ⟨fun x x' hx ↦ hd ?_, fun y ↦ ?_⟩
    · rw [← hτ, ← hτ, hx]
    · obtain ⟨x, hx⟩ := h' y
      exact ⟨x, hd' ((hτ x).trans hx.symm)⟩
  rw [normSq_eq_sum a' M (p := p') (f := g - t • f ≫ matchGate p p' k d d' ▷ M), ← hb.sum_comp]
  · refine Finset.sum_congr rfl fun x _ ↦ congrArg (normSq a') ?_
    have h₁ : (∑ y, if d' y = d x then (p' y)† else 0) = (p' (τ x))† := by
      rw [Finset.sum_eq_single (τ x) (fun y _ hy ↦ if_neg fun e ↦ hy (hd' (e.trans (hτ x).symm)))
        (by simp), if_pos (hτ x)]
    have h₂ : (∑ x', if d' (τ x) = d x' then (p x')† ≫ k else 0) = (p x)† ≫ k := by
      rw [Finset.sum_eq_single x (fun x' _ hx ↦ if_neg fun e ↦ hx (hd (e.symm.trans (hτ x))))
        (by simp), if_pos (hτ x)]
    rw [rowPart, h₁, Preadditive.sub_comp, Linear.smul_comp, Category.assoc, ← comp_whiskerRight,
      matchGate_comp_dagger hp', h₂]
  · rw [Preadditive.sub_comp, Linear.smul_comp, Category.assoc, ← comp_whiskerRight,
      matchGate_comp_proj hp', hg]

/-- The gate of a full matching preserves the norm. -/
private theorem normSq_comp_matchGate (hp' : IsObjectCopies p') (hk : k ≫ k† = 𝟙 P)
    (hd : d.Injective) (hd' : d'.Injective) (h : ∀ x, ∃ y, d' y = d x) (h' : ∀ y, ∃ x, d' y = d x)
    {f : a ⟶ W ⊗ M} (hf : f ≫ (∑ x, (p x)† ≫ p x) ▷ M = f) :
    normSq a' (f ≫ matchGate p p' k d d' ▷ M) = normSq a' f := by
  have e := sum_rowPart a' M (k := k) hp' hd hd' h h' (f := f) (g := 0) (by simp) (-1)
  simp only [rowPart, Limits.zero_comp, zero_sub, neg_smul, one_smul, neg_neg, comp_whiskerRight] at e
  rw [← e, normSq_eq_sum a' M hf]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Category.assoc, normSq_whiskerRight_comp a' hk]

/-- The rows of a matching of all target copies, with a unitary `k`. -/
private theorem sum_rowPart_dagger (hp : IsObjectCopies p) (hk : k ≫ k† = 𝟙 P)
    (hk' : k† ≫ k = 𝟙 P') {f g : a ⟶ W ⊗ M}
    (hf : f ≫ (∑ x, (p x)† ≫ p x) ▷ M = f) (t : ℂ) :
    ∑ x, normSq a' (rowPart M p p' k d d' f g t x) =
      normSq a' (g ≫ (matchGate p p' k d d')† ▷ M - t • f) := by
  classical
  rw [normSq_eq_sum a' M (p := p)]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← normSq_whiskerRight_comp a' (k := k†) (by simpa using hk') (rowPart M p p' k d d' f g t x)]
    refine congrArg (normSq a') ?_
    rw [rowPart, Preadditive.sub_comp, Preadditive.sub_comp, Linear.smul_comp, Linear.smul_comp,
      Category.assoc, Category.assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
      ← comp_whiskerRight, dagger_matchGate, matchGate_comp_dagger hp, Category.assoc, hk,
      Category.comp_id, Preadditive.sum_comp]
    congr 3
    refine congrArg (· ▷ M) (Finset.sum_congr rfl fun y _ ↦ ?_)
    by_cases h : d' y = d x <;> simp [h, eq_comm]
  · rw [Preadditive.sub_comp, Linear.smul_comp, Category.assoc, ← comp_whiskerRight,
      dagger_matchGate, matchGate_comp_proj hp, hf]

/-- The adjoint gate preserves the norm if all target copies are matched. -/
private theorem normSq_comp_matchGate_dagger (hp : IsObjectCopies p)
    (hk' : k† ≫ k = 𝟙 P') (hd : d.Injective) (hd' : d'.Injective)
    (h' : ∀ y, ∃ x, d' y = d x) {g : a ⟶ W ⊗ M} (hg : g ≫ (∑ y, (p' y)† ≫ p' y) ▷ M = g) :
    normSq a' (g ≫ (matchGate p p' k d d')† ▷ M) = normSq a' g := by
  classical
  choose σ hσ using h'
  have hσi : σ.Injective := fun y y' e ↦ hd' (by rw [hσ, hσ, e])
  have key (x : S) : g ≫ (matchGate p p' k d d')† ▷ M ≫ (p x)† ▷ M =
      g ≫ (∑ y, if d x = d' y then (p' y)† ≫ k† else 0) ▷ M := by
    rw [← comp_whiskerRight, dagger_matchGate, matchGate_comp_dagger hp]
  rw [normSq_eq_sum a' M (p := p), normSq_eq_sum a' M hg]
  · symm
    refine Finset.sum_of_injOn σ hσi.injOn (by simp) (fun x _ hx ↦ ?_) fun y _ ↦ ?_
    · rw [Category.assoc, key, Finset.sum_eq_zero fun y _ ↦ if_neg fun e ↦ ?_]
      · simp [normSq, traceForm, trace]
      · exact hx ⟨y, by simp, hd (by rw [← hσ, e])⟩
    · rw [Category.assoc, key, Finset.sum_eq_single y
        (fun y' _ hy ↦ if_neg fun e ↦ hy (hd' (by rw [← e, hσ]))) (by simp), if_pos (hσ y).symm,
        comp_whiskerRight, ← Category.assoc, normSq_whiskerRight_comp a' (by simpa using hk')]
  · rw [Category.assoc, ← comp_whiskerRight, dagger_matchGate, matchGate_comp_proj hp]

end Core

end CategoryTheory
