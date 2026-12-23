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

section Gate

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] {W P P' : C}
  {S S' D : Type*} [Fintype S] [Fintype S'] [DecidableEq D] {p : S → (P ⟶ W)}
  {p' : S' → (P' ⟶ W)} {k : P ⟶ P'} {d : S → D} {d' : S' → D}

variable (p p' k d d') in
/-- The gate of a matching: the copy `p x` goes to the copy `p' y` with the same data. -/
private noncomputable abbrev matchGate : W ⟶ W :=
  ∑ x, ∑ y, if d' y = d x then (p x)† ≫ k ≫ p' y else 0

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

variable [DaggerPreadditive C]

private theorem dagger_ite {X Y : C} (q : Prop) [Decidable q] (f : X ⟶ Y) :
    (if q then f else 0)† = if q then f† else 0 := by
  split_ifs <;> simp

/-- The adjoint of the gate is the gate of the reversed matching. -/
private theorem dagger_matchGate : (matchGate p p' k d d')† = matchGate p' p (k†) d' d := by
  simp only [DaggerCategory.dagger_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [dagger_ite, eq_comm (a := d x) (b := d' y)]
  simp

omit [DaggerPreadditive C] in
/-- If the data determine the copy of the target, the gate of a matching has one term on a copy of
the source. -/
theorem copy_comp_matching (hp : IsObjectCopies p) (hd' : d'.Injective) {x : S} {y : S'}
    (hxy : d' y = d x) :
    p x ≫ (∑ x, ∑ y, if d' y = d x then (p x)† ≫ k ≫ p' y else 0) = k ≫ p' y := by
  rw [copy_comp_matchGate hp, Finset.sum_eq_single y
    (fun y' _ hy ↦ ite_eq_right fun e ↦ hy (hd' (e.trans hxy.symm))) (by simp), ite_eq_left hxy]

/-- If the data determine the copy of the source, the adjoint of the gate of a matching has one term
on a copy of the target. -/
theorem copy_comp_dagger_matching (hp' : IsObjectCopies p') (hd : d.Injective) {x : S} {y : S'}
    (hxy : d x = d' y) :
    p' y ≫ (∑ x, ∑ y, if d' y = d x then (p x)† ≫ k ≫ p' y else 0)† = k† ≫ p x := by
  rw [dagger_matchGate]
  exact copy_comp_matching hp' hd hxy

private theorem matchGate_comp_dagger (hp' : IsObjectCopies p') (y : S') :
    matchGate p p' k d d' ≫ (p' y)† = ∑ x, if d' y = d x then (p x)† ≫ k else 0 := by
  apply DaggerCategory.dagger_injective
  rw [DaggerCategory.dagger_comp, dagger_matchGate, DaggerCategory.dagger_dagger,
    copy_comp_matchGate hp', DaggerCategory.dagger_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [dagger_ite, eq_comm (a := d x) (b := d' y)]
  simp

end Gate

section Core

variable {a : C} (a' : C) [ExactPairing a a'] {W P P' : C} (M : C) {S S' D : Type*} [Fintype S]
  [Fintype S'] [DecidableEq D] {p : S → (P ⟶ W)} {p' : S' → (P' ⟶ W)} {k : P ⟶ P'}
  {d : S → D} {d' : S' → D}

/-- The norm by the components on orthonormal copies. -/
private theorem normSq_eq_sum {f : a ⟶ W ⊗ M} (hf : f ≫ (∑ x, (p x)† ≫ p x) ▷ M = f) :
    normSq a' f = ∑ x, normSq a' (f ≫ (p x)† ▷ M) := by
  have h : traceForm a' f f = traceForm a' f (f ≫ (∑ x, (p x)† ≫ p x) ▷ M) := by rw [hf]
  rw [normSq, h, sum_whiskerRight, Preadditive.comp_sum, traceForm_sum_right, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [normSq, traceForm_comp_left]
  simp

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
  choose τ hτ using h
  have hb : τ.Bijective := by
    refine ⟨fun x x' hx ↦ hd ?_, fun y ↦ ?_⟩
    · rw [← hτ, ← hτ, hx]
    · obtain ⟨x, hx⟩ := h' y
      exact ⟨x, hd' ((hτ x).trans hx.symm)⟩
  rw [normSq_eq_sum a' M (p := p') (f := g - t • f ≫ matchGate p p' k d d' ▷ M), ← hb.sum_comp]
  · refine Finset.sum_congr rfl fun x _ ↦ congrArg (normSq a') ?_
    have h₁ : (∑ y, if d' y = d x then (p' y)† else 0) = (p' (τ x))† := by
      rw [Finset.sum_eq_single (τ x) (fun y _ hy ↦
        ite_eq_right fun e ↦ hy (hd' (e.trans (hτ x).symm)))
        (by simp), ite_eq_left (hτ x)]
    have h₂ : (∑ x', if d' (τ x) = d x' then (p x')† ≫ k else 0) = (p x)† ≫ k := by
      rw [Finset.sum_eq_single x (fun x' _ hx ↦ ite_eq_right fun e ↦ hx (hd (e.symm.trans (hτ x))))
        (by simp), ite_eq_left (hτ x)]
    rw [rowPart, h₁, Preadditive.sub_comp, Linear.smul_comp, Category.assoc, ← comp_whiskerRight,
      matchGate_comp_dagger hp', h₂]
  · rw [Preadditive.sub_comp, Linear.smul_comp, Category.assoc, ← comp_whiskerRight,
      matchGate_comp_proj hp', hg]

/-- The gate of a full matching preserves the norm. -/
private theorem normSq_comp_matchGate (hp' : IsObjectCopies p') (hk : k ≫ k† = 𝟙 P)
    (hd : d.Injective) (hd' : d'.Injective) (h : ∀ x, ∃ y, d' y = d x) (h' : ∀ y, ∃ x, d' y = d x)
    {f : a ⟶ W ⊗ M} (hf : f ≫ (∑ x, (p x)† ≫ p x) ▷ M = f) :
    normSq a' (f ≫ matchGate p p' k d d' ▷ M) = normSq a' f := by
  have e := sum_rowPart a' M (p := p) (k := k) hp' hd hd' h h' (f := f) (g := 0) (by simp) (-1)
  simp only [rowPart, Limits.zero_comp, zero_sub, neg_smul, one_smul, neg_neg,
    comp_whiskerRight] at e
  rw [← e, normSq_eq_sum a' M hf]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Category.assoc, normSq_whiskerRight_comp a' hk]

/-- The rows of a matching of all target copies, with a unitary `k`. -/
private theorem sum_rowPart_dagger (hp : IsObjectCopies p) (hk : k ≫ k† = 𝟙 P)
    (hk' : k† ≫ k = 𝟙 P') {f g : a ⟶ W ⊗ M}
    (hf : f ≫ (∑ x, (p x)† ≫ p x) ▷ M = f) (t : ℂ) :
    ∑ x, normSq a' (rowPart M p p' k d d' f g t x) =
      normSq a' (g ≫ (matchGate p p' k d d')† ▷ M - t • f) := by
  rw [normSq_eq_sum a' M (p := p)]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← normSq_whiskerRight_comp a' (k := k†) (by simpa using hk')
      (rowPart M p p' k d d' f g t x)]
    refine congrArg (normSq a') ?_
    rw [rowPart, Preadditive.sub_comp, Preadditive.sub_comp, Linear.smul_comp, Linear.smul_comp,
      Category.assoc, Category.assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
      ← comp_whiskerRight, dagger_matchGate, matchGate_comp_dagger hp, Category.assoc, hk,
      Category.comp_id, Preadditive.sum_comp]
    congr 3
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [eq_comm (a := d x) (b := d' y)]
    split_ifs <;> simp
  · rw [Preadditive.sub_comp, Linear.smul_comp, Category.assoc, ← comp_whiskerRight,
      dagger_matchGate, matchGate_comp_proj hp, hf]

/-- The adjoint gate preserves the norm if all target copies are matched. -/
private theorem normSq_comp_matchGate_dagger (hp : IsObjectCopies p)
    (hk' : k† ≫ k = 𝟙 P') (hd : d.Injective) (hd' : d'.Injective)
    (h' : ∀ y, ∃ x, d' y = d x) {g : a ⟶ W ⊗ M} (hg : g ≫ (∑ y, (p' y)† ≫ p' y) ▷ M = g) :
    normSq a' (g ≫ (matchGate p p' k d d')† ▷ M) = normSq a' g := by
  choose σ hσ using h'
  have hσi : σ.Injective := fun y y' e ↦ hd' (by rw [hσ, hσ, e])
  have key (x : S) : g ≫ (matchGate p p' k d d')† ▷ M ≫ (p x)† ▷ M =
      g ≫ (∑ y, if d x = d' y then (p' y)† ≫ k† else 0) ▷ M := by
    rw [← comp_whiskerRight, dagger_matchGate, matchGate_comp_dagger hp]
  rw [normSq_eq_sum a' M (p := p), normSq_eq_sum a' M hg]
  · symm
    refine Finset.sum_of_injOn σ hσi.injOn (by simp) (fun x _ hx ↦ ?_) fun y _ ↦ ?_
    · rw [Category.assoc, key, Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun e ↦ ?_]
      · simp [normSq, traceForm, trace]
      · exact hx ⟨y, by simp, hd (by rw [← hσ, e])⟩
    · rw [Category.assoc, key, Finset.sum_eq_single y
        (fun y' _ hy ↦ ite_eq_right fun e ↦ hy (hd' (by rw [← e, hσ]))) (by simp),
        ite_eq_left (hσ y).symm, comp_whiskerRight, ← Category.assoc,
        normSq_whiskerRight_comp a' (k := k†) (by simpa using hk')]
  · rw [Category.assoc, ← comp_whiskerRight, dagger_matchGate, matchGate_comp_proj hp]

end Core

namespace Center

section Ring

variable (z : Center C) (a' X X' : C) [ExactPairing z.1 a'] [ExactPairing X X'] {n R : ℕ}
  (h : 2 ≤ n * R) (hN : 2 + (n * R - 2) = n * R) (j : ℤ)

private theorem traceForm_ringRotation_zpow [IsStandard z.1 a'] [IsStandard X X']
    (hz : z.2.IsUnitary) (N : ℕ) (f g : z.1 ⟶ tensorPow X N) :
    traceForm a' ((ringRotation z X X' N ^ j) f) ((ringRotation z X X' N ^ j) g) =
      traceForm a' f g := by
  induction j using Int.induction_on generalizing f g with
  | zero => rfl
  | succ j ih =>
    rw [zpow_add_one, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      traceForm_ringRotation z hz]
  | pred j ih =>
    rw [zpow_sub_one, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      ← traceForm_ringRotation z hz a' X X']
    exact congrArg₂ _ ((ringRotation z X X' N).apply_symm_apply f)
      ((ringRotation z X X' N).apply_symm_apply g)

/-- The state turned back by `j` cells and cut after two cells. -/
private noncomputable def cutPair :
    (z.1 ⟶ tensorPow X (n * R)) →ₗ[ℂ] (z.1 ⟶ tensorPow X 2 ⊗ tensorPow X (n * R - 2)) :=
  Linear.rightComp ℂ z.1 (tensorPowIso X hN).inv ∘ₗ
    (ringRotation z X X' (n * R) ^ (-j)).toLinearMap

private theorem cutPair_zpow (f : z.1 ⟶ tensorPow X 2 ⊗ tensorPow X (n * R - 2)) :
    cutPair z X X' hN j ((ringRotation z X X' (n * R) ^ j)
      (f ≫ (tensorPowIso X hN).hom)) = f := by
  change (ringRotation z X X' (n * R) ^ (-j)) ((ringRotation z X X' (n * R) ^ j) _) ≫ _ = f
  rw [← mul_apply_eq_comp, ← zpow_add, neg_add_cancel, zpow_zero, one_apply_eq_self]
  simp

private theorem arcOp_eq (T : tensorPow X 2 ⟶ tensorPow X 2) (f : z.1 ⟶ tensorPow X (n * R)) :
    arcOp z X X' hN j T f =
      (ringRotation z X X' (n * R) ^ j) ((cutPair z X X' hN j f ≫ T ▷ tensorPow X (n * R - 2)) ≫
        (tensorPowIso X hN).hom) := by
  rw [arcOp_apply]
  simp [cutPair]

private theorem cutPair_arcOp (T : tensorPow X 2 ⟶ tensorPow X 2)
    (f : z.1 ⟶ tensorPow X (n * R)) :
    cutPair z X X' hN j (arcOp z X X' hN j T f) =
      cutPair z X X' hN j f ≫ T ▷ tensorPow X (n * R - 2) := by
  rw [arcOp_eq, cutPair_zpow]

private theorem readPair_eq {Z : C} (g : tensorPow X 2 ⟶ Z) (ψ : RingSpace z a' X (n * R)) :
    readPair z a' X X' h j g ψ = cutPair z X X' hN j ψ ≫ g ▷ tensorPow X (n * R - 2) :=
  (Category.assoc _ _ _).symm

private theorem normSq_cutPair [IsStandard z.1 a'] [IsStandard X X'] (hz : z.2.IsUnitary)
    (ψ : RingSpace z a' X (n * R)) : normSq a' (cutPair z X X' hN j ψ) = ‖ψ‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ]
  exact congrArg Complex.re ((traceForm_comp_hom a' (tensorPowIso_isUnitary X _).symm _ _).trans
    (traceForm_ringRotation_zpow z a' X X' (-j) hz (n * R) ψ ψ))

private theorem homSpace_norm_sq {Y : C} (f : HomSpace z.1 a' Y) : ‖f‖ ^ 2 = normSq a' f :=
  @norm_sq_eq_re_inner ℂ _ _ _ _ f

variable {P P' : C} {S S' D O : Type*} [Fintype S] [Fintype S'] [DecidableEq D]
  {p : S → (P ⟶ tensorPow X 2)} {p' : S' → (P' ⟶ tensorPow X 2)} {k : P ⟶ P'}
  {d : S → D} {d' : S' → D} {B : O → C}
  (r : ∀ c, B c ⟶ tensorPow X (n * R - 2))

variable (p) in
/-- The states with a copy `p x` at the cells `j`, `j + 1` and a word `r c` on the other cells. -/
private noncomputable abbrev pairSector : Submodule ℂ (RingSpace z a' X (n * R)) :=
  Submodule.span ℂ {ψ | ∃ x c, ∃ f : z.1 ⟶ P ⊗ B c, ψ = (ringRotation z X X' (n * R) ^ j)
    ((f ≫ (p x ⊗ₘ r c)) ≫ (tensorPowIso X hN).hom)}

private theorem cutPair_comp_proj (hp : IsObjectCopies p) {ψ : RingSpace z a' X (n * R)}
    (hψ : ψ ∈ pairSector z a' X X' hN j p r) :
    cutPair z X X' hN j ψ ≫ (∑ x, (p x)† ≫ p x) ▷ tensorPow X (n * R - 2) =
      cutPair z X X' hN j ψ := by
  let E : Submodule ℂ (RingSpace z a' X (n * R)) := LinearMap.eqLocus
    (Linear.rightComp ℂ z.1 ((∑ x, (p x)† ≫ p x) ▷ tensorPow X (n * R - 2)) ∘ₗ cutPair z X X' hN j)
    (cutPair z X X' hN j)
  refine (Submodule.span_le (p := E)).2 ?_ hψ
  rintro _ ⟨x, c, f, rfl⟩
  change cutPair z X X' hN j _ ≫ _ = cutPair z X X' hN j _
  rw [cutPair_zpow, Category.assoc, tensorHom_comp_whiskerRight, copy_comp_proj hp]

private theorem ringOp_matchGate_mem (hp : IsObjectCopies p) (ψ : RingSpace z a' X (n * R))
    (hψ : ψ ∈ pairSector z a' X X' hN j p r) :
    ringOp a' (arcOp z X X' hN j (matchGate p p' k d d')) ψ ∈
      pairSector z a' X X' hN j p' r := by
  refine (Submodule.span_le (p := (pairSector z a' X X' hN j p' r).comap (ringOp a' (arcOp z X X'
    hN j (matchGate p p' k d d'))).toLinearMap)).2 ?_ hψ
  rintro _ ⟨x, c, f, rfl⟩
  have e : f ≫ (p x ⊗ₘ r c) ≫ matchGate p p' k d d' ▷ tensorPow X (n * R - 2) =
      ∑ y, if d' y = d x then (f ≫ k ▷ B c) ≫ (p' y ⊗ₘ r c) else 0 := by
    rw [tensorHom_comp_whiskerRight, copy_comp_matchGate hp, sum_tensor, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · rw [Category.assoc, whiskerRight_comp_tensorHom]
    · simp [tensorHom_def]
  change arcOp z X X' hN j _ _ ∈ pairSector z a' X X' hN j p' r
  rw [arcOp_eq z X X' hN, cutPair_zpow, Category.assoc f, e, Preadditive.sum_comp, map_sum]
  refine Submodule.sum_mem (pairSector z a' X X' hN j p' r) fun y _ ↦ ?_
  split_ifs
  · exact Submodule.subset_span ⟨y, c, f ≫ k ▷ B c, rfl⟩
  · rw [Limits.zero_comp, map_zero]
    exact Submodule.zero_mem (pairSector z a' X X' hN j p' r)

private theorem sum_readPair (φ ψ : RingSpace z a' X (n * R)) (t : ℂ) :
    ∑ x, ‖readPair z a' X X' h j (∑ y, if d' y = d x then (p' y)† else 0) φ -
      t • readPair z a' X X' h j ((p x)† ≫ k) ψ‖ ^ 2 =
    ∑ x, normSq a' (rowPart (tensorPow X (n * R - 2)) p p' k d d' (cutPair z X X' hN j ψ)
      (cutPair z X X' hN j φ) t x) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [homSpace_norm_sq, readPair_eq, readPair_eq]
  rfl

variable [IsStandard z.1 a'] [IsStandard X X'] (hz : z.2.IsUnitary)
  {K K' : Submodule ℂ (RingSpace z a' X (n * R))}
  (hK : K = Submodule.span ℂ {ψ : RingSpace z a' X (n * R) | ∃ x c, ∃ f : z.1 ⟶ P ⊗ B c,
    ψ = (ringRotation z X X' (n * R) ^ j)
      ((f ≫ (p x ⊗ₘ r c)) ≫ (tensorPowIso X hN).hom)})
  (hK' : K' = Submodule.span ℂ {ψ : RingSpace z a' X (n * R) | ∃ y c, ∃ f : z.1 ⟶ P' ⊗ B c,
    ψ = (ringRotation z X X' (n * R) ^ j)
      ((f ≫ (p' y ⊗ₘ r c)) ≫ (tensorPowIso X hN).hom)})
  (hp : IsObjectCopies p) (hp' : IsObjectCopies p') (hk : k ≫ k† = 𝟙 P) (hd : d.Injective)
  (hd' : d'.Injective)

include hz hK hK' hp hp' hk hd hd'

/-- Let `K` and `K'` be spanned by the states with a copy `p x` or `p' y` at the cells `j`, `j + 1`
and a word `r c` on the other cells. If every copy is matched with one copy of the other family and
`k` is an isometry, the gate of the matching at the cell `j` is an isometry from `K` to `K'`, and
the rows measure the distance of its graph. Auxiliary to `module: sector-clock-moves.rows_probe`. -/
theorem exists_isometry_of_matching (hdd' : ∀ x, ∃ y, d' y = d x) (hd'd : ∀ y, ∃ x, d' y = d x) :
    ∃ G : K →ₗᵢ[ℂ] K',
      (∀ ψ, (G ψ : RingSpace z a' X (n * R)) =
        arcOp z X X' hN j
          (∑ x, ∑ y, if d' y = d x then (p x)† ≫ k ≫ p' y else 0)
          (ψ : RingSpace z a' X (n * R))) ∧
      ∀ (ψ : K) (φ : K') (t : ℂ),
        ∑ x, ‖readPair z a' X X' h j (∑ y, if d' y = d x then (p' y)† else 0) φ -
          t • readPair z a' X X' h j ((p x)† ≫ k) ψ‖ ^ 2 = ‖φ - t • G ψ‖ ^ 2 := by
  subst hK hK'
  let T := ringOp a' (arcOp z X X' hN j (matchGate p p' k d d'))
  let G := T.toLinearMap.restrict
    (ringOp_matchGate_mem z a' X X' hN j (p' := p') (k := k) (d := d) (d' := d') r hp)
  refine ⟨⟨G, fun ψ ↦ ?_⟩, fun ψ ↦ rfl, fun ψ φ t ↦ ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖T ψ‖ ^ 2 = ‖(ψ : RingSpace z a' X (n * R))‖ ^ 2
    rw [← normSq_cutPair z a' X X' hN j hz, ← normSq_cutPair z a' X X' hN j hz]
    refine (congrArg (normSq a') (cutPair_arcOp z X X' hN j _ _)).trans ?_
    exact normSq_comp_matchGate a' _ hp' hk hd hd' hdd' hd'd
      (cutPair_comp_proj z a' X X' hN j r hp ψ.2)
  · rw [sum_readPair z a' X X' h hN, sum_rowPart a' _ hp' hd hd' hdd' hd'd
      (cutPair_comp_proj z a' X X' hN j r hp' φ.2)]
    change _ = ‖(φ : RingSpace z a' X (n * R)) - t • T ψ‖ ^ 2
    rw [← normSq_cutPair z a' X X' hN j hz]
    refine congrArg (normSq a') (Eq.trans ?_ (map_sub (cutPair z X X' hN j) _ _).symm)
    refine congrArg (_ - ·) (Eq.trans ?_ (map_smul (cutPair z X X' hN j) _ _).symm)
    exact congrArg (t • ·) (cutPair_arcOp z X X' hN j _ _).symm

/-- As `exists_isometry_of_matching`, but `k` is unitary and only the copies `p' y` are all matched.
Then the adjoint of the gate is an isometry from `K'` to `K`, and the rows measure the distance of
its graph. Auxiliary to `module: sector-clock-moves.rows_collect`. -/
theorem exists_isometry_of_matching_dagger (hk' : k† ≫ k = 𝟙 P') (hd'd : ∀ y, ∃ x, d' y = d x) :
    ∃ G : K' →ₗᵢ[ℂ] K,
      (∀ φ, (G φ : RingSpace z a' X (n * R)) =
        arcOp z X X' hN j
          (∑ x, ∑ y, if d' y = d x then (p x)† ≫ k ≫ p' y else 0)†
          (φ : RingSpace z a' X (n * R))) ∧
      ∀ (ψ : K) (φ : K') (t : ℂ),
        ∑ x, ‖readPair z a' X X' h j (∑ y, if d' y = d x then (p' y)† else 0) φ -
          t • readPair z a' X X' h j ((p x)† ≫ k) ψ‖ ^ 2 = ‖G φ - t • ψ‖ ^ 2 := by
  subst hK hK'
  let T := ringOp a' (arcOp z X X' hN j (matchGate p p' k d d')†)
  have hT (φ : RingSpace z a' X (n * R)) (hφ : φ ∈ pairSector z a' X X' hN j p' r) :
      T φ ∈ pairSector z a' X X' hN j p r := by
    have := ringOp_matchGate_mem z a' X X' hN j (p := p') (p' := p) (k := k†) (d := d') (d' := d) r
      hp' φ hφ
    rwa [← dagger_matchGate] at this
  let G := T.toLinearMap.restrict hT
  refine ⟨⟨G, fun φ ↦ ?_⟩, fun φ ↦ rfl, fun ψ φ t ↦ ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖T φ‖ ^ 2 = ‖(φ : RingSpace z a' X (n * R))‖ ^ 2
    rw [← normSq_cutPair z a' X X' hN j hz, ← normSq_cutPair z a' X X' hN j hz]
    refine (congrArg (normSq a') (cutPair_arcOp z X X' hN j _ _)).trans ?_
    exact normSq_comp_matchGate_dagger a' _ hp hk' hd hd' hd'd
      (cutPair_comp_proj z a' X X' hN j r hp' φ.2)
  · rw [sum_readPair z a' X X' h hN, sum_rowPart_dagger a' _ hp hk hk'
      (cutPair_comp_proj z a' X X' hN j r hp ψ.2)]
    change _ = ‖T φ - t • (ψ : RingSpace z a' X (n * R))‖ ^ 2
    rw [← normSq_cutPair z a' X X' hN j hz]
    refine congrArg (normSq a') (Eq.trans ?_ (map_sub (cutPair z X X' hN j) _ _).symm)
    refine congrArg₂ (· - ·) (cutPair_arcOp z X X' hN j _ _).symm ?_
    exact (map_smul (cutPair z X X' hN j) _ _).symm

end Ring

end Center

end CategoryTheory
