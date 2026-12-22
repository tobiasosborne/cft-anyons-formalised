/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockSelector
public import CftAnyons.ForMathlib.FinRotate
public import CftAnyons.Results.Carrier.SectorClockForm.Arc
public import CftAnyons.Results.Carrier.SectorClockForm.Window

/-!
# The selector with charged letters on the word sectors

Module `sector-clock-form`, steps ⟨1⟩9 to ⟨1⟩14. On the sectors of the clock words the sum of the
selector gates over the ring is the clock selector of the rows `rowSource` and `rowTarget`.

The reading of a row gate at a cell is the sum of the rows of the move edges of its kind at this
cell. The source words of two such edges differ outside the two cells, so their rows are orthogonal
and the square of the reading is the sum of the squares of the rows.
-/

@[expose] public section

universe v u

noncomputable section

namespace CftAnyons

/-- The number of violations, summed over the cells. `module: sector-clock-form.form` -/
theorem violationCount_eq_sum {Q : Type*} {n : ℕ} (w : Fin n → ClockLetter Q n)
    [DecidablePred fun j ↦ (w j).Adj (w (finRotate n j))] :
    violationCount w = ∑ j, if (w j).Adj (w (finRotate n j)) then 0 else 1 := by
  rw [violationCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [ite_not]

namespace MoveEdge

variable {Q : Type*} {n R : ℕ}

/-- The weight of a move edge is that of its kind. `module: sector-clock-form.form` -/
theorem weight_eq_kind_weight (δ : ℝ) (e : MoveEdge Q (n * R)) :
    e.weight δ = e.kind.weight δ := by
  have h := congrArg Prod.fst e.kind_src
  rw [weight, show e.1.1 e.1.2.1 = e.kind.src.1 from h.symm]
  cases e.kind <;> rfl

/-- A move edge is determined by its cell, its kind and its source word.
`module: sector-clock-form.form` -/
theorem ext_src {e e' : MoveEdge Q (n * R)} (hj : e.1.2.1 = e'.1.2.1) (hk : e.kind = e'.kind)
    (hs : e.src = e'.src) : e = e' :=
  Subtype.ext (Prod.ext hs (Prod.ext hj (by rw [← kind_tgt, ← kind_tgt, hk])))

/-- A move edge is determined by its cell, its kind and its target word.
`module: sector-clock-form.form` -/
theorem ext_tgt {e e' : MoveEdge Q (n * R)} (hj : e.1.2.1 = e'.1.2.1) (hk : e.kind = e'.kind)
    (ht : e.tgt = e'.tgt) : e = e' :=
  ext_src hj hk <| by
    rw [← e.replacePair_tgt, ← e'.replacePair_tgt, ← kind_src, ← kind_src, hj, hk, ht]

/-- The source and the target word of a move edge agree outside its two cells.
`module: sector-clock-form.form` -/
theorem tgt_apply_of_ne (e : MoveEdge Q (n * R)) {i : Fin (n * R)} (hi : i ≠ e.1.2.1)
    (hi' : i ≠ finRotate _ e.1.2.1) : e.tgt i = e.src i := by
  simp only [tgt, replacePair, src, Function.update_of_ne hi, Function.update_of_ne hi']

/-- The source words of two different move edges of one kind at one cell differ outside the two
cells. `module: sector-clock-form.form` -/
theorem exists_src_ne {e e' : MoveEdge Q (n * R)} (hj : e.1.2.1 = e'.1.2.1)
    (hk : e.kind = e'.kind) (he : e ≠ e') :
    ∃ i, i ≠ e.1.2.1 ∧ i ≠ finRotate _ e.1.2.1 ∧ e.src i ≠ e'.src i := by
  by_contra! hc
  refine he (ext_src hj hk (funext fun i ↦ ?_))
  have hp := e.kind_src.symm.trans ((congrArg ClockMove.src hk).trans e'.kind_src)
  rw [← hj] at hp
  by_cases hi : i = e.1.2.1
  · exact hi ▸ congrArg Prod.fst hp
  by_cases hi' : i = finRotate _ e.1.2.1
  · exact hi' ▸ congrArg Prod.snd hp
  exact hc i hi hi'

variable [Fintype Q] [Fintype (MoveEdge Q (n * R))] {M : Type*} [AddCommMonoid M]

open Classical in
/-- The source words of the move edges of one kind at one cell are the words with the source pair of
this kind, each once. `module: sector-clock-form.form` -/
theorem sum_src (j : Fin (n * R)) (μ : ClockMove Q (n * R))
    (f : (Fin (n * R) → ClockLetter Q (n * R)) → M)
    (hf : ∀ w, (w j, w (finRotate _ j)) ≠ μ.src → f w = 0) :
    ∑ e : MoveEdge Q (n * R) with e.1.2.1 = j ∧ e.kind = μ, f e.src = ∑ w, f w := by
  refine Finset.sum_of_injOn src ?_ (by simp) (fun w _ hw ↦ hf w fun hp ↦ hw ?_) fun _ _ ↦ rfl
  · intro e he e' he'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    exact ext_src (he.1.trans he'.1.symm) (he.2.trans he'.2.symm)
  · let e : MoveEdge Q (n * R) := ⟨(w, j, μ.tgt), (ClockMove.move_iff _ _).2 ⟨μ, hp.symm, rfl⟩⟩
    have hk : e.kind = μ := ClockMove.src_tgt_injective <|
      Prod.ext (e.kind_src.trans hp) e.kind_tgt
    exact ⟨e, by simp [hk, e], rfl⟩

open Classical in
/-- The target words of the move edges of one kind at one cell are the words with the target pair of
this kind, each once. `module: sector-clock-form.form` -/
theorem sum_tgt (h : 2 ≤ n * R) (j : Fin (n * R)) (μ : ClockMove Q (n * R))
    (f : (Fin (n * R) → ClockLetter Q (n * R)) → M)
    (hf : ∀ w, (w j, w (finRotate _ j)) ≠ μ.tgt → f w = 0) :
    ∑ e : MoveEdge Q (n * R) with e.1.2.1 = j ∧ e.kind = μ, f e.tgt = ∑ w, f w := by
  refine Finset.sum_of_injOn tgt ?_ (by simp) (fun w _ hw ↦ hf w fun hp ↦ hw ?_) fun _ _ ↦ rfl
  · intro e he e' he'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    exact ext_tgt (he.1.trans he'.1.symm) (he.2.trans he'.2.symm)
  · have hj : j ≠ finRotate _ j := (finRotate_ne_self h j).symm
    have hs : (replacePair w j μ.src j, replacePair w j μ.src (finRotate _ j)) = μ.src := by
      simp only [replacePair, Function.update_of_ne hj, Function.update_self, Prod.eta]
    let e : MoveEdge Q (n * R) :=
      ⟨(replacePair w j μ.src, j, μ.tgt), (ClockMove.move_iff _ _).2 ⟨μ, hs.symm, rfl⟩⟩
    have hk : e.kind = μ := ClockMove.src_tgt_injective <|
      Prod.ext (e.kind_src.trans hs) e.kind_tgt
    refine ⟨e, by simp [hk, e], funext fun i ↦ ?_⟩
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only at h1 h2
    simp only [tgt, e, replacePair, Function.update_apply]
    split_ifs with h3 h4
    · rw [h3, h2]
    · rw [h4, h1]
    · rfl

omit [Fintype Q] in
open Classical in
/-- Every move edge is counted once in the sum over the cells and the kinds.
`module: sector-clock-form.form` -/
theorem sum_eq_sum_kind [Finite Q] (f : MoveEdge Q (n * R) → M) :
    ∑ e, f e = ∑ j, ∑ μ, ∑ e with e.1.2.1 = j ∧ e.kind = μ, f e := by
  rw [← Fintype.sum_prod_type']
  refine (Finset.sum_fiberwise _ (fun e : MoveEdge Q (n * R) ↦ (e.1.2.1, e.kind)) f).symm.trans ?_
  simp only [Prod.ext_iff]

end MoveEdge

end CftAnyons

namespace CategoryTheory

open MonoidalCategory ExactPairing ContinuousLinearMap CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C] {Q : Type*} [Fintype Q] {T : TrialObjects C Q}
  {n R : ℕ} {V : Type*} [Fintype V] (z : Center C) (a' X X' : C) [ExactPairing z.1 a']
  [ExactPairing X X']

omit [Fintype V] in
/-- The map of the word sectors adds the components. `module: sector-clock-form.form` -/
theorem wordSectorMap_apply (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)
    (ψ : PiLp 2 fun w ↦ wordSector z a' X v w) :
    wordSectorMap z a' X v ψ = ∑ w, (ψ w : RingSpace z a' X (n * R)) := by
  simp [wordSectorMap, sum_apply]

/-- Reading the zero morphism gives zero. `module: sector-clock-form.form` -/
theorem readPair_zero (h : 2 ≤ n * R) (j : ℤ) {Z : C} :
    readPair z a' X X' h j (0 : tensorPow X 2 ⟶ Z) = 0 := by
  rw [← zero_smul ℂ (0 : tensorPow X 2 ⟶ Z), readPair_smul, zero_smul]

/-- Reading is linear in the morphism. `module: sector-clock-form.form` -/
theorem readPair_sum (h : 2 ≤ n * R) (j : ℤ) {Z : C} {ι : Type*} (s : Finset ι)
    (g : ι → (tensorPow X 2 ⟶ Z)) :
    readPair z a' X X' h j (∑ i ∈ s, g i) = ∑ i ∈ s, readPair z a' X X' h j (g i) :=
  map_sum (AddMonoidHom.mk' (readPair z a' X X' h j) (readPair_add z a' X X' h j)) g s

open Classical in
/-- The target part of a row gate. -/
private def rowGateTarget (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)
    (μ : ClockMove Q (n * R))
    (x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget) :
    tensorPow X 2 ⟶ T.obj μ.tgt.1 ⊗ T.obj μ.tgt.2 :=
  ∑ y : Payload n R V μ.tgt.1.forget × Payload n R V μ.tgt.2.forget,
    if pairData y = pairData x then (letterPair (v ⟨μ.tgt.1, y.1⟩) (v ⟨μ.tgt.2, y.2⟩))† else 0

/-- The source part of a row gate, without its weight. -/
private def rowGateSource (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)
    (μ : ClockMove Q (n * R))
    (x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget) :
    tensorPow X 2 ⟶ T.obj μ.tgt.1 ⊗ T.obj μ.tgt.2 :=
  (letterPair (v ⟨μ.src.1, x.1⟩) (v ⟨μ.src.2, x.2⟩))† ≫ T.move μ

/-- The component at the data `x` of the row of a move edge `e`, read at the cell `j` by the gates
of the kind `μ`. It is used when `j` is the cell of `e` and `μ` its kind. -/
private def edgeRow (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R) (δ : ℝ)
    (j : Fin (n * R)) (μ : ClockMove Q (n * R))
    (x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget) (e : MoveEdge Q (n * R)) :
    PiLp 2 (fun w ↦ wordSector z a' X v w) →L[ℂ]
      HomSpace z.1 a' ((T.obj μ.tgt.1 ⊗ T.obj μ.tgt.2) ⊗ tensorPow X (n * R - 2)) :=
  readPair z a' X X' h (j : ℕ) (rowGateTarget X v μ x) ∘L (wordSector z a' X v e.tgt).subtypeL ∘L
      PiLp.proj 2 _ e.tgt -
    (μ.weight δ : ℂ) • (readPair z a' X X' h (j : ℕ) (rowGateSource X v μ x) ∘L
      (wordSector z a' X v e.src).subtypeL ∘L PiLp.proj 2 _ e.src)

omit [Fintype Q] in
private theorem edgeRow_apply (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R)
    (δ : ℝ) (j : Fin (n * R)) (μ : ClockMove Q (n * R))
    (x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget) (e : MoveEdge Q (n * R))
    (ψ : PiLp 2 fun w ↦ wordSector z a' X v w) :
    edgeRow z a' X X' v h δ j μ x e ψ =
      readPair z a' X X' h (j : ℕ) (rowGateTarget X v μ x) (ψ e.tgt) -
        (μ.weight δ : ℂ) • readPair z a' X X' h (j : ℕ) (rowGateSource X v μ x) (ψ e.src) :=
  rfl

/-- The squares of the components of a row add up to the square of the row. -/
private theorem sum_adjoint_edgeRow_comp_self
    (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R) (δ : ℝ)
    (e : MoveEdge Q (n * R)) :
    ∑ x, adjoint (edgeRow z a' X X' v h δ e.1.2.1 e.kind x e) ∘L
        edgeRow z a' X X' v h δ e.1.2.1 e.kind x e =
      adjoint (moveRow δ (rowSource z a' X X' v h) (rowTarget z a' X X' v h) e) ∘L
        moveRow δ (rowSource z a' X X' v h) (rowTarget z a' X X' v h) e := by
  ext ψ : 1
  refine ext_inner_left ℂ fun φ ↦ ?_
  simp only [sum_apply, ContinuousLinearMap.comp_apply, inner_sum, adjoint_inner_right,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun (x : Payload n R V _ × Payload n R V _) _ ↦ ?_
  rw [edgeRow_apply, edgeRow_apply, ← e.weight_eq_kind_weight]
  rfl

section standard

variable {z a' X X'} (hz : z.2.IsUnitary) [IsStandard z.1 a'] [IsStandard X X']
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) (h : 2 ≤ n * R)
include hz hv

open Classical in
/-- Reading a row gate on the word sectors gives the rows of the move edges of its kind at the
cell. -/
private theorem readPair_moveRowGate_comp_wordSectorMap [Fintype (MoveEdge Q (n * R))] (δ : ℝ)
    (j : Fin (n * R)) (μ : ClockMove Q (n * R))
    (x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget) :
    readPair z a' X X' h (j : ℕ) (moveRowGate v δ μ x) ∘L wordSectorMap z a' X v =
      ∑ e : MoveEdge Q (n * R) with e.1.2.1 = j ∧ e.kind = μ,
        edgeRow z a' X X' v h δ j μ x e := by
  ext ψ : 1
  have hg : moveRowGate v δ μ x =
      rowGateTarget X v μ x + (-(μ.weight δ : ℂ)) • rowGateSource X v μ x := by
    rw [neg_smul, ← sub_eq_add_neg]; rfl
  simp only [sum_apply, edgeRow_apply, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [MoveEdge.sum_src j μ
      (fun w ↦ readPair z a' X X' h (j : ℕ) (rowGateSource X v μ x) (ψ w)) fun w hw ↦ ?_,
    MoveEdge.sum_tgt h j μ
      (fun w ↦ readPair z a' X X' h (j : ℕ) (rowGateTarget X v μ x) (ψ w)) fun w hw ↦ ?_,
    ContinuousLinearMap.comp_apply, wordSectorMap_apply, hg, readPair_add,
    readPair_smul, add_apply, smul_apply, map_sum, map_sum, neg_smul, sub_eq_add_neg]
  · rw [rowGateTarget, readPair_sum, sum_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs
    · rw [← Category.comp_id (letterPair _ _)†]
      exact readPair_letterPair_eq_zero z a' X X' hz hv h j hw _ (ψ w).2
    · rw [readPair_zero, zero_apply]
  · exact readPair_letterPair_eq_zero z a' X X' hz hv h j hw _ (ψ w).2

/-- The rows of different move edges of one kind at one cell are orthogonal. -/
private theorem adjoint_edgeRow_comp_eq_zero (δ : ℝ) (j : Fin (n * R)) (μ : ClockMove Q (n * R))
    (x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget) {e e' : MoveEdge Q (n * R)}
    (hj : e.1.2.1 = j) (hj' : e'.1.2.1 = j) (hk : e.kind = μ) (hk' : e'.kind = μ) (he : e ≠ e') :
    adjoint (edgeRow z a' X X' v h δ j μ x e) ∘L edgeRow z a' X X' v h δ j μ x e' = 0 := by
  subst hj
  obtain ⟨i, hi, hi', hs⟩ := MoveEdge.exists_src_ne hj'.symm (hk.trans hk'.symm) he
  have ht := e.tgt_apply_of_ne hi hi'
  have ht' := e'.tgt_apply_of_ne (hj' ▸ hi) (hj' ▸ hi')
  ext ψ : 1
  refine ext_inner_left ℂ fun φ ↦ ?_
  have key {w w'} (hw : w i ≠ w' i) (g g' : tensorPow X 2 ⟶ T.obj μ.tgt.1 ⊗ T.obj μ.tgt.2) :
      ⟪readPair z a' X X' h (e.1.2.1 : ℕ) g (φ w), readPair z a' X X' h (e.1.2.1 : ℕ) g' (ψ w')⟫_ℂ
        = 0 :=
    inner_readPair_eq_zero z a' X X' hz hv h _ hi hi' hw g g' (φ w).2 (ψ w').2
  rw [ContinuousLinearMap.comp_apply, adjoint_inner_right, edgeRow_apply, edgeRow_apply,
    zero_apply, inner_zero_right, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, key (by rwa [ht, ht']),
    key (by rwa [ht]), key (by rwa [ht']), key hs]
  simp

omit [Fintype V] in
/-- The square of a combination of pairs of letters maps the word sectors into their sum. -/
private theorem arcOp_comp_dagger_mem [Finite V] (j : Fin (n * R)) {Z : C}
    {g g' : tensorPow X 2 ⟶ Z}
    (hg : g ∈ Submodule.span ℂ {g | ∃ (a b : SectorLetter Q n R V) (t : T.obj a.1 ⊗ T.obj b.1 ⟶ Z),
      g = (letterPair (v a) (v b))† ≫ t})
    (hg' : g' ∈ Submodule.span ℂ {g | ∃ (a b : SectorLetter Q n R V)
      (t : T.obj a.1 ⊗ T.obj b.1 ⟶ Z), g = (letterPair (v a) (v b))† ≫ t})
    (w : Fin (n * R) → ClockLetter Q (n * R)) (ψ) (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ) (g ≫ g'†)) ψ ∈
      LinearMap.range (wordSectorMap z a' X v).toLinearMap := by
  classical
  have := Fintype.ofFinite V
  let L : (tensorPow X 2 ⟶ tensorPow X 2) →ₗ[ℂ] RingSpace z a' X (n * R) :=
    { toFun := fun S ↦
        ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ) S) ψ
      map_add' := fun S S' ↦ by rw [arcOp_add]; rfl
      map_smul' := fun c S ↦ by rw [arcOp_smul]; rfl }
  suffices g ≫ g'† ∈ Submodule.comap L (LinearMap.range (wordSectorMap z a' X v).toLinearMap) from
    this
  induction hg using Submodule.span_induction with
  | zero => rw [Limits.zero_comp]; exact zero_mem _
  | add g₁ g₂ _ _ h₁ h₂ => rw [Preadditive.add_comp]; exact add_mem h₁ h₂
  | smul c g _ h₁ => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c h₁
  | mem g hg =>
    obtain ⟨a, b, t, rfl⟩ := hg
    induction hg' using Submodule.span_induction with
    | zero => rw [DaggerCategory.dagger_zero, Limits.comp_zero]; exact zero_mem _
    | add g₁ g₂ _ _ h₁ h₂ =>
      rw [DaggerPreadditive.dagger_add, Preadditive.comp_add]
      exact add_mem h₁ h₂
    | smul c g _ h₁ =>
      rw [DaggerLinear.dagger_smul, Linear.comp_smul]
      exact Submodule.smul_mem _ _ h₁
    | mem g hg =>
      obtain ⟨c, d, t', rfl⟩ := hg
      rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger, Category.assoc,
        ← Category.assoc t]
      by_cases hw : (w j, w (finRotate _ j)) = (a.1, b.1)
      · rw [range_wordSectorMap]
        exact le_iSup (wordSector z a' X v) _
          (arcOp_letterPair_mem z a' X X' hz hv h j hw (t ≫ t'†) hψ)
      · have h0 : L ((letterPair (v a) (v b))† ≫ (t ≫ t'†) ≫ letterPair (v c) (v d)) = 0 :=
          arcOp_letterPair_eq_zero z a' X X' hz hv h j hw _ hψ
        rw [Submodule.mem_comap, h0]
        exact zero_mem _

open Classical in
/-- The square of a row gate at a cell is on the word sectors the sum of the squares of the rows of
the move edges of its kind at this cell. -/
private theorem arcOp_moveRowGate_comp_wordSectorMap [Fintype (MoveEdge Q (n * R))] (δ : ℝ)
    (j : Fin (n * R)) (μ : ClockMove Q (n * R))
    (x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
        (moveRowGate v δ μ x ≫ (moveRowGate v δ μ x)†)) ∘L wordSectorMap z a' X v =
      wordSectorMap z a' X v ∘L ∑ e : MoveEdge Q (n * R) with e.1.2.1 = j ∧ e.kind = μ,
        adjoint (edgeRow z a' X X' v h δ j μ x e) ∘L edgeRow z a' X X' v h δ j μ x e := by
  have hg : moveRowGate v δ μ x ∈ Submodule.span ℂ {g | ∃ (a b : SectorLetter Q n R V)
      (t : T.obj a.1 ⊗ T.obj b.1 ⟶ T.obj μ.tgt.1 ⊗ T.obj μ.tgt.2),
        g = (letterPair (v a) (v b))† ≫ t} := by
    refine sub_mem (Submodule.sum_mem _ fun y _ ↦ ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, _, rfl⟩))
    split_ifs
    · exact Submodule.subset_span ⟨⟨μ.tgt.1, y.1⟩, ⟨μ.tgt.2, y.2⟩, 𝟙 _, (Category.comp_id _).symm⟩
    · exact zero_mem _
  rw [comp_wordSectorMap_eq z a' X hv (arcOp_comp_dagger_mem hz hv h j hg hg),
    ringOp_arcOp_comp_dagger z a' X X' hz h, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (adjoint _), ← adjoint_comp,
    readPair_moveRowGate_comp_wordSectorMap hz hv h]
  congr 1
  rw [map_sum, ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_eq_single_of_mem e he fun e' he' hne ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  exact adjoint_edgeRow_comp_eq_zero hz hv h δ j μ x he.1 he'.1 he.2 he'.2 hne.symm

/-- On the word sectors the sum of the violation gates counts the violations.
`module: sector-clock-form.form` -/
theorem sum_arcOp_violationGate_comp_wordSectorMap :
    (∑ j : Fin (n * R), ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
        (violationGate v))) ∘L wordSectorMap z a' X v =
      wordSectorMap z a' X v ∘L blockDiag fun w ↦ (violationCount w : ℂ) • 1 := by
  classical
  have hv' : violationGate v = ∑ a : SectorLetter Q n R V, ∑ b : SectorLetter Q n R V,
      @ite _ (¬ a.1.Adj b.1) (Classical.propDecidable _)
        ((letterPair (v a) (v b))† ≫ letterPair (v a) (v b)) 0 :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> rfl
  ext ψ : 1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, wordSectorMap_apply,
    wordSectorMap_apply, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hj (j : Fin (n * R)) :
      ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
          (violationGate v)) (ψ w) =
        (if (w j).Adj (w (finRotate _ j)) then 0 else 1 : ℂ) •
          (ψ w : RingSpace z a' X (n * R)) := by
    rw [hv']
    refine (arcOp_sum_letterPair z a' X X' hz hv h j (fun a b ↦ ¬ a.Adj b) (ψ w).2).trans ?_
    split_ifs <;> simp_all
  rw [sum_apply, Finset.sum_congr rfl fun j _ ↦ hj j, ← Finset.sum_smul, blockDiag_apply,
    violationCount_eq_sum]
  push_cast
  rfl

end standard

end Center

/-- On the word sectors the sum of the selector gates is the clock selector.
`module: sector-clock-form.form` -/
theorem Center.sum_arcOp_selectorGate_comp_wordSectorMap {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing X X'] [IsStandard X X'] {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}
    (hv : IsObjectCopies v) (h : 2 ≤ n * R) (δ : ℝ) :
    (∑ j : Fin (n * R), ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
        (selectorGate v δ))) ∘L wordSectorMap z a' X v =
      wordSectorMap z a' X v ∘L
        clockSelector δ (rowSource z a' X X' v h) (rowTarget z a' X X' v h) := by
  classical
  rw [clockSelector, ContinuousLinearMap.comp_add,
    ← sum_arcOp_violationGate_comp_wordSectorMap (X' := X') hz hv h, MoveEdge.sum_eq_sum_kind]
  simp only [selectorGate, arcOp_add, ringOp_add, Finset.sum_add_distrib,
    ContinuousLinearMap.add_comp, ringOp_arcOp_sum, ContinuousLinearMap.finsetSum_comp]
  congr 1
  rw [ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_congr rfl fun (x : Payload n R V _ × Payload n R V _) _ ↦
      arcOp_moveRowGate_comp_wordSectorMap hz hv h δ j μ x,
    ← ContinuousLinearMap.comp_finsetSum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 he).2
  exact sum_adjoint_edgeRow_comp_self z a' X X' v h δ e

end CategoryTheory
