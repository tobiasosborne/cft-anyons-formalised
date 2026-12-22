/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.InterleavedLabels
public import CftAnyons.Defs.LabelCreation
public import CftAnyons.Defs.PairWindow
import CftAnyons.Results.Nets.LabelCreation

/-! # Two layers of gates that create a label between any two neighbours

The old labels are the even ones and lie at places `q i`. In each run of four bins from an even bin
the new label `2 i + 1` is created if the run shows the labels `2 i` and `2 (i + 1)` at related
places and the first of them in its first two bins. So exactly one run creates a given label, and
all other runs leave the word alone, before and after. The proof follows the partial sums over the
places of the labels that have been created so far. -/

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace CftAnyons

section creation

variable {𝒟 J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  {N m g : ℕ} [NeZero m] [NeZero N]
  (B : HilbertBasis (ZMod m → CutLetter (Fin (2 * N)) g J) ℂ 𝒟) (j₀ : J)
  (near : ZMod m × Fin g → ZMod m × Fin g → Prop)
  (α : ZMod m × Fin g → ZMod m × Fin g → ZMod m × Fin g → ℂ)

/-- The operator that creates the label `2 i + 1` in the run from `a`. -/
private def runCreateOp (a : ZMod m) (i : Fin N) : 𝒟 →L[ℂ] 𝒟 :=
  createOp (A := (cyclicArc m 4 a : Set (ZMod m))) B (oddLabel i) j₀
    (pairAmplitude (evenLabel i) (evenLabel (i + 1))
      (fun q q' ↦ q.1.1 ∈ cyclicArc m 2 a ∧ near (q.1.1, q.2) (q'.1.1, q'.2))
      fun q q' y ↦ α (q.1.1, q.2) (q'.1.1, q'.2) (y.1.1, y.2))

/-- The gate of the run from `a`: all new labels, one after the other. -/
private def creationGate (a : ZMod m) : BinGate B 4 where
  start := a
  size := 4
  size_le := le_rfl
  op := ((List.finRange N).map (runCreateOp B j₀ near α a)).prod
  op_mem_unitary := Submonoid.list_prod_mem _ fun T hT ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hT
    exact createOp_mem_unitary ..
  isBinSupportedOn := by
    induction List.finRange N with
    | nil => exact IsBinSupportedOn.one
    | cons i l ih => exact (isBinSupportedOn_createOp ..).comp ih

/-- The basis vector with the old labels at `q` and the new labels at `z`, where present. -/
private def stage (q : Fin N → ZMod m × Fin g) (e : Fin N → J)
    (z : Fin N → Option (ZMod m × Fin g)) : 𝒟 :=
  B (partialWord (interleave (fun i ↦ some (q i)) z) (interleave e fun _ ↦ j₀))

variable {near α} (h : IsCreationRule near α) {q : Fin N → ZMod m × Fin g}
  (hq : ∀ i, near (q i) (q (i + 1))) (e : Fin N → J)

omit [CompleteSpace 𝒟] [NeZero m] [NeZero N] in
private theorem stage_update {d₁ d₂ : DecidableEq (Fin (2 * N))}
    (z : Fin N → Option (ZMod m × Fin g)) (i : Fin N)
    (v : ZMod m × Fin g) : B (partialWord
      (@Function.update _ _ d₁ (interleave (fun i ↦ some (q i)) z) (oddLabel i) (some v))
      (@Function.update _ _ d₂ (interleave e fun _ ↦ j₀) (oddLabel i) j₀)) =
    stage B j₀ q e (Function.update z i (some v)) := by
  obtain rfl : d₁ = instDecidableEqFin _ := Subsingleton.elim _ _
  obtain rfl : d₂ = instDecidableEqFin _ := Subsingleton.elim _ _
  rw [stage]
  congr 2
  · funext l
    rcases eq_evenLabel_or_oddLabel l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [Function.update_of_ne (evenLabel_ne_oddLabel k i), interleave_evenLabel,
        interleave_evenLabel]
    · rw [interleave_oddLabel]
      by_cases hk : k = i
      · subst hk; simp
      · rw [Function.update_of_ne (oddLabel.injective.ne hk), Function.update_of_ne hk,
          interleave_oddLabel]
  · rw [Function.update_eq_self_iff, interleave_oddLabel]

/-- A sum over the places in a set of bins is a sum over all places if the other terms vanish. -/
private theorem sum_run {E : Type*} [AddCommMonoid E] {A : Set (ZMod m)} [Fintype A]
    {F : ZMod m × Fin g → E} (hF : ∀ v, v.1 ∉ A → F v = 0) :
    ∑ y : A × Fin g, F (y.1.1, y.2) = ∑ v, F v := by
  refine Fintype.sum_of_injective (fun y : A × Fin g ↦ (y.1.1, y.2)) (fun y y' hy ↦ ?_) _ _
    (fun v hv ↦ hF v fun hA ↦ hv ⟨(⟨v.1, hA⟩, v.2), rfl⟩) fun _ ↦ rfl
  exact Prod.ext (Subtype.ext (Prod.mk.inj hy).1) (Prod.mk.inj hy).2

/-- A run that is not the pair window of the label `2 i` does not create the label `2 i + 1`. -/
private theorem runCreateOp_stage_of_ne (hm : 4 ∣ m) {a : ZMod m} (ha : a.val % 2 = 0) {i : Fin N}
    (hne : a ≠ ((2 * ((q i).1.val / 2) : ℕ) : ZMod m)) (z : Fin N → Option (ZMod m × Fin g)) :
    runCreateOp B j₀ near α a i (stage B j₀ q e z) = stage B j₀ q e z := by
  refine createOp_partialWord_of_not B _ j₀ _ (evenLabel_ne_oddLabel _ _)
    (evenLabel_ne_oddLabel _ _) fun p p' hp _ hc ↦ hne ?_
  rw [interleave_evenLabel, Option.some.injEq] at hp
  rw [hp]
  exact (mem_cyclicArc_two_iff hm ha).1 hc.1

include h hq in
/-- The pair window of the label `2 i` creates the label `2 i + 1`. -/
private theorem runCreateOp_stage (hm : 4 ∣ m) (i : Fin N) {z : Fin N → Option (ZMod m × Fin g)}
    (hz : z i = none) :
    runCreateOp B j₀ near α ((2 * ((q i).1.val / 2) : ℕ) : ZMod m) i (stage B j₀ q e z) =
      ∑ v, α (q i) (q (i + 1)) v • stage B j₀ q e (Function.update z i (some v)) := by
  classical
  set a : ZMod m := ((2 * ((q i).1.val / 2) : ℕ) : ZMod m) with ha
  have hlt := (q i).1.val_lt
  have hev : a.val % 2 = 0 := by rw [ha, ZMod.val_natCast_of_lt (by omega)]; omega
  have h₂ : (q i).1 ∈ cyclicArc m 2 a := (mem_cyclicArc_two_iff hm hev).2 ha
  have h₄ : (q i).1 ∈ cyclicArc m 4 a := by
    obtain ⟨r, hr, hr'⟩ := mem_cyclicArc.1 h₂
    exact mem_cyclicArc.2 ⟨r, by omega, hr'⟩
  have hzero (v : ZMod m × Fin g) (hv : v.1 ∉ (cyclicArc m 4 a : Set (ZMod m))) :
      α (q i) (q (i + 1)) v = 0 := by
    by_contra h₀
    exact hv (h.support (hq i) h₀)
  refine (createOp_partialWord B (A := (cyclicArc m 4 a : Set (ZMod m))) (oddLabel i) j₀
    (s := evenLabel i) (s' := evenLabel (i + 1)) (p := q i) (p' := q (i + 1)) _
    (by rw [interleave_oddLabel, hz]) (interleave_evenLabel _ _ _) (interleave_evenLabel _ _ _)
    h₄ (h.window (hq i)) ⟨h₂, hq i⟩ ?_).trans ?_
  · rw [sum_run (F := fun v ↦ ‖α (q i) (q (i + 1)) v‖ ^ 2) fun v hv ↦ by simp [hzero v hv]]
    exact h.sum_sq (hq i)
  · refine (Finset.sum_congr rfl fun y _ ↦ congrArg (α (q i) (q (i + 1)) (y.1.1, y.2) • ·)
      (stage_update B j₀ (q := q) e z i (y.1.1, y.2))).trans ?_
    exact sum_run (F := fun v ↦ α (q i) (q (i + 1)) v •
      stage B j₀ q e (Function.update z i (some v))) fun v hv ↦ by rw [hzero v hv, zero_smul]

/-- The weight of a choice `o` for the label `2 i + 1`: it must be present, with its amplitude, if
`i ∈ S`, and absent otherwise. -/
private def weight (α : ZMod m × Fin g → ZMod m × Fin g → ZMod m × Fin g → ℂ)
    (q : Fin N → ZMod m × Fin g) (S : Finset (Fin N)) (i : Fin N) :
    Option (ZMod m × Fin g) → ℂ
  | none => if i ∈ S then 0 else 1
  | some v => if i ∈ S then α (q i) (q (i + 1)) v else 0

variable (α q) in
/-- The partial sum in which the labels `2 i + 1` with `i ∈ S` have been created. -/
private def partialSum (S : Finset (Fin N)) : 𝒟 :=
  ∑ z : Fin N → Option (ZMod m × Fin g), (∏ i, weight α q S i (z i)) • stage B j₀ q e z

omit [NeZero N] in
private theorem sum_split {E : Type*} [AddCommMonoid E] {β : Type*} [Fintype β] (i : Fin N)
    (F : (Fin N → β) → E) : ∑ z, F z = ∑ r : {k // k ≠ i} → β, ∑ o,
      F ((Equiv.funSplitAt i β).symm (o, r)) := by
  rw [← (Equiv.funSplitAt i β).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

include h hq in
private theorem runCreateOp_partialSum (hm : 4 ∣ m) {i : Fin N} {S : Finset (Fin N)} (hi : i ∉ S) :
    runCreateOp B j₀ near α ((2 * ((q i).1.val / 2) : ℕ) : ZMod m) i (partialSum B j₀ α q e S) =
      partialSum B j₀ α q e (insert i S) := by
  have hself (o : Option (ZMod m × Fin g)) (r : {k // k ≠ i} → Option (ZMod m × Fin g)) :
      (Equiv.funSplitAt i _).symm (o, r) i = o := by simp [Equiv.funSplitAt, Equiv.piSplitAt]
  have hother (o : Option (ZMod m × Fin g)) (r : {k // k ≠ i} → Option (ZMod m × Fin g))
      (k : {k // k ≠ i}) : (Equiv.funSplitAt i _).symm (o, r) k.1 = r k := by
    simp [Equiv.funSplitAt, Equiv.piSplitAt, k.2]
  have hupd (v : ZMod m × Fin g) (r : {k // k ≠ i} → Option (ZMod m × Fin g)) :
      Function.update ((Equiv.funSplitAt i _).symm (none, r)) i (some v) =
        (Equiv.funSplitAt i _).symm (some v, r) := by
    funext k
    by_cases hk : k = i
    · subst hk; rw [Function.update_self, hself]
    · rw [Function.update_of_ne hk, hother _ _ ⟨k, hk⟩, hother _ _ ⟨k, hk⟩]
  have hw (r : {k // k ≠ i} → Option (ZMod m × Fin g)) :
      ∏ k : {k // k ≠ i}, weight α q (insert i S) k.1 (r k) =
        ∏ k : {k // k ≠ i}, weight α q S k.1 (r k) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases r k <;> simp [weight, Finset.mem_insert, k.2]
  rw [partialSum, partialSum, sum_split i, sum_split i, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Fintype.prod_eq_mul_prod_subtype_ne _ i, hself, hother, hw, Fintype.sum_option]
  simp only [weight, hi, Finset.mem_insert_self, ite_true, ite_false, zero_mul, zero_smul, one_mul,
    Finset.sum_const_zero, add_zero, zero_add, map_smul]
  rw [runCreateOp_stage B j₀ h hq e hm i (hself _ _), Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [hupd, smul_smul, mul_comm]

private theorem runCreateOp_partialSum_of_ne (hm : 4 ∣ m) {a : ZMod m} (ha : a.val % 2 = 0)
    {i : Fin N} (hne : a ≠ ((2 * ((q i).1.val / 2) : ℕ) : ZMod m)) (S : Finset (Fin N)) :
    runCreateOp B j₀ near α a i (partialSum B j₀ α q e S) = partialSum B j₀ α q e S := by
  rw [partialSum, map_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [map_smul, runCreateOp_stage_of_ne B j₀ e hm ha hne]

omit [CompleteSpace 𝒟] in
private theorem partialSum_empty : partialSum B j₀ α q e ∅ = stage B j₀ q e fun _ ↦ none := by
  rw [partialSum, Fintype.sum_eq_single fun _ ↦ none]
  · simp [weight]
  · intro z hz
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hv, weight]), zero_smul]

omit [CompleteSpace 𝒟] in
private theorem partialSum_univ : partialSum B j₀ α q e Finset.univ =
    ∑ y : Fin N → ZMod m × Fin g, (∏ i, α (q i) (q (i + 1)) (y i)) •
      B (placedWord (interleave q y) (interleave e fun _ ↦ j₀)) := by
  refine (Fintype.sum_of_injective (fun (y : Fin N → ZMod m × Fin g) i ↦ some (y i))
    (fun y y' hy ↦ funext fun i ↦ Option.some.inj (congrFun hy i)) _ _ (fun z hz ↦ ?_)
    fun y ↦ ?_).symm
  · have : ∃ i, z i = none := by
      by_contra! hn
      choose y hy using fun i ↦ Option.ne_none_iff_exists'.1 (hn i)
      exact hz ⟨y, funext fun i ↦ (hy i).symm⟩
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, weight]), zero_smul]
  · simp only [weight, Finset.mem_univ, ite_true, stage]
    rw [← partialWord_some]
    congr 3
    funext l
    rcases eq_evenLabel_or_oddLabel l with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp

include h hq in
/-- A list of pairs of a run and a new label, each pair at most once, creates the labels whose pair
window occurs. -/
private theorem prod_runCreateOp (hm : 4 ∣ m) : ∀ {L : List (ZMod m × Fin N)}, L.Nodup →
    (∀ p ∈ L, p.1.val % 2 = 0) →
      (L.map fun p ↦ runCreateOp B j₀ near α p.1 p.2).prod (stage B j₀ q e fun _ ↦ none) =
        partialSum B j₀ α q e
          {i | (((2 * ((q i).1.val / 2) : ℕ) : ZMod m), i) ∈ L}
  | [], _, _ => by simp [partialSum_empty]
  | (a, i) :: L, hL, hev => by
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      prod_runCreateOp hm hL.2 fun p hp ↦ hev p (List.mem_cons_of_mem _ hp)]
    by_cases ha : a = ((2 * ((q i).1.val / 2) : ℕ) : ZMod m)
    · subst ha
      rw [runCreateOp_partialSum B j₀ h hq e hm (by simpa using hL.1)]
      congr 1
      ext k
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        Prod.mk.injEq]
      exact or_congr_left ⟨fun hk ↦ by subst hk; exact ⟨rfl, rfl⟩, fun hk ↦ hk.2⟩
    · rw [runCreateOp_partialSum_of_ne B j₀ e hm (hev _ List.mem_cons_self) ha]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, Prod.mk.injEq]
      refine ⟨.inr, fun hk ↦ hk.resolve_left ?_⟩
      rintro ⟨h₁, rfl⟩
      exact ha h₁.symm

end creation

/-- For a creation rule, two layers of gates of width four create all labels `2 i + 1` at once, each
between its neighbours `2 i` and `2 (i + 1)`. -/
theorem exists_creationLayers {𝒟 J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟]
    {N m g : ℕ} [NeZero m] [NeZero N] (hm : 4 ∣ m)
    (B : HilbertBasis (ZMod m → CutLetter (Fin (2 * N)) g J) ℂ 𝒟) (j₀ : J)
    {near : ZMod m × Fin g → ZMod m × Fin g → Prop}
    {α : ZMod m × Fin g → ZMod m × Fin g → ZMod m × Fin g → ℂ} (h : IsCreationRule near α) :
    ∃ ℓ₀ ℓ₁ : List (BinGate B 4),
      (ℓ₀.Pairwise fun G G' ↦
        Disjoint (cyclicArc m G.size G.start) (cyclicArc m G'.size G'.start)) ∧
      (ℓ₁.Pairwise fun G G' ↦
        Disjoint (cyclicArc m G.size G.start) (cyclicArc m G'.size G'.start)) ∧
      ∀ q : Fin N → ZMod m × Fin g, (∀ i, near (q i) (q (i + 1))) → ∀ e : Fin N → J,
        (ℓ₁.map BinGate.op).prod ((ℓ₀.map BinGate.op).prod
          (B (partialWord (interleave (fun i ↦ some (q i)) fun _ ↦ none)
            (interleave e fun _ ↦ j₀)))) =
        ∑ y : Fin N → ZMod m × Fin g, (∏ i, α (q i) (q (i + 1)) (y i)) •
          B (placedWord (interleave q y) (interleave e fun _ ↦ j₀)) := by
  obtain ⟨L₀, L₁, h₀, h₁, hnd, hmem⟩ := exists_layers_cyclicArc_four hm
  refine ⟨L₀.map (creationGate B j₀ near α), L₁.map (creationGate B j₀ near α),
    List.pairwise_map.2 h₀, List.pairwise_map.2 h₁, fun q hq e ↦ ?_⟩
  have hprod (L : List (ZMod m)) : ((L.map (creationGate B j₀ near α)).map BinGate.op).prod =
      ((L ×ˢ List.finRange N).map fun p ↦ runCreateOp B j₀ near α p.1 p.2).prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, ih, List.product_cons, List.map_append,
        List.prod_append, List.map_map]
      rfl
  have hall := prod_runCreateOp B j₀ h hq e hm (hnd.product (List.nodup_finRange N))
    fun p hp ↦ (hmem p.1).1 (List.mem_product.1 hp).1
  rw [← hprod, List.map_append, List.map_append, List.prod_append, mul_apply_eq_comp] at hall
  refine hall.trans ?_
  rw [← partialSum_univ]
  congr 1
  refine Finset.filter_true_of_mem fun i _ ↦
    List.mem_product.2 ⟨(hmem _).2 ?_, List.mem_finRange i⟩
  have := (q i).1.val_lt
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

end CftAnyons
