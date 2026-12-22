/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.PairWindow
public import CftAnyons.Defs.TensorPairPlace
public import CftAnyons.Defs.WindowOperator
import CftAnyons.ForMathlib.ListProdCommute
import CftAnyons.Results.Nets.TensorSlotExtension
import CftAnyons.Results.Nets.WordFibres

/-! # Two layers of gates for a list of disjoint pairs of labels

A run of four bins from an even bin treats a pair of labels if it shows both labels once and the
first one in its first two bins. So exactly one run treats a given pair. The runs form two layers of
pairwise disjoint runs, and on the encodings the layers act by one two-slot gate for each pair whose
second label lies in the pair window of the first. -/

@[expose] public section

noncomputable section

open Set Function ContinuousLinearMap

namespace CftAnyons

open HilbertTensorPow
open scoped HilbertTensor

section pairGates

variable {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N m g : ℕ} [NeZero m]

/-- The run of four bins from `a`, as a set. -/
private abbrev pairRun (m : ℕ) [NeZero m] (a : ZMod m) : Set (ZMod m) :=
  (cyclicArc m 4 a : Set (ZMod m))

/-- The mask shows the label `l` exactly once, at the place `p`. -/
private def ShowsOnceAt {A : Set (ZMod m)} (c : Mask A N g) (l : Fin N) (p : A × Fin g) : Prop :=
  ∀ j, c j l = if j = p.1 then some p.2 else none

open Classical in
/-- The operator of one pair of labels in the run from `a`: the gate `U q q'` in the slots `s, t` if
the mask shows `s` exactly once, at `q` in the first parent of the run (R1), and `t` exactly once,
at `q'`; otherwise the identity. -/
private def runPairOp (a : ZMod m) {s t : Fin N} (h : s ≠ t)
    (U : ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H))
    (c : Mask (pairRun m a) N g) : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
  if hc : ∃ q : (pairRun m a × Fin g) × (pairRun m a × Fin g),
      ShowsOnceAt c s q.1 ∧ ShowsOnceAt c t q.2 ∧ q.1.1.1 ∈ cyclicArc m 2 a
  then placePair s t h (U (hc.choose.1.1.1, hc.choose.1.2) (hc.choose.2.1.1, hc.choose.2.2)).val
  else 1

variable {κ : Type*} {s t : κ → Fin N} (hst : ∀ i, s i ≠ t i)
  (U : κ → ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) (l : List κ)

/-- The operators of all pairs of the list in the run from `a`. -/
private def runPairsOp (a : ZMod m) (c : Mask (pairRun m a) N g) :
    HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
  (l.map fun i ↦ runPairOp a (hst i) (U i) c).prod

omit [NeZero m] in
private theorem ShowsOnceAt.eq {A : Set (ZMod m)} {c : Mask A N g} {l : Fin N} {p q : A × Fin g}
    (hp : ShowsOnceAt c l p) (hq : ShowsOnceAt c l q) : p = q := by
  have h := (hp p.1).symm.trans (hq p.1)
  rw [ite_eq_left rfl] at h
  split_ifs at h with h₁
  exact Prod.ext h₁ (Option.some.inj h)

private theorem runPairOp_mem_unitary (a : ZMod m) {s t : Fin N} (h : s ≠ t)
    (U : ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H))
    (c : Mask (pairRun m a) N g) : runPairOp a h U c ∈ unitary _ := by
  rw [runPairOp]
  split_ifs with hc
  · exact Unitary.map_mem _ (U _ _).2
  · exact one_mem _

private theorem isSlotLocal_runPairOp (a : ZMod m) {s t : Fin N} (h : s ≠ t)
    (U : ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H))
    (c : Mask (pairRun m a) N g) : IsSlotLocal c (runPairOp a h U c) := fun k hk d ↦ by
  rw [runPairOp]
  split_ifs with hc
  · obtain ⟨q, hq₁, hq₂, -⟩ := hc
    have hne {l : Fin N} {p : pairRun m a × Fin g} (hp : ShowsOnceAt c l p) : k ≠ l := by
      rintro rfl
      have := (hk p.1).symm.trans (hp p.1)
      simp at this
    exact (commute_place_placePair h (hne hq₁) (hne hq₂) d _).symm
  · exact Commute.one_left _

private theorem runPairsOp_mem_unitary (a : ZMod m) (c : Mask (pairRun m a) N g) :
    runPairsOp hst U l a c ∈ unitary _ := by
  refine Submonoid.list_prod_mem _ fun T hT ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hT
  exact runPairOp_mem_unitary a _ _ c

private theorem isSlotLocal_runPairsOp (a : ZMod m) (c : Mask (pairRun m a) N g) :
    IsSlotLocal c (runPairsOp hst U l a c) := by
  rw [runPairsOp]
  induction l with
  | nil => exact IsSlotLocal.one
  | cons i l ih => exact (isSlotLocal_runPairOp a _ _ c).mul ih

/-- The gate of the run from `a` for a list of pairs of labels. -/
private def pairGate (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod m → CutLetter (Fin N) g J) ℂ 𝒟) (j₀ : J) (a : ZMod m) :
    BinGate B 4 where
  start := a
  size := 4
  size_le := le_rfl
  op := windowOp b B j₀ (runPairsOp hst U l a) 1
  op_mem_unitary := windowOp_mem_unitary b B j₀ (runPairsOp_mem_unitary hst U l a)
    (isSlotLocal_runPairsOp hst U l a) norm_one
  isBinSupportedOn := isBinSupportedOn_windowOp b B j₀

/-! ### The gates on a fibre -/

omit [NeZero m] in
/-- A configuration shows every label at most once. -/
private theorem showsOnceAt_placeMask {A : Set (ZMod m)} {x : Fin N → ZMod m × Fin g} {l : Fin N}
    {p : A × Fin g} : ShowsOnceAt (placeMask A x) l p ↔ x l = (p.1.1, p.2) := by
  refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · have := h p.1
    simp only [placeMask, ite_true] at this
    split_ifs at this with h₁
    exact Prod.ext h₁ (Option.some.inj this)
  · simp only [placeMask, h, eq_comm (a := j), Subtype.ext_iff]

open Classical in
/-- What the run from `a` does with one pair of labels of a configuration. -/
private theorem runPairOp_placeMask (a : ZMod m) {s t : Fin N} (h : s ≠ t)
    (U : ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H))
    (x : Fin N → ZMod m × Fin g) : runPairOp a h U (placeMask (pairRun m a) x) =
      if (x s).1 ∈ cyclicArc m 2 a ∧ (x t).1 ∈ cyclicArc m 4 a then
        placePair s t h (U (x s) (x t)).val else 1 := by
  rw [runPairOp]
  by_cases hx : (x s).1 ∈ cyclicArc m 2 a ∧ (x t).1 ∈ cyclicArc m 4 a
  · have hs : (x s).1 ∈ cyclicArc m 4 a := by
      obtain ⟨r, hr, h⟩ := mem_cyclicArc.1 hx.1
      exact mem_cyclicArc.2 ⟨r, by omega, h⟩
    have hc : ∃ q : (pairRun m a × Fin g) × (pairRun m a × Fin g),
        ShowsOnceAt (placeMask (pairRun m a) x) s q.1 ∧
          ShowsOnceAt (placeMask (pairRun m a) x) t q.2 ∧
          q.1.1.1 ∈ cyclicArc m 2 a :=
      ⟨((⟨_, hs⟩, (x s).2), (⟨_, hx.2⟩, (x t).2)), showsOnceAt_placeMask.2 rfl,
        showsOnceAt_placeMask.2 rfl, hx.1⟩
    rw [dite_eq_left hc, ite_eq_left hx, ← showsOnceAt_placeMask.1 hc.choose_spec.1,
      ← showsOnceAt_placeMask.1 hc.choose_spec.2.1]
  · rw [dite_eq_right, ite_eq_right hx]
    rintro ⟨q, h₁, h₂, h₃⟩
    rw [showsOnceAt_placeMask] at h₁ h₂
    exact hx ⟨by rw [h₁]; exact h₃, by rw [h₂]; exact q.2.1.2⟩

/-- A run acts on a fibre in the slots. -/
private theorem pairGate_op_wordFibre (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod m → CutLetter (Fin N) g J) ℂ 𝒟) (j₀ : J) (a : ZMod m)
    (x : Fin N → ZMod m × Fin g) (ζ : HilbertTensorPow H N) :
    (pairGate hst U l b B j₀ a).op (wordFibre b B x ζ) =
      wordFibre b B x (runPairsOp hst U l a (placeMask (pairRun m a) x) ζ) :=
  windowOp_wordFibre b B j₀ x (isSlotLocal_runPairsOp hst U l a _) ζ

/-- A list of runs acts on a fibre in the slots. -/
private theorem prod_pairGate_wordFibre (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod m → CutLetter (Fin N) g J) ℂ 𝒟) (j₀ : J) (as : List (ZMod m))
    (x : Fin N → ZMod m × Fin g) (ζ : HilbertTensorPow H N) :
    ((as.map (pairGate hst U l b B j₀)).map BinGate.op).prod (wordFibre b B x ζ) =
      wordFibre b B x
        ((as.map fun a ↦ runPairsOp hst U l a (placeMask (pairRun m a) x)).prod ζ) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [ih, pairGate_op_wordFibre]

open Classical in
/-- All runs together act on a configuration by every gate exactly once (R1). -/
private theorem prod_runPairsOp_placeMask (hm : 4 ∣ m) {as : List (ZMod m)} (hnd : as.Nodup)
    (has : ∀ a, a ∈ as ↔ a.val % 2 = 0)
    (hl : l.Pairwise fun i j ↦ s i ≠ s j ∧ s i ≠ t j ∧ t i ≠ s j ∧ t i ≠ t j)
    (x : Fin N → ZMod m × Fin g) : (as.map fun a ↦
        runPairsOp hst U l a (placeMask (pairRun m a) x)).prod =
      (l.map fun i ↦ if InPairWindow (x (s i)).1 (x (t i)).1 then
        placePair (s i) (t i) (hst i) (U i (x (s i)) (x (t i))).val else 1).prod := by
  simp only [runPairsOp, runPairOp_placeMask]
  rw [List.prod_map_prod_map_comm (fun (a : ZMod m) i ↦
    if (x (s i)).1 ∈ cyclicArc m 2 a ∧ (x (t i)).1 ∈ cyclicArc m 4 a then
      placePair (s i) (t i) (hst i) (U i (x (s i)) (x (t i))).val else 1)]
  · congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    set a₀ : ZMod m := ((2 * ((x (s i)).1.val / 2) : ℕ) : ZMod m) with ha₀
    have hlt := (x (s i)).1.val_lt
    have hmem : a₀ ∈ as := (has _).2 (by
      rw [ha₀, ZMod.val_natCast_of_lt (by omega)]; omega)
    have hone := List.prod_map_eq_pow_single (l := as) a₀ (fun a ↦
      if (x (s i)).1 ∈ cyclicArc m 2 a ∧ (x (t i)).1 ∈ cyclicArc m 4 a then
        placePair (s i) (t i) (hst i) (U i (x (s i)) (x (t i))).val else 1) fun a ha hmem' ↦
      ite_eq_right fun h ↦
        ha ((mem_cyclicArc_two_iff hm ((has _).1 hmem')).1 h.1)
    refine hone.trans ?_
    rw [List.count_eq_one_of_mem hnd hmem, pow_one]
    have h₂ : (x (s i)).1 ∈ cyclicArc m 2 a₀ :=
      (mem_cyclicArc_two_iff hm ((has _).1 hmem)).2 ha₀
    simp only [h₂, true_and]
    by_cases hw : (x (t i)).1 ∈ cyclicArc m 4 a₀
    · rw [ite_eq_left hw, ite_eq_left (show InPairWindow (x (s i)).1 (x (t i)).1 from hw)]
    · rw [ite_eq_right hw, ite_eq_right (show ¬ InPairWindow (x (s i)).1 (x (t i)).1 from hw)]
  · refine hl.imp fun {i j} h a a' ↦ ?_
    split_ifs
    · exact commute_placePair_placePair (hst j) (hst i) h.1.symm h.2.2.1.symm h.2.1.symm
        h.2.2.2.symm _ _
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _

end pairGates

/-- For a list of disjoint pairs of labels and unitaries that depend on the places of both labels,
two layers of gates of width four act on the encodings by the gates of all pairs whose second label
lies in the pair window of the first. -/
theorem exists_pairGateLayers {H 𝒟 J κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] {N m g : ℕ} [NeZero m] (hm : 4 ∣ m)
    (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod m → CutLetter (Fin N) g J) ℂ 𝒟)
    {s t : κ → Fin N} (hst : ∀ i, s i ≠ t i)
    (U : κ → ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) {l : List κ}
    (hl : l.Pairwise fun i j ↦ s i ≠ s j ∧ s i ≠ t j ∧ t i ≠ s j ∧ t i ≠ t j) :
    ∃ ℓ₀ ℓ₁ : List (BinGate B 4),
      (ℓ₀.Pairwise fun G G' ↦
        Disjoint (cyclicArc m G.size G.start) (cyclicArc m G'.size G'.start)) ∧
      (ℓ₁.Pairwise fun G G' ↦
        Disjoint (cyclicArc m G.size G.start) (cyclicArc m G'.size G'.start)) ∧
      ∀ (x : Fin N → ZMod m × Fin g) (ζ : HilbertTensorPow H N),
        (ℓ₁.map BinGate.op).prod ((ℓ₀.map BinGate.op).prod (wordFibre b B x ζ)) =
          wordFibre b B x ((l.map fun i ↦ if InPairWindow (x (s i)).1 (x (t i)).1 then
            placePair (s i) (t i) (hst i) (U i (x (s i)) (x (t i))).val else 1).prod ζ) := by
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j₀⟩⟩
  · -- without a basis letter there is nothing to do: no pair of labels, or `H = 0`
    refine ⟨[], [], List.Pairwise.nil, List.Pairwise.nil, fun x ζ ↦ ?_⟩
    cases l with
    | nil => rfl
    | cons i l =>
      have : IsEmpty (Fin N → J) := ⟨fun e ↦ hJ.elim (e (s i))⟩
      have h0 (ζ : HilbertTensorPow H N) : ζ = 0 := (b.tensorPow N).repr.injective (by
        ext e; exact this.elim e)
      rw [h0 ζ]
      simp only [map_zero]
  · obtain ⟨L₀, L₁, h₀, h₁, hnd, hmem⟩ := exists_layers_cyclicArc_four hm
    refine ⟨L₀.map (pairGate hst U l b B j₀), L₁.map (pairGate hst U l b B j₀),
      List.pairwise_map.2 h₀, List.pairwise_map.2 h₁, fun x ζ ↦ ?_⟩
    rw [← prod_runPairsOp_placeMask hst U l hm hnd hmem hl x,
      ← prod_pairGate_wordFibre hst U l b B j₀, List.map_append, List.map_append, List.prod_append]
    rfl

end CftAnyons
