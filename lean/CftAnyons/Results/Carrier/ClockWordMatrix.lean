/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.ClockWordMatrix.Program

/-!
# Matrices of the clock operators on decorated words

The clock selector, the mark hopping and the program are defined on the space of decorated words by
edges between clock words and maps of their fibres. Between basis vectors of decorated words their
matrix elements are sums over bonds and sites of the local matrices `selectorPair`, `hoppingPair`,
`markSite` and `programSite`. No category enters.

The proof writes a sum over edges and the basis of the source fibre as a sum over sites and
decorated words (`sum_edges`), and reduces the sum over words to one bond (`localisation`).

## Main results

* `CftAnyons.UnitChart.inner_clockSelector`: the clock selector.
* `CftAnyons.UnitChart.inner_markHopping`: the mark hopping.
* `CftAnyons.UnitChart.inner_program`: the program.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace CftAnyons.UnitChart

noncomputable section

attribute [-simp] finRotate_apply

variable {n R : ℕ} {V : Type*}

local notation "W" => Fin (n * R) → ClockLetter Unit (n * R)
local notation "nxt" => finRotate (n * R)

/-- The stored data of a decorated letter as a list. -/
private def data (a : Letter n R V) : List (Option V) := List.ofFn a.2.1

private theorem letter_ext {a b : Letter n R V} (h : a.1 = b.1) (hd : data a = data b) : a = b := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  obtain rfl : a = b := h
  rw [show x = y from Subtype.ext (List.ofFn_injective hd)]

/-- A decorated word is a clock word with a family of payloads. -/
private def wordEquiv : (Σ v : W, ∀ i, Payload n R V (v i)) ≃ (Fin (n * R) → Letter n R V) where
  toFun s i := ⟨s.1 i, s.2 i⟩
  invFun u := ⟨fun i ↦ (u i).1, fun i ↦ (u i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two decorated words agree outside the bond from `j` to the next site. -/
private def Agree (j : Fin (n * R)) (u w : Fin (n * R) → Letter n R V) : Prop :=
  ∀ i, i ≠ j → i ≠ nxt j → u i = w i

/-- The pair of letters of a decorated word at the bond from `j` to the next site. -/
private def pairAt (j : Fin (n * R)) (u : Fin (n * R) → Letter n R V) : Fin 2 → Letter n R V :=
  ![u j, u (nxt j)]

private def tags (p : Fin 2 → Letter n R V) := ((p 0).1, (p 1).1)

private def pairData (p : Fin 2 → Letter n R V) : List (Option V) := data (p 0) ++ data (p 1)

/-- The relation of the pair map between decorated words. -/
private abbrev SameData (j : Fin (n * R)) (u w : Fin (n * R) → Letter n R V) : Prop :=
  (∀ i, i ≠ j → i ≠ nxt j → data (u i) = data (w i)) ∧
    pairData (pairAt j u) = pairData (pairAt j w)

private theorem next_ne (h : 2 ≤ n * R) (j : Fin (n * R)) : nxt j ≠ j := by
  obtain ⟨m, hm⟩ : ∃ m, n * R = m + 2 := ⟨n * R - 2, by omega⟩
  revert j
  rw [hm]
  intro j hj
  rw [finRotate_apply] at hj
  simp at hj

private theorem eq_iff_agree (j : Fin (n * R)) (u w : Fin (n * R) → Letter n R V) :
    u = w ↔ Agree j u w ∧ pairAt j u = pairAt j w := by
  refine ⟨fun h ↦ h ▸ ⟨fun _ _ _ ↦ rfl, rfl⟩, fun ⟨h, hp⟩ ↦ funext fun i ↦ ?_⟩
  by_cases hj : i = j
  · exact hj ▸ congrFun hp 0
  by_cases hk : i = nxt j
  · exact hk ▸ congrFun hp 1
  exact h i hj hk

/-- Replacing the letters of a pair and keeping its data is a local change. -/
private theorem replacement (h : 2 ≤ n * R) (j : Fin (n * R))
    (z w : Fin (n * R) → Letter n R V) (b : ClockLetter Unit (n * R) × ClockLetter Unit (n * R)) :
    ((fun i ↦ (w i).1) = replacePair (fun i ↦ (z i).1) j b ∧ SameData j w z) ↔
      Agree j w z ∧ tags (pairAt j w) = b ∧ pairData (pairAt j w) = pairData (pairAt j z) := by
  have hne := next_ne h j
  change _ ↔ Agree j w z ∧ ((w j).1, (w (nxt j)).1) = b ∧ _
  constructor
  · rintro ⟨ht, hd, hp⟩
    refine ⟨fun i hj hk ↦ letter_ext ?_ (hd i hj hk), Prod.ext ?_ ?_, hp⟩
    · simpa [replacePair, hj, hk] using congrFun ht i
    · simpa [replacePair, hne.symm] using congrFun ht j
    · simpa [replacePair] using congrFun ht (nxt j)
  · rintro ⟨ha, rfl, hp⟩
    refine ⟨funext fun i ↦ ?_, fun i hj hk ↦ congrArg data (ha i hj hk), hp⟩
    by_cases hk : i = nxt j
    · subst hk; simp [replacePair]
    by_cases hj : i = j
    · subst hj; simp [replacePair, hne.symm]
    simp [replacePair, hj, hk, ha i hj hk]

variable [Fintype V]

open Classical in
/-- The basis vector of a decorated word. -/
private abbrev wordVec (u : Fin (n * R) → Letter n R V) : Words n R V :=
  PiLp.single 2 (fun i ↦ (u i).1) (EuclideanSpace.single (fun i ↦ (u i).2) 1)

open Classical in
private theorem wordVec_apply (u : Fin (n * R) → Letter n R V) (v : W)
    (x : ∀ i, Payload n R V (v i)) :
    (wordVec u v) x = if u = wordEquiv ⟨v, x⟩ then 1 else 0 := by
  obtain ⟨⟨v', y⟩, rfl⟩ := wordEquiv.surjective u
  simp only [EmbeddingLike.apply_eq_iff_eq]
  by_cases hv : v' = v
  · subst hv
    change (PiLp.single 2 v' (EuclideanSpace.single y (1 : ℂ)) : Words n R V) v' x = _
    rw [PiLp.single_eq_same, PiLp.single_apply]
    simp [eq_comm]
  · change (PiLp.single 2 v' (EuclideanSpace.single y (1 : ℂ)) : Words n R V) v x = _
    rw [PiLp.single_eq_of_ne _ (Ne.symm hv)]
    simp [hv]

open Classical in
private theorem inner_wordVec (u : Fin (n * R) → Letter n R V) (ψ : Words n R V) :
    ⟪wordVec u, ψ⟫_ℂ = ψ (fun i ↦ (u i).1) (fun i ↦ (u i).2) := by
  rw [PiLp.inner_single_left, EuclideanSpace.inner_single_left, map_one, one_mul]

open Classical in
private theorem inner_wordVec_wordVec (u w : Fin (n * R) → Letter n R V) :
    ⟪wordVec w, wordVec u⟫_ℂ = if u = w then 1 else 0 := by
  rw [inner_wordVec, wordVec_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
open Classical in
private theorem pairMap_apply {v v' : W} (j : Fin (n * R)) (f : Fibre n R V v)
    (y : ∀ i, Payload n R V (v' i)) :
    (pairMap j f : Fibre n R V v') y =
      ∑ x, if SameData j (wordEquiv ⟨v, x⟩) (wordEquiv ⟨v', y⟩) then f x else 0 := by
  rw [pairMap, LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_apply_fintype,
    WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single y]
  · change f x * _ = _
    split_ifs with h₁ h₂ h₂
    · simp
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · simp
  · intro z _ hz
    split
    · simp [hz.symm]
    · rfl
  · simp

open Classical in
/-- The pair map on a component of a basis vector. -/
private theorem pairMap_wordVec {v v' : W} (j : Fin (n * R)) (u : Fin (n * R) → Letter n R V)
    (y : ∀ i, Payload n R V (v' i)) :
    (pairMap j (wordVec u v) : Fibre n R V v') y =
      if (fun i ↦ (u i).1) = v ∧ SameData j u (wordEquiv ⟨v', y⟩) then 1 else 0 := by
  rw [pairMap_apply]
  simp only [wordVec_apply]
  obtain ⟨⟨v₀, x₀⟩, rfl⟩ := wordEquiv.surjective u
  by_cases hv : v₀ = v
  · subst hv
    rw [Finset.sum_eq_single x₀]
    · have : (fun i ↦ (wordEquiv ⟨v₀, x₀⟩ i).1) = v₀ := rfl
      simp [this]
    · intro x _ hx
      simp [hx.symm]
    · simp
  · have : (fun i ↦ (wordEquiv ⟨v₀, x₀⟩ i).1) ≠ v := hv
    rw [ite_eq_right fun h ↦ this h.1]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [hv]

open Classical in
/-- A sum over edges and the basis of the source fibre is a sum over sites, words and labels. -/
private theorem sum_edges {T : Type*} [Fintype T]
    (S : ClockLetter Unit (n * R) × ClockLetter Unit (n * R) → T → Prop)
    [Fintype {e : W × Fin (n * R) × T // S (e.1 e.2.1, e.1 (nxt e.2.1)) e.2.2}]
    (g : (Fin (n * R) → Letter n R V) → Fin (n * R) → T → ℂ) :
    ∑ e : {e : W × Fin (n * R) × T // S (e.1 e.2.1, e.1 (nxt e.2.1)) e.2.2},
        ∑ x : ∀ i, Payload n R V (e.1.1 i), g (wordEquiv ⟨e.1.1, x⟩) e.1.2.1 e.1.2.2 =
      ∑ j, ∑ τ, ∑ z, if S (tags (pairAt j z)) τ then g z j τ else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun e : W × Fin (n * R) × T ↦
      S (e.1 e.2.1, e.1 (nxt e.2.1)) e.2.2) (by simp)
      (fun e ↦ ∑ x : ∀ i, Payload n R V (e.1 i), g (wordEquiv ⟨e.1, x⟩) e.2.1 e.2.2),
    Finset.sum_filter, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← wordEquiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with h
  · exact Finset.sum_congr rfl fun x _ ↦ (ite_eq_left h).symm
  · exact (Finset.sum_eq_zero fun x _ ↦ ite_eq_right h).symm

open Classical in
/-- A sum over words that agree with two given words outside a bond is a sum over pairs. -/
private theorem localisation (h : 2 ≤ n * R) (j : Fin (n * R))
    (u w : Fin (n * R) → Letter n R V) (f g : (Fin 2 → Letter n R V) → ℂ) :
    (∑ z, (if Agree j u z then f (pairAt j z) else 0) *
        (if Agree j w z then g (pairAt j z) else 0)) =
      if Agree j u w then ∑ x, f x * g x else 0 := by
  have hne := next_ne h j
  split_ifs with huw
  · let e (x : Fin 2 → Letter n R V) : Fin (n * R) → Letter n R V :=
      Function.update (Function.update u j (x 0)) (nxt j) (x 1)
    have he (x) : pairAt j (e x) = x := by
      funext i
      fin_cases i <;> simp [pairAt, e, hne.symm]
    have hu (x) : Agree j u (e x) := fun i hj hk ↦ by simp [e, hj, hk]
    have hw (x) : Agree j w (e x) := fun i hj hk ↦ (huw i hj hk).symm.trans (hu x i hj hk)
    symm
    refine Fintype.sum_of_injective e (fun x y hxy ↦ by rw [← he x, hxy, he]) _ _ ?_ ?_
    · intro z hz
      rw [ite_eq_right, zero_mul]
      refine fun hz' ↦ hz ⟨pairAt j z, ((eq_iff_agree j _ _).mpr ⟨fun i hj hk ↦ ?_, he _⟩)⟩
      exact (hu _ i hj hk).symm.trans (hz' i hj hk)
    · intro x
      simp only [hu x, hw x, he, ite_true]
  · refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hu : Agree j u z
    · rw [ite_eq_right (c := Agree j w z), mul_zero]
      exact fun hw ↦ huw fun i hj hk ↦ (hu i hj hk).trans (hw i hj hk).symm
    · rw [ite_eq_right hu, zero_mul]

/-! ### The clock selector -/

open Classical in
/-- The entry at the decorated pair `p` of the row with source `x` and target letters `b`. -/
private def rowEntry (δ : ℝ) (x : Fin 2 → Letter n R V)
    (b : ClockLetter Unit (n * R) × ClockLetter Unit (n * R)) (p : Fin 2 → Letter n R V) : ℂ :=
  (if tags p = b ∧ pairData p = pairData x then 1 else 0) -
    (if p = x then (match (x 0).1 with | .B0 _ => (δ : ℂ) | _ => 1) else 0)

omit [Fintype V] in
private theorem star_rowEntry (δ : ℝ) (x : Fin 2 → Letter n R V)
    (b : ClockLetter Unit (n * R) × ClockLetter Unit (n * R)) (p : Fin 2 → Letter n R V) :
    star (rowEntry δ x b p) = rowEntry δ x b p := by
  unfold rowEntry
  split_ifs <;> (try split) <;> simp

open Classical in
private theorem selectorPair_eq (δ : ℝ) (p q : Fin 2 → Letter n R V) :
    selectorPair δ p q = (if p = q ∧ ¬ (p 0).1.Adj (p 1).1 then 1 else 0) +
      ∑ x, ∑ b, if ClockLetter.Move (tags x) b then
        star (rowEntry δ x b p) * rowEntry δ x b q else 0 := by
  unfold selectorPair rowEntry
  dsimp only
  congr 1
  split_ifs <;> simp

/-- The row of a clock move, with the identity on the source and the pair map on the target. -/
private abbrev rowOp (δ : ℝ) (e : MoveEdge Unit (n * R)) : Words n R V →L[ℂ] Fibre n R V e.src :=
  moveRow δ (F := Fibre n R V) (M := fun e ↦ Fibre n R V e.src)
    (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ pairMap e.1.2.1) e

open Classical in
/-- The row of a clock move on a basis vector. -/
private theorem moveRow_wordVec (h : 2 ≤ n * R) (δ : ℝ) (u : Fin (n * R) → Letter n R V)
    (e : MoveEdge Unit (n * R)) (x : ∀ i, Payload n R V (e.src i)) :
    (rowOp δ e (wordVec u)) x =
      if Agree e.1.2.1 u (wordEquiv ⟨e.src, x⟩) then
        rowEntry δ (pairAt e.1.2.1 (wordEquiv ⟨e.src, x⟩)) e.1.2.2 (pairAt e.1.2.1 u) else 0 := by
  change (pairMap e.1.2.1 (wordVec u e.tgt) : Fibre n R V e.src) x -
    (e.weight δ : ℂ) * (wordVec u e.src) x = _
  have hr := replacement h e.1.2.1 (wordEquiv ⟨e.src, x⟩) u e.1.2.2
  have hw : (e.weight δ : ℂ) =
      match (pairAt e.1.2.1 (wordEquiv ⟨e.src, x⟩) 0).1 with | .B0 _ => (δ : ℂ) | _ => 1 := by
    change _ = match e.1.1 e.1.2.1 with | .B0 _ => (δ : ℂ) | _ => 1
    rw [MoveEdge.weight]
    cases e.1.1 e.1.2.1 <;> simp
  rw [pairMap_wordVec, wordVec_apply, hw, rowEntry]
  simp only [show e.tgt = replacePair (fun i ↦ (wordEquiv ⟨e.src, x⟩ i).1) e.1.2.1 e.1.2.2 from rfl,
    hr, eq_iff_agree e.1.2.1 u]
  by_cases ha : Agree e.1.2.1 u (wordEquiv ⟨e.src, x⟩) <;> simp [ha]

open Classical in
/-- The sum of the squares of the rows is a sum of local Gram matrices. -/
private theorem sum_inner_moveRow (h : 2 ≤ n * R) (δ : ℝ) (u w : Fin (n * R) → Letter n R V) :
    ∑ e, ⟪rowOp δ e (wordVec w),
        rowOp δ e (wordVec u)⟫_ℂ =
      ∑ j, if Agree j u w then ∑ x, ∑ b, if ClockLetter.Move (tags x) b then
        star (rowEntry δ x b (pairAt j u)) * rowEntry δ x b (pairAt j w) else 0 else 0 := by
  let g (z : Fin (n * R) → Letter n R V) (j : Fin (n * R))
      (b : ClockLetter Unit (n * R) × ClockLetter Unit (n * R)) : ℂ :=
    (if Agree j u z then rowEntry δ (pairAt j z) b (pairAt j u) else 0) *
      (if Agree j w z then rowEntry δ (pairAt j z) b (pairAt j w) else 0)
  have hg (e : MoveEdge Unit (n * R)) :
      ⟪rowOp δ e (wordVec w),
        rowOp δ e (wordVec u)⟫_ℂ =
        ∑ x : ∀ i, Payload n R V (e.1.1 i), g (wordEquiv ⟨e.1.1, x⟩) e.1.2.1 e.1.2.2 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.inner_apply, moveRow_wordVec h, moveRow_wordVec h, apply_ite (starRingEnd ℂ),
      map_zero, starRingEnd_apply, star_rowEntry]
    rfl
  rw [Finset.sum_congr rfl fun e _ ↦ hg e, sum_edges ClockLetter.Move g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hl (b : ClockLetter Unit (n * R) × ClockLetter Unit (n * R)) :=
    localisation h j u w
      (fun x ↦ if ClockLetter.Move (tags x) b then rowEntry δ x b (pairAt j u) else 0)
      (fun x ↦ rowEntry δ x b (pairAt j w))
  calc
    _ = ∑ b, if Agree j u w then ∑ x, (if ClockLetter.Move (tags x) b then
          rowEntry δ x b (pairAt j u) else 0) * rowEntry δ x b (pairAt j w) else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ (Finset.sum_congr rfl fun z _ ↦ ?_).trans (hl b)
      by_cases hm : ClockLetter.Move (tags (pairAt j z)) b <;> simp [hm, g]
    _ = _ := by
      split_ifs
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [star_rowEntry, ite_mul, zero_mul]
      · simp

open Classical in
private theorem violationCount_eq (v : W) :
    (violationCount v : ℂ) = ∑ j, if ¬ (v j).Adj (v (nxt j)) then 1 else 0 := by
  rw [violationCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- A block-diagonal scalar acts on a basis vector by its value at the clock word. -/
private theorem inner_blockDiag_smul (c : W → ℂ) (u w : Fin (n * R) → Letter n R V) :
    ⟪wordVec w, blockDiag (F := Fibre n R V) (fun v ↦ c v • 1) (wordVec u)⟫_ℂ =
      c (fun i ↦ (u i).1) * ⟪wordVec w, wordVec u⟫_ℂ := by
  classical
  rw [inner_wordVec, inner_wordVec, blockDiag_apply]
  change c _ * (wordVec u _) _ = _
  rw [wordVec_apply]
  by_cases huw : u = w
  · rw [huw]
  · rw [ite_eq_right, mul_zero, mul_zero]
    exact huw

omit [Fintype V] in
open Classical in
private theorem sum_agree (u w : Fin (n * R) → Letter n R V) (f : Fin (n * R) → ℂ) :
    (∑ j, if ∀ i, i ≠ j → i ≠ nxt j → u i = w i then f j else 0) =
      ∑ j, if Agree j u w then f j else 0 := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h₁ h₂ h₂
  exacts [rfl, absurd h₁ h₂, absurd h₂ h₁, rfl]

open Classical in
/-- The matrix elements of the clock selector between basis vectors of decorated words are the sums
over the bonds of the two-site matrix `selectorPair`. The input is `u` and the output is `w`.
`module: clock-word-matrix.selector` -/
theorem inner_clockSelector {n R : ℕ} {V : Type*} [Fintype V] (h : 2 ≤ n * R) (δ : ℝ)
    (u w : Fin (n * R) → Letter n R V) :
    ⟪(PiLp.single 2 (fun i ↦ (w i).1) (EuclideanSpace.single (fun i ↦ (w i).2) 1) : Words n R V),
      clockSelector δ (F := Fibre n R V) (M := fun e ↦ Fibre n R V e.src)
        (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ pairMap e.1.2.1)
        (PiLp.single 2 (fun i ↦ (u i).1) (EuclideanSpace.single (fun i ↦ (u i).2) 1))⟫_ℂ =
    ∑ j, if ∀ i, i ≠ j → i ≠ finRotate (n * R) j → u i = w i then
      selectorPair δ ![u j, u (finRotate (n * R) j)] ![w j, w (finRotate (n * R) j)] else 0 := by
  rw [sum_agree]
  change ⟪wordVec w, clockSelector δ (F := Fibre n R V) (M := fun e ↦ Fibre n R V e.src)
      (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ pairMap e.1.2.1) (wordVec u)⟫_ℂ =
    ∑ j, if Agree j u w then selectorPair δ (pairAt j u) (pairAt j w) else 0
  rw [clockSelector, add_apply, inner_add_right, inner_blockDiag_smul, sum_apply, inner_sum]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [sum_inner_moveRow h, inner_wordVec_wordVec, violationCount_eq, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [selectorPair_eq]
  change (if ¬ (pairAt j u 0).1.Adj (pairAt j u 1).1 then (1 : ℂ) else 0) * _ + _ = _
  simp only [eq_iff_agree j u w]
  by_cases ha : Agree j u w <;> by_cases hp : pairAt j u = pairAt j w <;> simp [ha, hp]

/-! ### Mark hopping -/

open Classical in
/-- The indicator of a hop from the pair `p` to the pair `q`. -/
private def hopEntry (p q : Fin 2 → Letter n R V) : ℂ :=
  if (p 0).1 = .B0 () ∧ (p 1).1 = .R ∧ (q 0).1 = .R ∧ (q 1).1 = .B0 () ∧ pairData p = pairData q
  then 1 else 0

private theorem hoppingPair_eq (p q : Fin 2 → Letter n R V) :
    hoppingPair p q = -hopEntry p q - hopEntry q p := rfl

open Classical in
/-- One hop between basis vectors, as a sum over the basis of the source fibre. -/
private theorem inner_hop (h : 2 ≤ n * R) (u w : Fin (n * R) → Letter n R V)
    (e : HopEdge Unit (n * R)) :
    ⟪wordVec w, blockOp e.src e.tgt (pairMap e.1.2.1) (wordVec u)⟫_ℂ =
      ∑ x : ∀ i, Payload n R V (e.1.1 i),
        (if Agree e.1.2.1 u (wordEquiv ⟨e.1.1, x⟩) then
          if pairAt e.1.2.1 (wordEquiv ⟨e.1.1, x⟩) = pairAt e.1.2.1 u then 1 else 0 else 0) *
        (if Agree e.1.2.1 w (wordEquiv ⟨e.1.1, x⟩) then
          if tags (pairAt e.1.2.1 w) = (.R, .B0 e.1.2.2) ∧
            pairData (pairAt e.1.2.1 w) = pairData (pairAt e.1.2.1 (wordEquiv ⟨e.1.1, x⟩))
          then 1 else 0 else 0) := by
  have h₁ : ⟪wordVec w, blockOp e.src e.tgt (pairMap e.1.2.1) (wordVec u)⟫_ℂ =
      if (fun i ↦ (w i).1) = e.tgt ∧ (fun i ↦ (u i).1) = e.src ∧ SameData e.1.2.1 u w
      then 1 else 0 := by
    rw [blockOp_apply, PiLp.inner_single_right]
    generalize e.tgt = v
    by_cases hv : (fun i ↦ (w i).1) = v
    · subst hv
      rw [wordVec, PiLp.single_eq_same, EuclideanSpace.inner_single_left, map_one, one_mul,
        pairMap_wordVec]
      simp only [true_and]
      rfl
    · rw [wordVec, PiLp.single_eq_of_ne _ (Ne.symm hv), inner_zero_left, ite_eq_right]
      exact fun h ↦ hv h.1
  rw [h₁]
  obtain ⟨⟨v, y⟩, rfl⟩ := wordEquiv.surjective u
  by_cases hv : v = e.1.1
  · subst hv
    rw [Finset.sum_eq_single y]
    · have hr : (fun i ↦ (w i).1) = e.tgt ∧ SameData e.1.2.1 w (wordEquiv ⟨e.1.1, y⟩) ↔ _ :=
        replacement h e.1.2.1 (wordEquiv ⟨e.1.1, y⟩) w (.R, .B0 e.1.2.2)
      have hs : SameData e.1.2.1 (wordEquiv ⟨e.1.1, y⟩) w ↔
          SameData e.1.2.1 w (wordEquiv ⟨e.1.1, y⟩) :=
        ⟨fun h ↦ ⟨fun i hj hk ↦ (h.1 i hj hk).symm, h.2.symm⟩,
          fun h ↦ ⟨fun i hj hk ↦ (h.1 i hj hk).symm, h.2.symm⟩⟩
      have ht : (fun i ↦ (wordEquiv ⟨e.1.1, y⟩ i).1) = e.src := rfl
      have ha : Agree e.1.2.1 (wordEquiv ⟨e.1.1, y⟩) (wordEquiv ⟨e.1.1, y⟩) := fun _ _ _ ↦ rfl
      simp only [ht, hs, true_and, ite_eq_left ha, ite_true, one_mul, hr]
      rw [ite_and]
    · intro x _ hx
      have : ¬ (Agree e.1.2.1 (wordEquiv ⟨e.1.1, y⟩) (wordEquiv ⟨e.1.1, x⟩) ∧
          pairAt e.1.2.1 (wordEquiv ⟨e.1.1, y⟩) = pairAt e.1.2.1 (wordEquiv ⟨e.1.1, x⟩)) := by
        rw [← eq_iff_agree]
        simpa using hx.symm
      rw [← ite_and, ite_eq_right fun h ↦ this ⟨h.1, h.2.symm⟩, zero_mul]
    · simp
  · rw [ite_eq_right fun h ↦ hv h.2.1]
    refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
    have : ¬ (Agree e.1.2.1 (wordEquiv ⟨v, y⟩) (wordEquiv ⟨e.1.1, x⟩) ∧
        pairAt e.1.2.1 (wordEquiv ⟨v, y⟩) = pairAt e.1.2.1 (wordEquiv ⟨e.1.1, x⟩)) := by
      rw [← eq_iff_agree]
      simp [hv]
    rw [← ite_and, ite_eq_right fun h ↦ this ⟨h.1, h.2.symm⟩, zero_mul]

open Classical in
/-- The sum of all hops is a sum over bonds of local matrices. -/
private theorem sum_inner_hop (h : 2 ≤ n * R) (u w : Fin (n * R) → Letter n R V) :
    ∑ e : HopEdge Unit (n * R),
        ⟪wordVec w, blockOp e.src e.tgt (pairMap e.1.2.1) (wordVec u)⟫_ℂ =
      ∑ j, if Agree j u w then hopEntry (pairAt j u) (pairAt j w) else 0 := by
  rw [Finset.sum_congr rfl fun e _ ↦ inner_hop h u w e]
  rw [sum_edges (fun p q ↦ p.1 = .B0 q ∧ p.2 = .R) (fun z j q ↦
    (if Agree j u z then if pairAt j z = pairAt j u then 1 else 0 else 0) *
      (if Agree j w z then if tags (pairAt j w) = (.R, .B0 q) ∧
        pairData (pairAt j w) = pairData (pairAt j z) then 1 else 0 else 0))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_unique]
  have hl := localisation h j u w
    (fun x ↦ if ((x 0).1 = .B0 () ∧ (x 1).1 = .R) ∧ x = pairAt j u then 1 else 0)
    (fun x ↦ if tags (pairAt j w) = (.R, .B0 ()) ∧ pairData (pairAt j w) = pairData x
      then 1 else 0)
  refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans (hl.trans ?_)
  · by_cases hz : (pairAt j z 0).1 = .B0 () ∧ (pairAt j z 1).1 = .R <;> simp [hz, tags]
  · congr 1
    rw [Finset.sum_eq_single (pairAt j u)]
    · simp only [hopEntry, tags, and_true, Prod.mk.injEq, eq_comm (a := pairData (pairAt j w)),
        ← ite_and, ite_mul, one_mul, zero_mul, and_assoc]
    · intro x _ hx
      simp [hx]
    · simp

open Classical in
private theorem markCount_eq (v : W) :
    (markCount v : ℂ) = ∑ j, if (v j).IsMark then 1 else 0 := by
  rw [markCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

omit [Fintype V] in
open Classical in
/-- The mark cost summed over the sites is the mark count on the diagonal. -/
private theorem sum_markSite (u w : Fin (n * R) → Letter n R V) :
    ∑ j, (if ∀ i, i ≠ j → u i = w i then markSite ![u j] ![w j] else 0) =
      if u = w then (markCount (fun i ↦ (u i).1) : ℂ) *
        ((2 - (((n * R : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) else 0 := by
  split_ifs with huw
  · subst huw
    rw [markCount_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [markSite]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · rw [markSite, ite_eq_right]
      refine fun hp ↦ huw (funext fun i ↦ ?_)
      by_cases hi : i = j
      · exact hi ▸ congrFun hp.1 0
      · exact h i hi
    · rfl

open Classical in
/-- The matrix elements of the mark hopping between basis vectors of decorated words are the sums of
the one-site matrix `markSite` over the sites and of the two-site matrix `hoppingPair` over the
bonds, plus `N⁻²` on the diagonal. The input is `u` and the output is `w`.
`module: clock-word-matrix.hopping` -/
theorem inner_markHopping {n R : ℕ} {V : Type*} [Fintype V] (h : 2 ≤ n * R)
    (u w : Fin (n * R) → Letter n R V) :
    ⟪(PiLp.single 2 (fun i ↦ (w i).1) (EuclideanSpace.single (fun i ↦ (w i).2) 1) : Words n R V),
      markHopping (F := Fibre n R V) (fun _ ↦ 1) (fun e ↦ pairMap e.1.2.1)
        (PiLp.single 2 (fun i ↦ (u i).1) (EuclideanSpace.single (fun i ↦ (u i).2) 1))⟫_ℂ =
    (∑ j, if ∀ i, i ≠ j → u i = w i then markSite ![u j] ![w j] else 0) +
      (∑ j, if ∀ i, i ≠ j → i ≠ finRotate (n * R) j → u i = w i then
        hoppingPair ![u j, u (finRotate (n * R) j)] ![w j, w (finRotate (n * R) j)] else 0) +
      if u = w then ((((n * R : ℕ) : ℝ) ^ 2)⁻¹ : ℂ) else 0 := by
  rw [sum_agree, sum_markSite]
  change ⟪wordVec w, markHopping (F := Fibre n R V) (fun _ ↦ 1) (fun e ↦ pairMap e.1.2.1)
    (wordVec u)⟫_ℂ = _ + (∑ j, if Agree j u w then hoppingPair (pairAt j u) (pairAt j w) else 0) + _
  have hadj : ∑ e : HopEdge Unit (n * R),
      ⟪wordVec w, (blockOp (F := Fibre n R V) e.src e.tgt (pairMap e.1.2.1)).adjoint
        (wordVec u)⟫_ℂ = ∑ j, if Agree j u w then hopEntry (pairAt j w) (pairAt j u) else 0 := by
    simp_rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm _ (wordVec u)]
    rw [← map_sum, sum_inner_hop h, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : Agree j w u ↔ Agree j u w :=
      ⟨fun h i hj hk ↦ (h i hj hk).symm, fun h i hj hk ↦ (h i hj hk).symm⟩
    simp only [hs, hopEntry]
    split_ifs <;> simp
  rw [markHopping, sub_apply, inner_sub_right, inner_blockDiag_smul, sum_apply, inner_sum]
  simp only [one_smul, add_apply, inner_add_right, Finset.sum_add_distrib]
  rw [sum_inner_hop h, hadj, inner_wordVec_wordVec, ← Finset.sum_add_distrib]
  have hp : (∑ j, if Agree j u w then hoppingPair (pairAt j u) (pairAt j w) else 0) =
      -∑ j, ((if Agree j u w then hopEntry (pairAt j u) (pairAt j w) else 0) +
        if Agree j u w then hopEntry (pairAt j w) (pairAt j u) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hoppingPair_eq]
    split_ifs <;> ring
  rw [hp]
  split_ifs
  · push_cast
    ring
  · ring

/-! ### The program -/

open Classical in
/-- The matrix elements of the program between basis vectors of decorated words are the sums over
the sites of the one-site matrix `programSite`. The input is `u` and the output is `w`.
`module: clock-word-matrix.program` -/
theorem inner_program {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (u w : Fin (n * R) → Letter n R V) :
    ⟪(PiLp.single 2 (fun i ↦ (w i).1) (EuclideanSpace.single (fun i ↦ (w i).2) 1) : Words n R V),
      blockDiag (program (((n * R : ℕ) : ℝ) ^ 2)⁻¹ K)
        (PiLp.single 2 (fun i ↦ (u i).1) (EuclideanSpace.single (fun i ↦ (u i).2) 1))⟫_ℂ =
    ∑ j, if ∀ i, i ≠ j → u i = w i then programSite K j ![u j] ![w j] else 0 := by
  change ⟪wordVec w, blockDiag _ (wordVec u)⟫_ℂ = _
  obtain ⟨⟨v, x⟩, rfl⟩ := wordEquiv.surjective u
  obtain ⟨⟨v', y⟩, rfl⟩ := wordEquiv.surjective w
  rw [inner_wordVec, blockDiag_apply]
  change (program _ K v' ((PiLp.single 2 v (EuclideanSpace.single x 1) : Words n R V) v')) y = _
  by_cases hv : v = v'
  · subst hv
    rw [PiLp.single_eq_same, program_single_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [wordEquiv]
  · rw [PiLp.single_eq_of_ne _ (Ne.symm hv), map_zero]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    split_ifs with ha
    · refine programSite_eq_zero K j _ _ fun i hi hn _ h₁ h₂ ↦ hv (funext fun l ↦ ?_)
      by_cases hl : l = j
      · exact hl ▸ h₁.trans h₂.symm
      · exact congrArg Sigma.fst (ha l hl)
    · rfl

-- For two sites both bonds count: the mark hops from the first site to the second along either one.
example {V : Type*} [Fintype V] (x y : Option V) :
    let u : Fin (2 * 1) → Letter 2 1 V := ![idleLetter True x, idleLetter False y]
    let w : Fin (2 * 1) → Letter 2 1 V := ![idleLetter False x, idleLetter True y]
    ⟪wordVec w, markHopping (F := Fibre 2 1 V) (fun _ ↦ 1) (fun e ↦ pairMap e.1.2.1)
      (wordVec u)⟫_ℂ = -2 := by
  intro u w
  have huw : u ≠ w := fun h ↦ by simpa [u, w, idleLetter] using congrArg Sigma.fst (congrFun h 0)
  have h0 : ¬ ∀ i, i ≠ 0 → u i = w i := fun h ↦ by
    simpa [u, w, idleLetter] using congrArg Sigma.fst (h 1 (by decide))
  have h1 : ¬ ∀ i, i ≠ 1 → u i = w i := fun h ↦ by
    simpa [u, w, idleLetter] using congrArg Sigma.fst (h 0 (by decide))
  have ha (j : Fin 2) : ∀ i : Fin 2, i ≠ j → i ≠ finRotate 2 j → u i = w i := fun i hj hk ↦
    absurd ((by decide : ∀ j i : Fin 2, i ≠ j → i = finRotate 2 j) j i hj) hk
  have hp : hoppingPair ![u 0, u (finRotate 2 0)] ![w 0, w (finRotate 2 0)] = -1 := by
    change hoppingPair (n := 2) (R := 1) ![idleLetter True x, idleLetter False y]
      ![idleLetter False x, idleLetter True y] = -1
    simp [hoppingPair, idleLetter, payloadLength]
  have hq : hoppingPair ![u 1, u (finRotate 2 1)] ![w 1, w (finRotate 2 1)] = -1 := by
    change hoppingPair (n := 2) (R := 1) ![idleLetter False y, idleLetter True x]
      ![idleLetter True y, idleLetter False x] = -1
    simp [hoppingPair, idleLetter, payloadLength]
  rw [inner_markHopping (by decide)]
  change (∑ j : Fin 2, _) + (∑ j : Fin 2, _) + _ = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, ite_eq_right h0, ite_eq_right h1, ite_eq_left (ha 0),
    ite_eq_left (ha 1), ite_eq_right huw]
  refine (congrArg₂ (fun a b : ℂ ↦ 0 + 0 + (a + b) + 0) hp hq).trans ?_
  norm_num

end

end CftAnyons.UnitChart
