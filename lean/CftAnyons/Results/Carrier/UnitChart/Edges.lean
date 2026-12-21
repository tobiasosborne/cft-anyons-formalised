/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.UnitChart.Payloads

/-! # Moves and hops on the sparse clock paths -/

@[expose] public section

namespace CftAnyons.UnitChart

open Classical in
/-- The move at an idle source has weight `δ`, and the other path moves have weight one.
`module: unit-chart.chart` -/
theorem weight_pathWord {n : ℕ} {δ : ℝ} (e : MoveEdge Unit n) (j : Fin n) (s : ClockStep n)
    (hs : e.src = clockPathWord () j s) : e.weight δ = if s = .idle then δ else 1 := by
  have hm := e.2
  change ClockLetter.Move (e.src e.1.2.1, e.src (finRotate _ e.1.2.1)) e.1.2.2 at hm
  generalize he : (e.src e.1.2.1, e.src (finRotate _ e.1.2.1)) = p at hm
  have h := congrArg Prod.fst he
  generalize hb : e.1.2.2 = b at hm
  unfold MoveEdge.weight
  cases hm with
  | b0r_ah q | b0r_pg q _ =>
      change e.src e.1.2.1 = .B0 q at h
      rw [show e.1.1 e.1.2.1 = _ from h, ite_eq_left (clockPathWord_eq_B0_iff.mp (hs ▸ h)).1]
  | hr_lh q =>
      change e.src e.1.2.1 = .H q at h
      have hn : s ≠ .idle := by
        intro h'
        rw [hs, h', clockPathWord_idle_apply] at h
        split_ifs at h
      rw [show e.1.1 e.1.2.1 = _ from h, ite_eq_right hn]
  | lb1_ha q =>
      change e.src e.1.2.1 = .L q at h
      have hn : s ≠ .idle := by
        intro h'
        rw [hs, h', clockPathWord_idle_apply] at h
        split_ifs at h
      rw [show e.1.1 e.1.2.1 = _ from h, ite_eq_right hn]
  | gr_dg q hi hh =>
      change e.src e.1.2.1 = .G q _ _ _ at h
      have hn : s ≠ .idle := by
        intro h'
        rw [hs, h', clockPathWord_idle_apply] at h
        split_ifs at h
      rw [show e.1.1 e.1.2.1 = _ from h, ite_eq_right hn]


private theorem hop_tgt {m : ℕ} (hm : 2 ≤ m) (e : HopEdge Unit m) (j : Fin m)
    (hs : e.src = clockPathWord () j .idle) : e.tgt = clockPathWord () (finRotate m j) .idle := by
  have he : e.src e.1.2.1 = .B0 e.1.2.2 := e.2.1
  have hj := (clockPathWord_eq_B0_iff.mp (hs ▸ he)).2.1
  change replacePair e.src e.1.2.1 (.R, .B0 e.1.2.2) = _
  rw [hj, hs, show e.1.2.2 = () from Subsingleton.elim _ _, replacePair_clockPathWord_idle hm]

/-- A move from an idle word acts at the marked site.
`module: unit-chart.chart` -/
theorem idle_move_site {m : ℕ} (e : MoveEdge Unit m) (j : Fin m)
    (hs : e.src = clockPathWord () j .idle) : e.1.2.1 = j := by
  have hm := e.2
  change ClockLetter.Move (e.src e.1.2.1, e.src (finRotate _ e.1.2.1)) e.1.2.2 at hm
  generalize he : (e.src e.1.2.1, e.src (finRotate _ e.1.2.1)) = p at hm
  have h := congrArg Prod.fst he
  generalize e.1.2.2 = b at hm
  cases hm with
  | b0r_ah q | b0r_pg q _ =>
    change e.src e.1.2.1 = .B0 q at h
    exact (clockPathWord_eq_B0_iff.mp (hs ▸ h)).2.1
  | hr_lh q | lb1_ha q | gr_dg q _ _ =>
    rw [hs, clockPathWord_idle_apply] at h
    split_ifs at h

/-- A move from a branch word acts at its collecting head.
`module: unit-chart.chart` -/
theorem branch_move_site {m : ℕ} (e : MoveEdge Unit m) (j : Fin m)
    (k : Fin (m - 1)) (hs : e.src = clockPathWord () j (.branch k)) :
    ((e.1.2.1 - j : Fin m) : ℕ) = k.val + 1 := by
  have hm := e.2
  change ClockLetter.Move (e.src e.1.2.1, e.src (finRotate _ e.1.2.1)) e.1.2.2 at hm
  generalize he : (e.src e.1.2.1, e.src (finRotate _ e.1.2.1)) = p at hm
  have h := congrArg Prod.fst he
  generalize e.1.2.2 = b at hm
  cases hm <;> simp only [hs, clockPathWord] at h
  all_goals split_ifs at h
  assumption

variable {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

local notation "N" => n * R
local notation "W" => Fin (n * R) → ClockLetter Unit (n * R)
local notation "F" => Fibre n R V
local notation "Data" => Fin (n * R) → Option V
local notation "S" => EuclideanSpace ℂ Data
local notation "X" => sparsePrefixSpace n R V (n * R)
local notation "Path" => clockPathWord ()

open Classical in
/-- The idle hop fixes the code in any coordinate chart whose idle basis readout is the physical
data word. `module: unit-chart.chart` -/
theorem idleHop [NeZero (n * R)] (hN : 2 ≤ N) (hR : 0 < R)
    (I : ∀ j : Fin N, S →ₗ[ℂ] F (Path j .idle))
    (hI : ∀ (j : Fin N) (d : Data) (x : ∀ i, Payload n R V (Path j .idle i)),
      EuclideanSpace.single d (1 : ℂ) ∈ X → (∀ i, List.ofFn (x i).1 = [d i]) →
      I j (EuclideanSpace.single d 1) = EuclideanSpace.single x 1)
    (e : HopEdge Unit N) (j : Fin N) (hs : e.src = Path j .idle) (v : X) :
    blockOp e.src e.tgt (pairMap e.1.2.1) (PiLp.single 2 (Path j .idle) (I j v))
      (Path (finRotate N j) .idle) = I (finRotate N j) v := by
  let j' := finRotate N j
  have ht := hop_tgt hN e j hs
  have pairIdle (u w : W) (hu : u = Path j .idle) (hw : w = Path j' .idle)
      (E : (∀ i, Payload n R V (u i)) ≃ (∀ i, Payload n R V (w i)))
      (hE : ∀ x i, List.ofFn (E x i).1 = List.ofFn (x i).1)
      (hP : pairMap (u := u) (w := w) e.1.2.1 =
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ E).toLinearIsometry.toContinuousLinearMap)
      (l : S) (hl : l ∈ X) :
      pairMap e.1.2.1 (cast (congrArg F hu.symm) (I j l)) =
        cast (congrArg F hw.symm) (I j' l) := by
    subst u w
    apply LinearMap.eqOn_span (f := (pairMap e.1.2.1).toLinearMap ∘ₗ I j) (g := I j') _ hl
    rintro s ⟨d, rfl, hd⟩
    obtain ⟨x, hx⟩ := exists_idlePayloads (n := n) (R := R) hR j d
    have hc : EuclideanSpace.single d (1 : ℂ) ∈ X := Submodule.subset_span ⟨d, rfl, hd⟩
    have hy : ∀ i, List.ofFn (E x i).1 = [d i] := fun i ↦ (hE x i).trans (hx i)
    change pairMap e.1.2.1 (I j (EuclideanSpace.single d 1)) = I j' (EuclideanSpace.single d 1)
    rw [hP, hI j d x hc hx, hI j' d (E x) hc hy]
    exact EuclideanSpace.piLpCongrLeft_single _ _ _
  obtain ⟨E, hE, hP⟩ := hop_isometry (V := V) e
  have applyHop (u w : W) (hu : u = Path j .idle) (hw : w = Path j' .idle)
      (P : F u →L[ℂ] F w) (x : F (Path j .idle)) (y : F (Path j' .idle))
      (hp : P (cast (congrArg F hu.symm) x) = cast (congrArg F hw.symm) y) :
      blockOp u w P (PiLp.single 2 (Path j .idle) x) (Path j' .idle) = y := by
    subst u w
    simpa only [cast_eq, blockOp_apply, PiLp.single_eq_same] using hp
  exact applyHop e.src e.tgt hs ht (pairMap e.1.2.1) (I j v) (I j' v)
    (pairIdle _ _ hs ht E hE hP v v.2)

end CftAnyons.UnitChart
