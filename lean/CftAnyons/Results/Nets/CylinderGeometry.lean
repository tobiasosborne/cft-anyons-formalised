/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Cylinder
import CftAnyons.ForMathlib.LocallyFiniteInterior
import Mathlib.Algebra.Order.Interval.Set.Monoid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.MonotoneContinuity

/-! # Deck geometry and fine boxes on the cylinder cover -/

@[expose] public section

open Set Function Filter
open scoped Topology

namespace CftAnyons

local notation "T" => (2 * Real.pi)

private theorem period_pos : 0 < T := by positivity

private noncomputable def deckHomeomorph (k : ℤ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  Homeomorph.addRight (-(T * k), T * k)

private theorem coe_deckHomeomorph (k : ℤ) : ⇑(deckHomeomorph k) = cylinderDeck k := by
  funext x
  apply Prod.ext <;> simp [deckHomeomorph, cylinderDeck, sub_eq_add_neg]

private theorem deck_Ioo (k : ℤ) (pR qR pL qL : ℝ) :
    cylinderDeck k '' (Ioo pR qR ×ˢ Ioo pL qL) =
      Ioo (pR - T * k) (qR - T * k) ×ˢ Ioo (pL + T * k) (qL + T * k) := by
  change Prod.map (· - T * k) (· + T * k) '' _ = _
  rw [sub_eq_add_neg, sub_eq_add_neg]
  change Prod.map (· + -(T * k)) (· + T * k) '' _ = _
  rw [Prod.map_def, ← prod_image_image_eq (m₁ := (· + -(T * k))) (m₂ := (· + T * k)),
    image_add_const_Ioo, image_add_const_Ioo]

private theorem deck_Icc (k : ℤ) (pR qR pL qL : ℝ) :
    cylinderDeck k '' (Icc pR qR ×ˢ Icc pL qL) =
      Icc (pR - T * k) (qR - T * k) ×ˢ Icc (pL + T * k) (qL + T * k) := by
  change Prod.map (· - T * k) (· + T * k) '' _ = _
  rw [sub_eq_add_neg, sub_eq_add_neg]
  change Prod.map (· + -(T * k)) (· + T * k) '' _ = _
  rw [Prod.map_def, ← prod_image_image_eq (m₁ := (· + -(T * k))) (m₂ := (· + T * k)),
    image_add_const_Icc, image_add_const_Icc]

private theorem deck_locallyFinite {P : Set (ℝ × ℝ)} {a b : ℝ}
    (hP : ∀ x ∈ P, x.2 ∈ Icc a b) : LocallyFinite (fun k : ℤ ↦ cylinderDeck k '' P) := by
  intro x
  refine ⟨Prod.snd ⁻¹' Ioo (x.2 - 1) (x.2 + 1), ?_, ?_⟩
  · exact (isOpen_Ioo.preimage continuous_snd).mem_nhds (show _ ∧ _ from ⟨by linarith, by linarith⟩)
  · refine (finite_Icc ⌊(x.2 - 1 - b) / T⌋ ⌊(x.2 + 1 - a) / T⌋).subset ?_
    rintro k ⟨_, ⟨y, hy, rfl⟩, hk⟩
    change x.2 - 1 < y.2 + T * k ∧ y.2 + T * k < x.2 + 1 at hk
    have hy' := hP y hy
    refine ⟨Int.floor_le_floor ((div_le_iff₀ period_pos).mpr ?_) |>.trans (Int.floor_intCast k).le,
      Int.le_floor.mpr ((le_div_iff₀ period_pos).mpr ?_)⟩
    · linarith [hk.1, hy'.2]
    · linarith [hk.2, hy'.1]

private theorem deck_gap {k l : ℤ} (h : k < l) : T * k + T ≤ T * l := by
  have hk : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (show k + 1 ≤ l by omega)
  nlinarith [mul_le_mul_of_nonneg_left hk period_pos.le]

/-- Distinct deck translates of a box of left width at most one period are disjoint.
`module: cylinder-geometry.deck_disjoint` -/
theorem cylinderDeck_disjoint (pR qR pL qL : ℝ) (hL : qL - pL ≤ 2 * Real.pi)
    {k l : ℤ} (hkl : k ≠ l) :
    Disjoint (cylinderDeck k '' (Set.Ioo pR qR ×ˢ Set.Ioo pL qL))
      (cylinderDeck l '' (Set.Ioo pR qR ×ˢ Set.Ioo pL qL)) := by
  rw [deck_Ioo, deck_Ioo, disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hkl with h | h
  · linarith [hx.2.2, hy.2.1, deck_gap h]
  · linarith [hy.2.2, hx.2.1, deck_gap h]

/-- A box contained in a lift lies in one sheet when the sheets are disjoint.
`module: cylinder-geometry.subset_deck` -/
theorem exists_subset_cylinderDeck_of_subset_cylinderLift {pR qR pL qL pR' qR' pL' qL' : ℝ}
    (hL' : qL' - pL' ≤ 2 * Real.pi)
    (h : Set.Ioo pR qR ×ˢ Set.Ioo pL qL ⊆ cylinderLift (Set.Ioo pR' qR' ×ˢ Set.Ioo pL' qL')) :
    ∃ k : ℤ, Set.Ioo pR qR ×ˢ Set.Ioo pL qL ⊆
      cylinderDeck k '' (Set.Ioo pR' qR' ×ˢ Set.Ioo pL' qL') := by
  classical
  by_cases hp : (Ioo pR qR ×ˢ Ioo pL qL).Nonempty
  · obtain ⟨x, hx⟩ := hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp (h hx)
    let f := fun j : ℤ ↦ cylinderDeck j '' (Ioo pR' qR' ×ˢ Ioo pL' qL')
    have ho (j : ℤ) : IsOpen (f j) := by
      change IsOpen (cylinderDeck j '' _)
      rw [deck_Ioo]
      exact isOpen_Ioo.prod isOpen_Ioo
    refine ⟨k, (isPreconnected_Ioo.prod isPreconnected_Ioo).subset_left_of_subset_union
      (ho k) (isOpen_iUnion fun j : {j // j ≠ k} ↦ ho j) ?_ ?_ ⟨x, hx, hk⟩⟩
    · exact disjoint_iUnion_right.mpr fun j ↦
        cylinderDeck_disjoint _ _ _ _ hL' j.property.symm
    · intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp (h hy)
      by_cases hjk : j = k
      · exact Or.inl (hjk ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hjk⟩, hj⟩)
  · exact ⟨0, (not_nonempty_iff_eq_empty.mp hp).symm ▸ empty_subset _⟩

private theorem spacelike_box {pR qR pL qL : ℝ} (hR : pR < qR) (hL : pL < qL)
    (b : ℝ × ℝ) :
    (∀ x ∈ Ioo pR qR ×ˢ Ioo pL qL, (b.1 - x.1) * (b.2 - x.2) < 0) ↔
      (b.1 ≤ pR ∧ qL ≤ b.2) ∨ (qR ≤ b.1 ∧ b.2 ≤ pL) := by
  constructor
  · intro h
    by_cases hr : b.1 ≤ pR
    · obtain ⟨r, hr'⟩ := nonempty_Ioo.mpr hR
      have hsub : Ioo pL qL ⊆ Iic b.2 := by
        intro l hl
        have hprod := h (r, l) ⟨hr', hl⟩
        exact (sub_pos.mp ((mul_neg_iff.mp hprod).resolve_left
          (fun hsign ↦ (sub_neg.mpr (hr.trans_lt hr'.1)).not_gt hsign.1)).2).le
      exact Or.inl ⟨hr, (closure_minimal hsub isClosed_Iic)
        (closure_Ioo hL.ne ▸ right_mem_Icc.mpr hL.le)⟩
    · obtain ⟨r, hr'⟩ := exists_between (lt_min (lt_of_not_ge hr) hR)
      have hrb : r < b.1 := hr'.2.trans_le (min_le_left _ _)
      have hsubL : Ioo pL qL ⊆ Ici b.2 := by
        intro l hl
        have hprod := h (r, l) ⟨⟨hr'.1, hr'.2.trans_le (min_le_right _ _)⟩, hl⟩
        exact (sub_neg.mp ((mul_neg_iff.mp hprod).resolve_right
          (fun hsign ↦ (sub_pos.mpr hrb).not_gt hsign.1)).2).le
      have hbl : b.2 ≤ pL := (closure_minimal hsubL isClosed_Ici)
        (closure_Ioo hL.ne ▸ left_mem_Icc.mpr hL.le)
      obtain ⟨l, hl⟩ := nonempty_Ioo.mpr hL
      have hsubR : Ioo pR qR ⊆ Iic b.1 := by
        intro r' hr'
        have hprod := h (r', l) ⟨hr', hl⟩
        exact (sub_pos.mp ((mul_neg_iff.mp hprod).resolve_right
          (fun hsign ↦ (sub_neg.mpr (hbl.trans_lt hl.1)).not_gt hsign.2)).1).le
      exact Or.inr ⟨(closure_minimal hsubR isClosed_Iic)
        (closure_Ioo hR.ne ▸ right_mem_Icc.mpr hR.le), hbl⟩
  · rintro (⟨hr, hl⟩ | ⟨hr, hl⟩) x hx
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr (hr.trans_lt hx.1.1))
        (sub_pos.mpr (hx.2.2.trans_le hl))
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr (hx.1.2.trans_le hr))
        (sub_neg.mpr (hl.trans_lt hx.2.1))

private theorem spacelike_lift {pR qR pL qL : ℝ} (hR : pR < qR) (hL : pL < qL) :
    {b | ∀ x ∈ cylinderLift (Ioo pR qR ×ˢ Ioo pL qL),
      (b.1 - x.1) * (b.2 - x.2) < 0} =
      cylinderLift (Icc (qR - T) pR ×ˢ Icc qL (pL + T)) := by
  ext b
  simp only [mem_ofPred_eq, cylinderLift, forall_mem_iUnion]
  have hraw :
      (∀ k : ℤ, ∀ x ∈ cylinderDeck k '' (Ioo pR qR ×ˢ Ioo pL qL),
        (b.1 - x.1) * (b.2 - x.2) < 0) ↔
      ∀ k : ℤ, (b.1 ≤ pR - T * k ∧ qL + T * k ≤ b.2) ∨
        (qR - T * k ≤ b.1 ∧ b.2 ≤ pL + T * k) := by
    refine forall_congr' fun k ↦ ?_
    rw [deck_Ioo]
    exact spacelike_box (sub_lt_sub_right hR _) (add_lt_add_left hL _) b
  rw [hraw]
  simp only [deck_Icc, mem_iUnion, mem_prod, mem_Icc]
  constructor
  · intro h
    let m : ℤ := min ⌊(pR - b.1) / T⌋ ⌊(b.2 - qL) / T⌋
    have first (k : ℤ) : (b.1 ≤ pR - T * ↑k ∧ qL + T * ↑k ≤ b.2) ↔ k ≤ m := by
      simp only [m, le_min_iff, Int.le_floor, le_div_iff₀ period_pos]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hm := (first m).mpr le_rfl
    have hn := (h (m + 1)).resolve_left (fun hn ↦ by have := (first (m + 1)).mp hn; omega)
    push_cast at hn
    exact ⟨m, ⟨by linarith [hn.1], hm.1⟩, ⟨hm.2, by linarith [hn.2]⟩⟩
  · rintro ⟨m, ⟨hr₁, hr₂⟩, ⟨hl₁, hl₂⟩⟩ k
    rcases le_or_gt k m with h | h
    · have hkm : (k : ℝ) ≤ m := by exact_mod_cast h
      have hp := mul_le_mul_of_nonneg_left hkm period_pos.le
      exact Or.inl ⟨by linarith, by linarith⟩
    · have hp := deck_gap h
      exact Or.inr ⟨by linarith, by linarith⟩

/-- The complement of a lifted nonempty box is the lift of the intervening open box.
`module: cylinder-geometry.causal_complement` -/
theorem cylinderCausalCompl_cylinderLift {pR qR pL qL : ℝ} (hR : pR < qR) (hL : pL < qL) :
    cylinderCausalCompl (cylinderLift (Set.Ioo pR qR ×ˢ Set.Ioo pL qL)) =
      cylinderLift (Set.Ioo (qR - 2 * Real.pi) pR ×ˢ Set.Ioo qL (pL + 2 * Real.pi)) := by
  rw [cylinderCausalCompl, spacelike_lift hR hL]
  have hfinite := deck_locallyFinite
    (P := Icc (qR - T) pR ×ˢ Icc qL (pL + T)) (fun _ hx ↦ hx.2)
  have hc k : IsClosed (cylinderDeck k '' (Icc (qR - T) pR ×ˢ Icc qL (pL + T))) := by
    rw [deck_Icc]
    exact isClosed_Icc.prod isClosed_Icc
  have hd : Pairwise (Disjoint on fun k : ℤ ↦
      cylinderDeck k '' (Icc (qR - T) pR ×ˢ Icc qL (pL + T))) := by
    intro k l hkl
    simp only [Function.onFun, deck_Icc, disjoint_left]
    intro x hx hy
    rcases lt_or_gt_of_ne hkl with h | h
    · linarith [hx.2.2, hy.2.1, deck_gap h]
    · linarith [hy.2.2, hx.2.1, deck_gap h]
  unfold cylinderLift
  rw [hfinite.interior_iUnion_of_disjoint hc hd]
  simp only [deck_Icc, deck_Ioo, interior_prod_eq, interior_Icc]

/-- Increasing coordinate bijections preserve causal complements.
`module: cylinder-geometry.causal_complement_image` -/
theorem cylinderCausalCompl_image {φR φL : ℝ → ℝ} (hR : StrictMono φR) (hL : StrictMono φL)
    (hsR : Function.Surjective φR) (hsL : Function.Surjective φL)
    (S : Set (ℝ × ℝ)) :
    cylinderCausalCompl (Prod.map φR φL '' S) = Prod.map φR φL '' cylinderCausalCompl S := by
  let e := (hR.orderIsoOfSurjective φR hsR).toHomeomorph.prodCongr
    (hL.orderIsoOfSurjective φL hsL).toHomeomorph
  change interior {b | ∀ x ∈ e '' S, (b.1 - x.1) * (b.2 - x.2) < 0} =
    e '' interior {b | ∀ x ∈ S, (b.1 - x.1) * (b.2 - x.2) < 0}
  rw [e.image_interior]
  congr 1
  ext b
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [e.injective.mem_set_image]
  simp only [mem_ofPred_eq, forall_mem_image]
  apply forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  change (φR b.1 - φR x.1) * (φL b.2 - φL x.2) < 0 ↔
    (b.1 - x.1) * (b.2 - x.2) < 0
  simp only [mul_neg_iff, sub_pos, sub_neg, hR.lt_iff_lt, hL.lt_iff_lt]

/-- Coordinate maps that respect one period commute with every deck transformation.
`module: cylinder-geometry.deck_map` -/
theorem cylinderDeck_map {φR φL : ℝ → ℝ} (hR : ∀ a, φR (a + 2 * Real.pi) = φR a + 2 * Real.pi)
    (hL : ∀ a, φL (a + 2 * Real.pi) = φL a + 2 * Real.pi) (k : ℤ) (x : ℝ × ℝ) :
    cylinderDeck k (Prod.map φR φL x) = Prod.map φR φL (cylinderDeck k x) := by
  have shift {φ : ℝ → ℝ} (h : ∀ a, φ (a + T) = φ a + T) (n : ℤ) (a : ℝ) :
      φ (a + T * n) = φ a + T * n := by
    have hp : Periodic (fun a ↦ φ a - a) T := by
      intro u
      dsimp
      rw [h]
      ring
    have hn := hp.zsmul n a
    change φ (a + n • T) - (a + n • T) = φ a - a at hn
    rw [zsmul_eq_mul, mul_comm (n : ℝ) T] at hn
    linarith
  apply Prod.ext
  · simpa only [cylinderDeck, Prod.map_fst, Int.cast_neg, mul_neg, ← sub_eq_add_neg] using
      (shift hR (-k) x.1).symm
  · exact (shift hL k x.2).symm

/-- A deck-equivariant coordinate map commutes with lifting sets.
`module: cylinder-geometry.lift_image` -/
theorem cylinderLift_image {φR φL : ℝ → ℝ} (hR : ∀ a, φR (a + 2 * Real.pi) = φR a + 2 * Real.pi)
    (hL : ∀ a, φL (a + 2 * Real.pi) = φL a + 2 * Real.pi) (P : Set (ℝ × ℝ)) :
    cylinderLift (Prod.map φR φL '' P) = Prod.map φR φL '' cylinderLift P := by
  simp only [cylinderLift, image_iUnion, image_image, cylinderDeck_map hR hL]

/-- An equal-sided box is the time translate of a time-zero diamond.
`module: cylinder-geometry.box_formula` -/
theorem equal_box_eq_translate_timeZeroDiamond (u v ℓ : ℝ) :
    Set.Ioo u (u + ℓ) ×ˢ Set.Ioo v (v + ℓ) =
      (· + ((u + v + ℓ) / 2, (u + v + ℓ) / 2)) ''
        timeZeroDiamond ((v - u - ℓ) / 2) ((v - u + ℓ) / 2) := by
  let s := (u + v + ℓ) / 2
  change _ = Prod.map (· + s) (· + s) '' _
  rw [timeZeroDiamond, Prod.map_def, ← prod_image_image_eq (m₁ := (· + s)) (m₂ := (· + s)),
    image_add_const_Ioo, image_add_const_Ioo]
  congr 1 <;> congr 1 <;> dsimp only [s] <;> ring

/-- The closure of a lifted box is the lift of its closure.
`module: cylinder-geometry.closure_lift` -/
theorem closure_cylinderLift {pR qR pL qL : ℝ} :
    closure (cylinderLift (Set.Ioo pR qR ×ˢ Set.Ioo pL qL)) =
      cylinderLift (closure (Set.Ioo pR qR ×ˢ Set.Ioo pL qL)) := by
  have hf := deck_locallyFinite
    (P := Ioo pR qR ×ˢ Ioo pL qL) (fun _ hx ↦ Ioo_subset_Icc_self hx.2)
  rw [cylinderLift, hf.closure_iUnion]
  simp only [← coe_deckHomeomorph, ← Homeomorph.image_closure, cylinderLift]

/-- Every closed interval admits equal closed cells whose mesh is below the given bound.
`module: cylinder-geometry.subdivision` -/
theorem exists_fine_subdivision {α₁ β₁ ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ (β₁ - α₁) / N < ε ∧
      Set.Icc α₁ β₁ = ⋃ i ∈ Finset.range N,
        Set.Icc (α₁ + i * ((β₁ - α₁) / N)) (α₁ + (i + 1) * ((β₁ - α₁) / N)) := by
  by_cases h : α₁ ≤ β₁
  · obtain ⟨N, hN⟩ := exists_nat_gt ((β₁ - α₁) / ε)
    have hNpos : 0 < N := by
      have := (div_nonneg (sub_nonneg.mpr h) hε.le).trans_lt hN
      exact_mod_cast this
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
    let δ := (β₁ - α₁) / (N : ℝ)
    have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr h) hNreal.le
    let a (i : ℕ) := α₁ + i * δ
    have ha : Monotone a := by
      intro i j hij
      dsimp only [a]
      gcongr
    have h0 : a 0 = α₁ := by simp [a]
    have hlast : a N = β₁ := by
      dsimp only [a, δ]
      rw [mul_div_cancel₀ _ hNreal.ne']
      ring
    refine ⟨N, hNpos, (div_lt_iff₀ hNreal).mpr ?_, ?_⟩
    · simpa only [mul_comm ε] using (div_lt_iff₀ hε).mp hN
    suffices Icc α₁ β₁ = ⋃ i ∈ Finset.range N, Icc (a i) (a (i + 1)) by
      simpa only [a, δ, Nat.cast_add, Nat.cast_one] using this
    rw [← h0, ← hlast]
    refine subset_antisymm ?_ (iUnion₂_subset fun (i : ℕ) (hi : i ∈ Finset.range N) ↦
      Icc_subset_Icc (ha (Nat.zero_le i)) (ha (show i + 1 ≤ N from Finset.mem_range.mp hi)))
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hx0 | hx0
    · rw [← hx0]
      exact mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hNpos, left_mem_Icc.mpr
        (ha (Nat.zero_le 1))⟩
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc N a ⟨hx0, hx.2⟩)
      exact mem_iUnion₂.mpr ⟨i, hi, Ioc_subset_Icc_self hxi⟩
  · refine ⟨1, Nat.one_pos, ?_, ?_⟩
    · simp only [Nat.cast_one, div_one]
      linarith [lt_of_not_ge h]
    · simp

/-- Sufficiently small moved cells fit inside equal-sided boxes compactly contained in the
moved outer diamond. `module: cylinder-geometry.fine_boxes` -/
theorem exists_fine_equal_boxes {φR φL : ℝ → ℝ} (hR : StrictMono φR) (hL : StrictMono φL)
    (hcR : Continuous φR) (hcL : Continuous φL) {α α₁ β₁ β : ℝ} (h₁ : α < α₁) (h₃ : β₁ < β) :
    ∃ ε > 0, ∀ c d, α₁ ≤ c → c < d → d ≤ β₁ → d - c < ε →
      ∃ α' β' s : ℝ, α' < β' ∧
        closure ((· + (s, s)) '' timeZeroDiamond α' β') ⊆ Prod.map φR φL '' timeZeroDiamond α β ∧
        Prod.map φR φL '' closure (timeZeroDiamond c d) ⊆
          (· + (s, s)) '' timeZeroDiamond α' β' := by
  let D := min (min (φR (-β₁) - φR (-β)) (φR (-α) - φR (-α₁)))
    (min (φL α₁ - φL α) (φL β - φL β₁))
  have hD : 0 < D := by
    exact lt_min (lt_min (sub_pos.mpr (hR (neg_lt_neg h₃))) (sub_pos.mpr (hR (neg_lt_neg h₁))))
      (lt_min (sub_pos.mpr (hL h₁)) (sub_pos.mpr (hL h₃)))
  have hclear : (D ≤ φR (-β₁) - φR (-β) ∧ D ≤ φR (-α) - φR (-α₁)) ∧
      (D ≤ φL α₁ - φL α ∧ D ≤ φL β - φL β₁) := by
    dsimp only [D]
    exact ⟨⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩,
      ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩⟩
  have hUR := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (-β₁) (-α₁)) hcR.continuousOn
  have hUL := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc α₁ β₁) hcL.continuousOn
  obtain ⟨εR, hεR, hmeshR⟩ := Metric.uniformContinuousOn_iff.mp hUR (D / 4) (by positivity)
  obtain ⟨εL, hεL, hmeshL⟩ := Metric.uniformContinuousOn_iff.mp hUL (D / 4) (by positivity)
  refine ⟨min εR εL, lt_min hεR hεL, ?_⟩
  intro c d hc hcd hd hmesh
  have hmeshR' := hmeshR (x := -c) (y := -d)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [(lt_min_iff.mp hmesh).1])
  have hmeshL' := hmeshL (x := d) (y := c)
    ⟨hc.trans hcd.le, hd⟩ ⟨hc, hcd.le.trans hd⟩
    (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcd.le)]; exact (lt_min_iff.mp hmesh).2)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hR.monotone (by linarith)))] at hmeshR'
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL.monotone hcd.le))] at hmeshL'
  let u := φR (-d) - D / 8
  let v := φL c - D / 8
  let ℓ := D / 2
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  refine ⟨(v - u - ℓ) / 2, (v - u + ℓ) / 2, (u + v + ℓ) / 2, by linarith, ?_, ?_⟩
  · rw [← equal_box_eq_translate_timeZeroDiamond, timeZeroDiamond, Prod.map_def,
      ← prod_image_image_eq (m₁ := φR) (m₂ := φL), hcR.image_Ioo_of_strictMono hR,
      hcL.image_Ioo_of_strictMono hL, closure_prod_eq,
      closure_Ioo (lt_add_of_pos_right u hℓ).ne, closure_Ioo (lt_add_of_pos_right v hℓ).ne]
    have hRlower := hR.monotone (neg_le_neg hd)
    have hRupper := hR.monotone (show -d ≤ -α₁ by linarith)
    have hLlower := hL.monotone hc
    have hLupper := hL.monotone (hcd.le.trans hd)
    intro x hx
    dsimp only [u, v, ℓ] at hx
    exact ⟨⟨by linarith [hx.1.1, hclear.1.1], by linarith [hx.1.2, hclear.1.2]⟩,
      ⟨by linarith [hx.2.1, hclear.2.1], by linarith [hx.2.2, hclear.2.2]⟩⟩
  · rw [← equal_box_eq_translate_timeZeroDiamond, timeZeroDiamond, closure_prod_eq,
      closure_Ioo (neg_lt_neg hcd).ne, closure_Ioo hcd.ne]
    rintro _ ⟨x, hx, rfl⟩
    change x.1 ∈ Icc (-d) (-c) ∧ x.2 ∈ Icc c d at hx
    change (u < φR x.1 ∧ φR x.1 < u + ℓ) ∧ (v < φL x.2 ∧ φL x.2 < v + ℓ)
    dsimp only [u, v, ℓ]
    exact ⟨⟨by linarith [hR.monotone hx.1.1], by linarith [hR.monotone hx.1.2]⟩,
      ⟨by linarith [hL.monotone hx.2.1], by linarith [hL.monotone hx.2.2]⟩⟩

end CftAnyons
