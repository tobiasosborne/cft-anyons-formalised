/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingSector
import CftAnyons.ForMathlib.AddCircleLift
import CftAnyons.Results.Nets.CutChange
import CftAnyons.Results.Nets.GridCutLaw
import CftAnyons.Results.Nets.MovingVacuum.Moves
import CftAnyons.Results.Nets.PastedLocality
import CftAnyons.Results.Nets.RefinementGates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The gates of all stages intertwine pasted representations

Where the amplitude of a configuration does not vanish, its cuts have real lifts in cyclic order
with room for the middles of their stage. There the gates of all stages intertwine the pasted
representation at the reference cuts, rotated to the anchor of the configuration, with every pasted
representation at the cuts, and still do after one pass of moves to nearby cuts with the next
radius. No source is involved. So the same holds for the moving sector of every representation, and
the moving vacuum is one of them.

The two intertwining statements are proved together by induction on the stage: moving the cuts of
stage `k` to the radius of stage `k + 1` and then inserting one cut in every cell gives stage
`k + 1`. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

private theorem interleave_even_odd {n : ℕ} {α : Type*} (f : Fin (2 * n) → α) :
    interleave (fun i ↦ f (evenLabel i)) (fun i ↦ f (oddLabel i)) = f := by
  funext l
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l
  · rw [interleave_evenLabel]
  · rw [interleave_oddLabel]

namespace CircleNet.IsRotationCovariant

variable (hR : A.IsRotationCovariant R)

include hR

private theorem map_neg (s : ℝ) : R (-s) = star (R s) := by
  rw [Unitary.star_eq_inv]
  exact eq_inv_of_mul_eq_one_left (by rw [← hR.map_add, neg_add_cancel, hR.map_zero])

/-- Rotating an observable of an arc back by `s` turns gives one of the arc rotated back. -/
private theorem star_mul_mul_mem (s : ℝ) {I : ProperArc} {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) :
    star (R s : H →L[ℂ] H) * a * R s ∈ A.algebras (mobiusRot (2 * Real.pi * -s) • I) :=
  (hR.covariant (-s) I).subset ⟨a, ha, by simp [hR.map_neg]⟩

end CircleNet.IsRotationCovariant

namespace MovingVacuumData

variable (D : MovingVacuumData A R)

/-! ### The numbers of the schedule -/

private theorem q_real_pos : (0 : ℝ) < D.q := by exact_mod_cast D.q_pos

private theorem one_div_q_lt : 1 / (D.q : ℝ) < 1 / 16 := (D.le_gap 0).trans_lt (D.gap_lt 0)

/-- There are at least two reference cuts. Auxiliary to `module: moving-vacuum.lifts`. -/
theorem two_le_m : 2 ≤ D.m := by
  by_contra h
  have h₁ := D.gap_lt 0
  rw [nextCut, ite_eq_right (by rw [Fin.val_zero]; omega)] at h₁
  linarith

/-- Every stage has at least two cuts. Auxiliary to `module: moving-vacuum.lifts`. -/
theorem two_le_cutCount (k : ℕ) : 2 ≤ cutCount D.m k := by
  rw [cutCount_eq]
  exact D.two_le_m.trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem two_pow_mul_cutRadius (k : ℕ) : 2 ^ k * cutRadius D.q k = 1 / D.q / 16 := by
  have := D.q_real_pos.ne'
  rw [cutRadius]; field_simp

private theorem cutRadius_lt_one_div (k : ℕ) : cutRadius D.q k < 1 / 256 := by
  have h := le_mul_of_one_le_left (cutRadius_pos D.q_pos k).le
    (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ k)
  linarith [D.two_pow_mul_cutRadius k, D.one_div_q_lt]

private theorem cutJitter_zero : cutJitter D.q 0 = 1 / D.q / 64 := by
  have := D.q_real_pos.ne'
  rw [cutJitter]; field_simp

private theorem isTransition {n : ℕ} {k : ℕ} {x : Fin n → UnitAddCircle} {y : Fin n → ℝ}
    (hy : ∀ i, (y i : UnitAddCircle) = x i) (i : Fin n) :
    A.IsTwoCopyTransition (y i) (cutRadius D.q k) (cutRadius_pos D.q_pos k)
      (cutRadius_lt D.q_pos k) (D.W k (x i)) :=
  hy i ▸ D.isTransition_W k (y i) _ _

/-! ### Lifts -/

/-- Where the amplitude does not vanish the cuts have lifts in cyclic order, also after small moves.
`module: moving-vacuum.lifts` -/
theorem exists_lift (k : ℕ) {x x' : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1))
    (s : ℝ) (hs : (s : UnitAddCircle) = x 0) :
    ∃ y y' : Fin (cutCount D.m k) → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧
      (∀ i, (y' i : UnitAddCircle) = x' i) ∧ y 0 = s ∧
      (∀ i, |y' i - y i| ≤ cutRadius D.q (k + 1)) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧ IsCircleCuts y' (fun _ ↦ cutRadius D.q (k + 1)) ∧
      ∀ i, 3 / (4 * D.q) < 2 ^ k * (nextCut y i - y i) ∧
        2 ^ k * (nextCut y i - y i) < 5 / 64 := by
  obtain ⟨y, hy, hy₀, hgap⟩ :=
    exists_lift_of_cutLaw_ne_zero D.ξ_zero D.q_pos D.le_gap D.gap_lt k hx s hs
  choose δ hδ hδ' using fun i ↦ UnitAddCircle.exists_lift_abs_eq (x' i - x i)
  have hδ₁ (i) : |δ i| ≤ cutRadius D.q (k + 1) := (hδ' i).trans_le (hxx' i)
  have hq := D.q_real_pos
  have e₁ : 3 / (4 * (D.q : ℝ)) = 3 / 4 * (1 / D.q) := by field_simp
  have e₂ : 3 / (64 * (D.q : ℝ)) = 3 / 64 * (1 / D.q) := by field_simp
  have hq₁ : 0 < 1 / (D.q : ℝ) := by positivity
  have hq₂ := D.one_div_q_lt
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have hb (i) : 3 / (4 * D.q) < 2 ^ k * (nextCut y i - y i) ∧
      2 ^ k * (nextCut y i - y i) < 5 / 64 := by
    have hj : i.val / 2 ^ k < D.m := Nat.div_lt_of_lt_mul (i.isLt.trans_eq (cutCount_eq D.m k))
    have h := abs_le.1 (hgap i ⟨_, hj⟩ rfl)
    have h₁ := D.le_gap ⟨_, hj⟩
    have h₂ := D.gap_lt ⟨_, hj⟩
    rw [e₂] at h
    rw [e₁]
    exact ⟨by linarith, by linarith⟩
  have hρ := D.two_pow_mul_cutRadius k
  have hρ' := cutRadius_eq_two_mul D.q k
  refine ⟨y, fun i ↦ y i + δ i, hy, fun i ↦ ?_, hy₀, fun i ↦ ?_, ?_, ?_, hb⟩
  · rw [AddCircle.coe_add, hy, hδ, add_sub_cancel]
  · rw [add_sub_cancel_left]; exact hδ₁ i
  · refine ⟨fun _ ↦ cutRadius_pos D.q_pos k, fun _ ↦ cutRadius_lt D.q_pos k, fun i ↦ ?_⟩
    have h : 2 ^ k * (2 * cutRadius D.q k) < 2 ^ k * (nextCut y i - y i) := by
      linarith [(hb i).1]
    linarith [lt_of_mul_lt_mul_left h hP.le]
  · refine ⟨fun _ ↦ cutRadius_pos D.q_pos _, fun _ ↦ cutRadius_lt D.q_pos _, fun i ↦ ?_⟩
    have h : 2 ^ k * (2 * cutRadius D.q k) < 2 ^ k * (nextCut y i - y i) := by
      linarith [(hb i).1]
    have h' := nextCut_eq_add y (fun i ↦ y i + δ i) i
    beta_reduce at h'
    linarith [lt_of_mul_lt_mul_left h hP.le, abs_le.1 (hδ₁ i), abs_le.1 (hδ₁ (i + 1))]

/-! ### Stage zero -/

/-- At stage `0` the gates are an intertwiner at lifts next to the reference cuts. -/
private theorem exists_intertwiner_zero (hA : A.IsStronglyAdditive)
    {π₀ : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H D.m →L[ℂ] HilbertTensorPow H D.m)}
    (hπ₀ : A.IsPasted D.ξ D.r D.V π₀) {x : Fin D.m → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) 0 x ≠ 0) {s : ℝ} (hs : (s : UnitAddCircle) = x 0) :
    ∃ y : Fin D.m → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q 0) ∧
      ∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q 0) (fun i ↦ D.W 0 (x i)) π ∧
        A.IsNetIntertwiner (fun I a ↦ π₀ (mobiusRot (2 * Real.pi * -s) • I)
          (star (R s : H →L[ℂ] H) * a * R s)) π (D.cutGates 0 x).toContinuousLinearMap := by
  obtain ⟨y, hy, -, hyξ⟩ := exists_lift_near_of_cutLaw_zero_ne_zero D.ξ_zero D.q_pos hx s hs
  have hε := D.cutJitter_zero
  have hq := D.one_div_q_lt
  have hq₀ : 0 < 1 / (D.q : ℝ) := by have := D.q_real_pos; positivity
  have hρ := D.two_pow_mul_cutRadius 0
  rw [pow_zero, one_mul] at hρ
  have hyx (i) : ((y i - s : ℝ) : UnitAddCircle) = x i - x 0 := by
    rw [AddCircle.coe_sub, hy, hs]
  have hd (i) : |y i - s - D.ξ i| < cutJitter D.q 0 := by rw [sub_sub]; exact hyξ i
  obtain ⟨π, hπ, hG⟩ := CircleNet.intertwiner_moveGates hA D.two_le_m D.isCircleCuts
    D.isTransition_V (cutRadius_pos D.q_pos 0) (cutRadius_lt D.q_pos 0)
    (D.isTransition (k := 0) hyx)
    (fun i ↦ by linarith [hd i, D.jitter_add_radius_le i])
    (fun i j l ↦ by linarith [hd l, D.gap_lt i, D.r_le j])
    (J := .id ℂ _) ⟨π₀, hπ₀, fun _ _ _ ↦ rfl⟩
  obtain ⟨π', hπ', hf, -⟩ := hπ.rotate D.rotation s (W' := fun i ↦ D.W 0 (x i)) fun i η ↦ by
    have := D.covariant_W 0 (x i - x 0) s η
    rwa [hs, sub_add_cancel] at this
  simp only [sub_add_cancel] at hπ'
  refine ⟨y, hy, ⟨fun _ ↦ cutRadius_pos D.q_pos 0, fun _ ↦ cutRadius_lt D.q_pos 0, fun i ↦ ?_⟩,
    π', hπ', fun I a ha ↦ ?_⟩
  · rw [nextCut_eq_add D.ξ]
    linarith [abs_lt.1 (hd i), abs_lt.1 (hd (i + 1)), D.le_gap i]
  · have h₁ : (D.cutGates 0 x).toContinuousLinearMap = HilbertTensorPow.map D.m (R s : H →L[ℂ] H) *
        (moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m))).val := by
      refine ContinuousLinearMap.ext fun ζ ↦ (D.cutGates_zero_apply x ζ).trans ?_
      rw [show x (0 : Fin D.m) = (s : UnitAddCircle) from hs.symm, D.rotation.onCircle_coe]
      rfl
    obtain rfl := funext₂ hf
    rw [h₁]
    exact (CircleNet.isNetIntertwiner_conj (map_mem_unitary (R s).2)).comp
      (S := (moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m))).val)
      (fun I a ha ↦ hG _ _ (D.rotation.star_mul_mul_mem s ha)) I a ha

/-! ### From one stage to the next -/

section step

variable {ρ : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H D.m →L[ℂ] HilbertTensorPow H D.m)}

/-- If stage `k` is an intertwiner at some lifts of its cuts, the moves to nearby cuts with the next
radius make it one at all lifts of the new cuts. -/
private theorem moved_of_exists (hA : A.IsStronglyAdditive) (k : ℕ)
    {x x' : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1))
    (h : ∃ y : Fin (cutCount D.m k) → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧
      ∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π ∧
        A.IsNetIntertwiner ρ π (D.cutGates k x).toContinuousLinearMap)
    {y' : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y' i : UnitAddCircle) = x' i) (hc : IsCircleCuts y' fun _ ↦ cutRadius D.q (k + 1)) :
    (∃ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π) ∧
      ∀ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π →
        A.IsNetIntertwiner ρ π ((moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val ∘L
          (D.cutGates k x).toContinuousLinearMap) := by
  obtain ⟨w, hw, hcw, hJ⟩ := h
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨y, y₁, hy₀, hy₁, -, hδ, hc₀, hc₁, hgap⟩ := D.exists_lift k hx hxx' s hs
  obtain ⟨⟨π, hπ⟩, hπJ⟩ := CircleNet.intertwiner_of_lift hA (D.two_le_cutCount k) hcw hc₀
    (fun i ↦ (hy₀ i).trans (hw i).symm) hJ
  have hρ := cutRadius_eq_two_mul D.q k
  refine CircleNet.intertwiner_of_lift hA (D.two_le_cutCount k) hc₁ hc
    (fun i ↦ (hy i).trans (hy₁ i).symm)
    (CircleNet.intertwiner_moveGates hA (D.two_le_cutCount k) hc₀ (D.isTransition hy₀)
      (cutRadius_pos D.q_pos _) (cutRadius_lt D.q_pos _) (D.isTransition hy₁)
      (fun i ↦ by linarith [hδ i]) (fun i j l ↦ ?_) ⟨π, hπ, hπJ π hπ⟩)
  have h₁ := le_mul_of_one_le_left (sub_nonneg.2 (hc₀.lt_nextCut i).le)
    (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ k)
  linarith [(hgap i).2, hδ l, D.cutRadius_lt_one_div k, cutRadius_pos D.q_pos (k + 1)]

/-- If stage `k`, moved in place to the next radius, is an intertwiner at the old cuts of a
configuration of stage `k + 1`, then stage `k + 1` is one at some lifts of all cuts. -/
private theorem exists_intertwiner_succ (k : ℕ) {z : Fin (2 * cutCount D.m k) → UnitAddCircle}
    (hz : cutLaw D.ξ (cutJitter D.q) (k + 1) z ≠ 0)
    (h : ∀ u : Fin (cutCount D.m k) → ℝ, (∀ i, (u i : UnitAddCircle) = z (evenLabel i)) →
      IsCircleCuts u (fun _ ↦ cutRadius D.q (k + 1)) →
        ∃ π, A.IsPasted u (fun _ ↦ cutRadius D.q (k + 1))
            (fun i ↦ D.W (k + 1) (z (evenLabel i))) π ∧
          A.IsNetIntertwiner ρ π ((moveGates (fun i ↦ D.W k (z (evenLabel i)))
            fun i ↦ D.W (k + 1) (z (evenLabel i))).val ∘L
              (D.cutGates k (z ∘ evenLabel)).toContinuousLinearMap)) :
    ∃ y : Fin (2 * cutCount D.m k) → ℝ, (∀ l, (y l : UnitAddCircle) = z l) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q (k + 1)) ∧
      ∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q (k + 1)) (fun l ↦ D.W (k + 1) (z l)) π ∧
        A.IsNetIntertwiner ρ π (D.cutGates (k + 1) z).toContinuousLinearMap := by
  have key : ∃ y : Fin (2 * cutCount D.m k) → ℝ, (∀ l, (y l : UnitAddCircle) = z l) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q (k + 1)) ∧
      ∀ l, nextCut y l - y l + cutRadius D.q (k + 1) ≤ 1 / 8 := by
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (z 0)
    obtain ⟨y, -, hy, -, -, -, hc, -, hgap⟩ := D.exists_lift (k + 1) (x := z) (x' := z) hz
      (fun i ↦ by rw [sub_self, norm_zero]; exact (cutRadius_pos D.q_pos _).le) s hs
    refine ⟨y, hy, hc, fun l ↦ ?_⟩
    have h₁ := le_mul_of_one_le_left (sub_nonneg.2 (hc.lt_nextCut l).le)
      (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ (k + 1))
    have h₂ := h₁.trans_lt (hgap l).2
    exact (by linarith [D.cutRadius_lt_one_div (k + 1)] :
      (nextCut y l - y l) + cutRadius D.q (k + 1) ≤ 1 / 8)
  obtain ⟨y, hy, hc, hgap⟩ := key
  obtain ⟨u, t, rfl⟩ : ∃ u t, y = interleave u t := ⟨_, _, (interleave_even_odd y).symm⟩
  have hu (i) : (u i : UnitAddCircle) = z (evenLabel i) := by
    rw [← hy, interleave_evenLabel]
  have ht (i) : (t i : UnitAddCircle) = z (oddLabel i) := by
    rw [← hy, interleave_oddLabel]
  have hρ := cutRadius_pos D.q_pos (k + 1)
  have hρ' := cutRadius_lt D.q_pos (k + 1)
  have g₀ (i) := hc.gap (evenLabel i)
  have g₁ (i) := hc.gap (oddLabel i)
  have l₀ (i) := hgap (evenLabel i)
  have l₁ (i) := hgap (oddLabel i)
  simp only [CircleNet.nextCut_evenLabel, CircleNet.nextCut_oddLabel, interleave_evenLabel,
    interleave_oddLabel] at g₀ g₁ l₀ l₁
  have hcu : IsCircleCuts u (fun _ ↦ cutRadius D.q (k + 1)) :=
    ⟨fun _ ↦ hρ, fun _ ↦ hρ', fun i ↦ by linarith [g₀ i, g₁ i]⟩
  obtain ⟨π, hπ, hJ⟩ := h u hu hcu
  obtain ⟨-, hG, -, hπ'⟩ := hπ.insert_all hcu (D.isTransition hu) (fun _ ↦ hρ) (fun _ ↦ hρ')
    g₀ g₁ (fun i ↦ by linarith [l₀ i]) (fun i ↦ by linarith [l₁ i]) (D.isTransition ht)
    (S := fun i ↦ D.S (z (oddLabel i))) (fun i I hI a ha ↦ by
      rw [← ht]
      refine D.absorb (t i) a (A.algebras.monotone (hI.trans ?_) ha)
      exact image_mono (Ioo_subset_Ioo (by linarith [l₀ i]) (by linarith [l₁ i])))
    (insertGates_val _ _)
  rw [interleave_even_odd fun _ ↦ cutRadius D.q (k + 1),
    interleave_even_odd fun l ↦ D.W (k + 1) (z l)] at hπ'
  exact ⟨_, hy, hc, _, hπ', (CircleNet.isNetIntertwiner_conj hG).comp
    ((CircleNet.isNetIntertwiner_fillSlots evenLabel A.vacuum A.vacuum_norm).comp hJ)⟩

end step

variable {π₀ : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H D.m →L[ℂ] HilbertTensorPow H D.m)}

private theorem exists_intertwiner (hA : A.IsStronglyAdditive) (hπ₀ : A.IsPasted D.ξ D.r D.V π₀)
    {s : ℝ} : ∀ (k : ℕ) {x : Fin (cutCount D.m k) → UnitAddCircle}
      (_ : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (_ : (s : UnitAddCircle) = x 0),
    ∃ y : Fin (cutCount D.m k) → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧
      ∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π ∧
        A.IsNetIntertwiner (fun I a ↦ π₀ (mobiusRot (2 * Real.pi * -s) • I)
          (star (R s : H →L[ℂ] H) * a * R s)) π (D.cutGates k x).toContinuousLinearMap
  | 0, _, hx, hs => D.exists_intertwiner_zero hA hπ₀ hx hs
  | k + 1, z, hz, hs => D.exists_intertwiner_succ k hz fun u hu hc ↦ by
    have hF := (mul_ne_zero_iff.1 hz).1
    obtain ⟨⟨π, hπ⟩, hJ⟩ := D.moved_of_exists hA k (x' := z ∘ evenLabel) hF
      (fun i ↦ by rw [sub_self, norm_zero]; exact (cutRadius_pos D.q_pos _).le)
      (exists_intertwiner hA hπ₀ k hF (hs.trans (D.comp_evenLabel_zero z).symm)) hu hc
    exact ⟨π, hπ, hJ π hπ⟩

/-- Where the amplitude does not vanish there is a pasted representation at every choice of lifts of
the cuts. The gates of all stages intertwine the pasted representation at the reference cuts,
rotated to cut `0`, with every such representation.
Auxiliary to `module: moving-vacuum.intertwines`. -/
theorem isNetIntertwiner_cutGates (hA : A.IsStronglyAdditive) (hπ₀ : A.IsPasted D.ξ D.r D.V π₀)
    (k : ℕ) {x : Fin (cutCount D.m k) → UnitAddCircle} (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0)
    {s : ℝ} (hs : (s : UnitAddCircle) = x 0) {y : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y i : UnitAddCircle) = x i) (hc : IsCircleCuts y fun _ ↦ cutRadius D.q k) :
    (∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π) ∧
      ∀ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π →
        A.IsNetIntertwiner (fun I a ↦ π₀ (mobiusRot (2 * Real.pi * -s) • I)
          (star (R s : H →L[ℂ] H) * a * R s)) π (D.cutGates k x).toContinuousLinearMap := by
  obtain ⟨w, hw, hcw, hJ⟩ := D.exists_intertwiner hA hπ₀ k hx hs
  exact CircleNet.intertwiner_of_lift hA (D.two_le_cutCount k) hcw hc
    (fun i ↦ (hy i).trans (hw i).symm) hJ

/-- Where the amplitude does not vanish, the gates of all stages still intertwine after one pass of
moves to cuts at distance at most the next radius, which becomes the radius of the new cuts.
Auxiliary to `module: moving-vacuum.moved`. -/
theorem isNetIntertwiner_moveGates_cutGates (hA : A.IsStronglyAdditive)
    (hπ₀ : A.IsPasted D.ξ D.r D.V π₀) (k : ℕ) {x x' : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1))
    {s : ℝ} (hs : (s : UnitAddCircle) = x 0) {y' : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y' i : UnitAddCircle) = x' i) (hc : IsCircleCuts y' fun _ ↦ cutRadius D.q (k + 1)) :
    (∃ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π) ∧
      ∀ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π →
        A.IsNetIntertwiner (fun I a ↦ π₀ (mobiusRot (2 * Real.pi * -s) • I)
          (star (R s : H →L[ℂ] H) * a * R s)) π
          ((moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val ∘L
            (D.cutGates k x).toContinuousLinearMap) :=
  D.moved_of_exists hA k hx hxx' (D.exists_intertwiner hA hπ₀ k hx hs) hy hc

end MovingVacuumData

/-! ### The moving sector -/

namespace MovingSectorData

variable {D : MovingVacuumData A R} {ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
  (E : MovingSectorData D ρ)

/-- The reference isometry after the rotation back by `s` turns intertwines `ρ` with the pasted
representation at the reference cuts, rotated by `s` turns. -/
private theorem isNetIntertwiner_anchor (s : ℝ)
    {π₀ : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H D.m →L[ℂ] HilbertTensorPow H D.m)}
    (hJ : A.IsNetIntertwiner ρ π₀ E.J.toContinuousLinearMap) :
    A.IsNetIntertwiner ρ (fun I a ↦ π₀ (mobiusRot (2 * Real.pi * -s) • I)
      (star (R s : H →L[ℂ] H) * a * R s))
      (E.J.toContinuousLinearMap ∘L (E.rot ((-s : ℝ) : UnitAddCircle) : K →L[ℂ] K)) := by
  intro I a ha
  have h := E.covariant_rot (-s) I a ha
  rw [D.rotation.map_neg, Unitary.coe_star, star_star] at h
  rw [← ContinuousLinearMap.comp_assoc, hJ _ _ (D.rotation.star_mul_mul_mem s ha), ← h,
    ContinuousLinearMap.comp_assoc, CircleNet.isNetIntertwiner_conj (E.rot _).2 I a ha,
    ContinuousLinearMap.comp_assoc]

variable (hA : A.IsStronglyAdditive) (k : ℕ)
include hA

/-- Where the amplitude does not vanish there is a pasted representation at every choice of lifts of
the cuts, and the moving sector intertwines its representation with every such representation.
Auxiliary to `module: moving-vacuum.intertwines` and `module: moving-sector.intertwines`. -/
theorem exists_isPasted_and_isNetIntertwiner {x : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) {y : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y i : UnitAddCircle) = x i) (hc : IsCircleCuts y fun _ ↦ cutRadius D.q k) :
    (∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π) ∧
      ∀ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π →
        A.IsNetIntertwiner ρ π (E.movingSector k x).toContinuousLinearMap := by
  obtain ⟨π₀, hπ₀, hJ⟩ := E.isNetIntertwiner_J
  obtain ⟨h, hG⟩ := D.isNetIntertwiner_cutGates hA hπ₀ k hx (hy 0) hy hc
  refine ⟨h, fun π hπ ↦ ?_⟩
  have := (hG π hπ).comp (E.isNetIntertwiner_anchor (y 0) hJ)
  rwa [AddCircle.coe_neg, hy] at this

/-- Where the amplitude does not vanish, the moving sector still intertwines after one pass of moves
to cuts at distance at most the next radius, which becomes the radius of the new cuts.
Auxiliary to `module: moving-vacuum.moved` and `module: moving-sector.moved`. -/
theorem exists_isPasted_and_isNetIntertwiner_moveGates
    {x x' : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1))
    {y' : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y' i : UnitAddCircle) = x' i) (hc : IsCircleCuts y' fun _ ↦ cutRadius D.q (k + 1)) :
    (∃ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π) ∧
      ∀ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π →
        A.IsNetIntertwiner ρ π ((moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val ∘L
          (E.movingSector k x).toContinuousLinearMap) := by
  obtain ⟨π₀, hπ₀, hJ⟩ := E.isNetIntertwiner_J
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨h, hG⟩ := D.isNetIntertwiner_moveGates_cutGates hA hπ₀ k hx hxx' hs hy hc
  refine ⟨h, fun π hπ ↦ ?_⟩
  have := (hG π hπ).comp (E.isNetIntertwiner_anchor s hJ)
  rwa [AddCircle.coe_neg, show (s : UnitAddCircle) = x 0 from hs] at this

end MovingSectorData

end CftAnyons
