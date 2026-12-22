/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingVacuum
import CftAnyons.Results.Nets.CutChange
import CftAnyons.Results.Nets.GridCutLaw
import CftAnyons.Results.Nets.PastedLocality
import CftAnyons.Results.Nets.PastedRepresentation
import CftAnyons.Results.Nets.RefinementGates
import CftAnyons.Results.Nets.TensorSlotExtension
import CftAnyons.Results.Nets.TransitionGateRules
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The moving vacuum intertwines the vacuum with the pasted representation at the cuts

Where the amplitude of a configuration does not vanish, its cuts have real lifts in cyclic order
with room for the middles of their stage. There the moving vacuum intertwines the vacuum with every
pasted representation at the cuts, and still does after one pass of moves to nearby cuts with the
next radius. For every configuration the moving vacuum is covariant under the rotations and strongly
continuous.

The two intertwining statements are proved together by induction on the stage: moving the cuts of
stage `k` to the radius of stage `k + 1` and then inserting one cut in every cell gives stage
`k + 1`. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

/-! ### Cuts and their lifts -/

section lifts

variable {n : ℕ} [NeZero n]

/-- Every point of the circle has a lift with the same distance to zero. -/
private theorem exists_lift_abs_eq (u : UnitAddCircle) :
    ∃ δ : ℝ, (δ : UnitAddCircle) = u ∧ |δ| = ‖u‖ := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨a - round a, ?_, (UnitAddCircle.norm_eq (x := a)).symm⟩
  have h₀ : ((round a : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round a, by simp⟩
  rw [AddCircle.coe_sub, h₀, sub_zero]

private theorem sub_one_ne (hn : 2 ≤ n) (i : Fin n) : i - 1 ≠ i := fun h ↦ by
  have h₁ := congrArg Fin.val (sub_eq_self.1 h)
  rw [Fin.coe_ofNat_eq_mod, Fin.val_zero, Nat.mod_eq_of_lt hn] at h₁
  exact one_ne_zero h₁

/-- Displaced cuts have displaced next cuts, also at the seam. -/
private theorem nextCut_eq_add (x x' : Fin n → ℝ) (i : Fin n) :
    nextCut x' i = nextCut x i + (x' (i + 1) - x (i + 1)) := by
  unfold nextCut
  split_ifs with h
  · ring
  · have h₀ : i + 1 = 0 := Fin.ext (by
      rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Fin.val_zero,
        show i.val + 1 = n by omega, Nat.mod_self])
    rw [h₀]; ring

private theorem IsCircleCuts.lt_nextCut {x r : Fin n → ℝ} (h : IsCircleCuts x r) (i : Fin n) :
    x i < nextCut x i := by
  linarith [h.gap i, h.pos i, h.pos (i + 1)]

omit [NeZero n] in
private theorem interleave_even_odd {α : Type*} (f : Fin (2 * n) → α) :
    interleave (fun i ↦ f (evenLabel i)) (fun i ↦ f (oddLabel i)) = f := by
  funext l
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l
  · rw [interleave_evenLabel]
  · rw [interleave_oddLabel]

end lifts

namespace MovingVacuumData

variable (D : MovingVacuumData A R)

/-! ### The numbers of the schedule -/

private theorem q_real_pos : (0 : ℝ) < D.q := by exact_mod_cast D.q_pos

private theorem one_div_q_lt : 1 / (D.q : ℝ) < 1 / 16 := (D.le_gap 0).trans_lt (D.gap_lt 0)

private theorem two_le_m : 2 ≤ D.m := by
  by_contra h
  have h₁ := D.gap_lt 0
  rw [nextCut, ite_eq_right (by rw [Fin.val_zero]; omega)] at h₁
  linarith

private theorem two_le_cutCount (k : ℕ) : 2 ≤ cutCount D.m k := by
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
  choose δ hδ hδ' using fun i ↦ exists_lift_abs_eq (x' i - x i)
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

/-! ### Change of the lifts -/

/-- An intertwiner for one pasted representation at some lifts of the cuts is one for every pasted
representation at all lifts, and there is one at all lifts. -/
private theorem intertwiner_of_lift (hA : A.IsStronglyAdditive) {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {y w r : Fin n → ℝ} (hy : IsCircleCuts y r) (hw : IsCircleCuts w r)
    (h : ∀ i, (w i : UnitAddCircle) = y i) {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {J : H →L[ℂ] HilbertTensorPow H n}
    (hJ : ∃ π, A.IsPasted y r W π ∧ A.IsVacuumIntertwiner π J) :
    (∃ π, A.IsPasted w r W π) ∧ ∀ π, A.IsPasted w r W π → A.IsVacuumIntertwiner π J := by
  obtain ⟨π₀, h₀, hJ⟩ := hJ
  have h₁ := h₀.of_lift hy.lt_nextCut hw.lt_nextCut h
  refine ⟨⟨π₀, h₁⟩, fun π hπ I a ha ↦ ?_⟩
  rw [hπ.eqOn hA hn hw h₁ I ha]
  exact hJ I a ha

/-- One pass of moves carries an intertwiner at the old cuts to one at the new cuts. -/
private theorem intertwiner_moveGates (hA : A.IsStronglyAdditive) {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {x r x' : Fin n → ℝ} {ρ : ℝ} (hx : IsCircleCuts x r) {V V' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hV : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (V i))
    (h₀ : 0 < ρ) (h₁ : ρ < 1 / 8) (hV' : ∀ i, A.IsTwoCopyTransition (x' i) ρ h₀ h₁ (V' i))
    (hn' : ∀ i, |x' i - x i| + ρ ≤ r i)
    (hs : ∀ i j l, nextCut x i - x i + r j + |x' l - x l| ≤ 1 / 8)
    {J : H →L[ℂ] HilbertTensorPow H n}
    (hJ : ∃ π, A.IsPasted x r V π ∧ A.IsVacuumIntertwiner π J) :
    ∃ π, A.IsPasted x' (fun _ ↦ ρ) V' π ∧ A.IsVacuumIntertwiner π ((moveGates V V').val ∘L J) := by
  obtain ⟨π, hπ, hJ⟩ := hJ
  have hs' (i j) : nextCut x i - x i + r j ≤ 1 / 8 :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hs i j i)
  obtain ⟨-, hG, hπ'⟩ := hπ.change_all hA hx hV (fun _ ↦ h₀) (fun _ ↦ h₁)
    (fun i ↦ by linarith [hn' i, neg_abs_le (x' i - x i)])
    (fun i ↦ by linarith [hn' i, le_abs_self (x' i - x i)])
    (fun i ↦ by linarith [hs' i i])
    (fun i ↦ by
      rw [nextCut_eq_add x]
      linarith [hs i i (i + 1), le_abs_self (x' (i + 1) - x (i + 1))])
    (fun i ↦ by linarith [hs' i (i + 1)])
    (fun i ↦ by linarith [hs i (i + 1) i, neg_abs_le (x' i - x i)])
    hV' (sub_one_ne hn) (moveGates_val V V' (sub_one_ne hn))
  exact ⟨_, hπ', CircleNet.intertwiner_conj hG hJ⟩

/-! ### Stage zero -/

/-- At stage `0` the moving vacuum is an intertwiner at lifts next to the reference cuts. -/
private theorem exists_intertwiner_zero (hA : A.IsStronglyAdditive) {x : Fin D.m → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) 0 x ≠ 0) :
    ∃ y : Fin D.m → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q 0) ∧
      ∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q 0) (fun i ↦ D.W 0 (x i)) π ∧
        A.IsVacuumIntertwiner π (D.movingVacuum 0 x).toContinuousLinearMap := by
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨y, hy, -, hyξ⟩ := exists_lift_near_of_cutLaw_zero_ne_zero D.ξ_zero D.q_pos hx s hs
  have hε := D.cutJitter_zero
  have hq := D.one_div_q_lt
  have hq₀ : 0 < 1 / (D.q : ℝ) := by have := D.q_real_pos; positivity
  have hρ := D.two_pow_mul_cutRadius 0
  rw [pow_zero, one_mul] at hρ
  have hyx (i) : ((y i - s : ℝ) : UnitAddCircle) = x i - x 0 := by
    rw [AddCircle.coe_sub, hy]; exact congrArg _ hs
  have hd (i) : |y i - s - D.ξ i| < cutJitter D.q 0 := by rw [sub_sub]; exact hyξ i
  obtain ⟨π, hπ, hJ⟩ := intertwiner_moveGates hA D.two_le_m D.isCircleCuts
    D.isTransition_V (cutRadius_pos D.q_pos 0) (cutRadius_lt D.q_pos 0)
    (D.isTransition (k := 0) hyx)
    (fun i ↦ by linarith [hd i, D.jitter_add_radius_le i])
    (fun i j l ↦ by linarith [hd l, D.gap_lt i, D.r_le j]) D.isVacuumIntertwiner_J
  obtain ⟨π', hπ', -, hJ'⟩ := hπ.rotate D.rotation s (W' := fun i ↦ D.W 0 (x i)) fun i η ↦ by
    have := D.covariant_W 0 (x i - x 0) s η
    rwa [show (s : UnitAddCircle) = x 0 from hs, sub_add_cancel] at this
  simp only [sub_add_cancel] at hπ'
  refine ⟨y, hy, ⟨fun _ ↦ cutRadius_pos D.q_pos 0, fun _ ↦ cutRadius_lt D.q_pos 0, fun i ↦ ?_⟩,
    π', hπ', ?_⟩
  · rw [nextCut_eq_add D.ξ]
    linarith [abs_lt.1 (hd i), abs_lt.1 (hd (i + 1)), D.le_gap i]
  · have h₁ : D.rotation.onCircle (x (0 : Fin D.m)) = R s := by
      rw [← show (s : UnitAddCircle) = x 0 from hs, D.rotation.onCircle_coe]
    have h₂ : D.rotation.onCircle (-x (0 : Fin D.m)) = star (R s) := by
      rw [← show (s : UnitAddCircle) = x 0 from hs, ← AddCircle.coe_neg, D.rotation.onCircle_coe,
        Unitary.star_eq_inv]
      exact eq_inv_of_mul_eq_one_left (by
        rw [← D.rotation.map_add, neg_add_cancel, D.rotation.map_zero])
    have h₃ : (D.movingVacuum 0 x).toContinuousLinearMap =
        HilbertTensorPow.map D.m (R s : H →L[ℂ] H) ∘L
          ((moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m))).val ∘L
            D.J.toContinuousLinearMap) ∘L star (R s : H →L[ℂ] H) := by
      refine ContinuousLinearMap.ext fun η ↦ (D.movingVacuum_zero_apply x η).trans ?_
      rw [h₁, h₂]
      rfl
    rw [h₃]
    exact hJ' _ hJ

/-! ### From one stage to the next -/

/-- If stage `k` is an intertwiner at some lifts of its cuts, the moves to nearby cuts with the next
radius make it one at all lifts of the new cuts. -/
private theorem moved_of_exists (hA : A.IsStronglyAdditive) (k : ℕ)
    {x x' : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1))
    (h : ∃ y : Fin (cutCount D.m k) → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧
      ∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π ∧
        A.IsVacuumIntertwiner π (D.movingVacuum k x).toContinuousLinearMap)
    {y' : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y' i : UnitAddCircle) = x' i) (hc : IsCircleCuts y' fun _ ↦ cutRadius D.q (k + 1)) :
    (∃ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π) ∧
      ∀ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π →
        A.IsVacuumIntertwiner π ((moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val ∘L
          (D.movingVacuum k x).toContinuousLinearMap) := by
  obtain ⟨w, hw, hcw, hJ⟩ := h
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨y, y₁, hy₀, hy₁, -, hδ, hc₀, hc₁, hgap⟩ := D.exists_lift k hx hxx' s hs
  obtain ⟨⟨π, hπ⟩, hπJ⟩ := intertwiner_of_lift hA (D.two_le_cutCount k) hcw hc₀
    (fun i ↦ (hy₀ i).trans (hw i).symm) hJ
  have hρ := cutRadius_eq_two_mul D.q k
  refine intertwiner_of_lift hA (D.two_le_cutCount k) hc₁ hc (fun i ↦ (hy i).trans (hy₁ i).symm)
    (intertwiner_moveGates hA (D.two_le_cutCount k) hc₀ (D.isTransition hy₀)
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
          A.IsVacuumIntertwiner π ((moveGates (fun i ↦ D.W k (z (evenLabel i)))
            fun i ↦ D.W (k + 1) (z (evenLabel i))).val ∘L
              (D.movingVacuum k (z ∘ evenLabel)).toContinuousLinearMap)) :
    ∃ y : Fin (2 * cutCount D.m k) → ℝ, (∀ l, (y l : UnitAddCircle) = z l) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q (k + 1)) ∧
      ∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q (k + 1)) (fun l ↦ D.W (k + 1) (z l)) π ∧
        A.IsVacuumIntertwiner π (D.movingVacuum (k + 1) z).toContinuousLinearMap := by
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
  exact ⟨_, hy, hc, _, hπ', CircleNet.intertwiner_conj hG
    (CircleNet.intertwiner_fillSlots evenLabel A.vacuum A.vacuum_norm hJ)⟩

private theorem exists_intertwiner (hA : A.IsStronglyAdditive) : ∀ (k : ℕ)
    {x : Fin (cutCount D.m k) → UnitAddCircle} (_ : cutLaw D.ξ (cutJitter D.q) k x ≠ 0),
    ∃ y : Fin (cutCount D.m k) → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧
      IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧
      ∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π ∧
        A.IsVacuumIntertwiner π (D.movingVacuum k x).toContinuousLinearMap
  | 0, _, hx => D.exists_intertwiner_zero hA hx
  | k + 1, z, hz => D.exists_intertwiner_succ k hz fun u hu hc ↦ by
    have hF := (mul_ne_zero_iff.1 hz).1
    obtain ⟨⟨π, hπ⟩, hJ⟩ := D.moved_of_exists hA k (x' := z ∘ evenLabel) hF
      (fun i ↦ by rw [sub_self, norm_zero]; exact (cutRadius_pos D.q_pos _).le)
      (exists_intertwiner hA k hF) hu hc
    exact ⟨π, hπ, hJ π hπ⟩

/-! ### The intertwining property -/

/-- Where the amplitude does not vanish there is a pasted representation at every choice of lifts of
the cuts, and the moving vacuum intertwines the vacuum with every such representation.
`module: moving-vacuum.intertwines` -/
theorem isVacuumIntertwiner (hA : A.IsStronglyAdditive) (k : ℕ)
    {x : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) {y : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y i : UnitAddCircle) = x i) (hc : IsCircleCuts y fun _ ↦ cutRadius D.q k) :
    (∃ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π) ∧
      ∀ π, A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π →
        A.IsVacuumIntertwiner π (D.movingVacuum k x).toContinuousLinearMap := by
  obtain ⟨w, hw, hcw, hJ⟩ := D.exists_intertwiner hA k hx
  exact intertwiner_of_lift hA (D.two_le_cutCount k) hcw hc (fun i ↦ (hy i).trans (hw i).symm) hJ

/-- Where the amplitude does not vanish, the moving vacuum still intertwines after one pass of moves
to cuts at distance at most the next radius, which becomes the radius of the new cuts.
`module: moving-vacuum.moved` -/
theorem isVacuumIntertwiner_moveGates (hA : A.IsStronglyAdditive) (k : ℕ)
    {x x' : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1))
    {y' : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y' i : UnitAddCircle) = x' i) (hc : IsCircleCuts y' fun _ ↦ cutRadius D.q (k + 1)) :
    (∃ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π) ∧
      ∀ π, A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π →
        A.IsVacuumIntertwiner π ((moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val ∘L
          (D.movingVacuum k x).toContinuousLinearMap) :=
  D.moved_of_exists hA k hx hxx' (D.exists_intertwiner hA k hx) hy hc

/-! ### Covariance -/

/-- The moving vacuum is covariant under all rotations, for every configuration.
`module: moving-vacuum.covariant` -/
theorem movingVacuum_covariant (u : ℝ) (η : H) (k : ℕ) (x : Fin (cutCount D.m k) → UnitAddCircle) :
    D.movingVacuum k (fun i ↦ x i + u) ((R u : H →L[ℂ] H) η) =
      HilbertTensorPow.map _ (R u : H →L[ℂ] H) (D.movingVacuum k x η) := by
  induction k with
  | zero =>
    have h₁ : D.rotation.onCircle (x (0 : Fin D.m) + u) =
        R u * D.rotation.onCircle (x (0 : Fin D.m)) := by
      rw [add_comm, D.rotation.onCircle_add, D.rotation.onCircle_coe]
    have h₂ : D.rotation.onCircle (-(x (0 : Fin D.m) + u)) * R u =
        D.rotation.onCircle (-x (0 : Fin D.m)) := by
      rw [← D.rotation.onCircle_coe u, ← D.rotation.onCircle_add, neg_add, neg_add_cancel_right]
    have h₃ := congrArg (fun T : unitary (H →L[ℂ] H) ↦ (T : H →L[ℂ] H) η) h₂
    refine (D.movingVacuum_zero_apply _ _).trans
      (Eq.trans ?_ (congrArg _ (D.movingVacuum_zero_apply x η).symm))
    simp only [add_sub_add_right_eq_sub, h₁, Submonoid.coe_mul, HilbertTensorPow.map_mul,
      mul_apply_eq_comp] at h₃ ⊢
    rw [h₃]
    rfl
  | succ k ih =>
    refine (D.movingVacuum_succ_apply k _ _).trans
      (Eq.trans ?_ (congrArg _ (D.movingVacuum_succ_apply k x η).symm))
    have h₁ := moveGates_mul_map (R u) (fun i η ↦ D.covariant_W k (x (evenLabel i)) u η)
      fun i η ↦ D.covariant_W (k + 1) (x (evenLabel i)) u η
    have h₂ := map_fillSlots (evenLabel (n := cutCount D.m k)) A.vacuum_norm (D.rotation.vacuum u)
    have h₃ := insertGates_mul_map (R u) (fun i η ↦ D.covariant_S (x (oddLabel i)) u η)
      fun i η ↦ D.covariant_W (k + 1) (x (oddLabel i)) u η
    have e₁ (w) := congrArg (fun T : HilbertTensorPow H _ →L[ℂ] _ ↦ T w) h₁
    have e₂ (w) := congrArg (fun T : HilbertTensorPow H _ →L[ℂ] _ ↦ T w) h₂
    have e₃ (w) := congrArg (fun T : HilbertTensorPow H _ →L[ℂ] _ ↦ T w) h₃
    refine Eq.trans (congrArg _ (congrArg _ (congrArg _ (ih (x ∘ evenLabel))))) ?_
    refine Eq.trans (congrArg _ (congrArg _ (e₁ _))) ?_
    exact (congrArg _ (e₂ _).symm).trans (e₃ _)

/-! ### Continuity -/

/-- A strongly continuous family of unitaries, applied to a continuous family of vectors. -/
private theorem continuous_unitary_apply {X K : Type*} [TopologicalSpace X] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {U : X → unitary (K →L[ℂ] K)}
    (hU : ∀ η, Continuous fun x ↦ (U x : K →L[ℂ] K) η) {v : X → K} (hv : Continuous v) :
    Continuous fun x ↦ (U x : K →L[ℂ] K) (v x) :=
  continuous_iff_continuousAt.2 fun x₀ ↦ ((hU (v x₀)).tendsto x₀).congr_dist <| by
    have h (x) : dist ((U x : K →L[ℂ] K) (v x₀)) ((U x : K →L[ℂ] K) (v x)) = dist (v x₀) (v x) :=
      (Unitary.linearIsometryEquiv (U x)).dist_map _ _
    simp only [h]
    simpa using (tendsto_const_nhds (x := v x₀)).dist (hv.tendsto x₀)

/-- The gate between covariant families on the circle is strongly continuous in both points. -/
private theorem continuous_gate (hR : A.IsRotationCovariant R)
    {T T' : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hT : ∀ x (u : ℝ) η, T (x + u) ((R u : H →L[ℂ] H) η) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (T x η))
    (hT' : ∀ x (u : ℝ) η, T' (x + u) ((R u : H →L[ℂ] H) η) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (T' x η)) (z : H ⊗̂ H) :
    Continuous fun p : UnitAddCircle × UnitAddCircle ↦ (transitionGate (T p.1) (T' p.2)).val z := by
  have hq : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenQuotientMap_mk
  refine (hq.prodMap hq).isQuotientMap.continuous_iff.2 ?_
  exact continuous_transitionGate hR (S := fun x ↦ T x) (S' := fun x ↦ T' x)
    (fun u x η ↦ by rw [AddCircle.coe_add]; exact hT x u η)
    (fun u x η ↦ by rw [AddCircle.coe_add]; exact hT' x u η) z

private theorem continuous_moveGates {n : ℕ} [NeZero n] (hn : 2 ≤ n) {X : Type*}
    [TopologicalSpace X] {V V' : X → Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hc : ∀ i z, Continuous fun s ↦ (transitionGate (V s i) (V' s i)).val z)
    (z : HilbertTensorPow H n) : Continuous fun s ↦ (moveGates (V s) (V' s)).val z := by
  have hi := sub_one_ne hn
  have h (l : List (Fin n)) := continuous_prod_gates (p := fun i ↦ i - 1) (q := id) hi hc l
  simp only [moveGates_val _ _ hi, mul_apply_eq_comp]
  exact continuous_unitary_apply (U := fun s ↦ ⟨_, prod_gates_mem_unitary (p := fun i ↦ i - 1)
    (q := id) hi (V s) (V' s) _⟩) (h _) (h _ z)

private theorem continuous_movingVacuum_zero (η : H) :
    Continuous fun x : Fin D.m → UnitAddCircle ↦ D.movingVacuum 0 x η := by
  have h₀ (i : Fin D.m) : Continuous fun x : Fin D.m → UnitAddCircle ↦ x i := continuous_apply i
  have hV (i : Fin D.m) (z : H ⊗̂ H) : Continuous fun x : Fin D.m → UnitAddCircle ↦
      (transitionGate (D.V i) (D.W 0 (x i - x 0))).val z := by
    have hφ : Continuous fun x : Fin D.m → UnitAddCircle ↦ ((0 : UnitAddCircle), x i - x 0) :=
      continuous_const.prodMk ((h₀ i).sub (h₀ 0))
    have h := (continuous_gate D.rotation (D.covariant_W 0) (D.covariant_W 0)
      (D.W 0 0 ((D.V i).symm z))).comp hφ
    simpa only [Function.comp_def, transitionGate_apply, LinearIsometryEquiv.symm_apply_apply]
      using h
  have h₁ : Continuous fun x : Fin D.m → UnitAddCircle ↦
      D.J ((D.rotation.onCircle (-x 0) : H →L[ℂ] H) η) :=
    D.J.continuous.comp ((D.rotation.continuous_onCircle η).comp (h₀ 0).neg)
  have h₂ := continuous_unitary_apply (continuous_moveGates D.two_le_m hV) h₁
  exact continuous_unitary_apply (U := fun x : Fin D.m → UnitAddCircle ↦
    ⟨HilbertTensorPow.map D.m (D.rotation.onCircle (x 0) : H →L[ℂ] H),
      map_mem_unitary (D.rotation.onCircle (x 0)).2⟩)
    (fun w ↦ continuous_map (fun ζ ↦ (D.rotation.continuous_onCircle ζ).comp (h₀ 0)) w) h₂

private theorem continuous_movingVacuum_succ (k : ℕ) (η : H)
    (ih : Continuous fun x ↦ D.movingVacuum k x η) :
    Continuous fun z : Fin (2 * cutCount D.m k) → UnitAddCircle ↦ D.movingVacuum (k + 1) z η := by
  have hl (f : Fin (cutCount D.m k) ↪ Fin (2 * cutCount D.m k)) (i : Fin (cutCount D.m k)) :
      Continuous fun z : Fin (2 * cutCount D.m k) → UnitAddCircle ↦ (z (f i), z (f i)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  have h₀ : Continuous fun z : Fin (2 * cutCount D.m k) → UnitAddCircle ↦
      D.movingVacuum k (z ∘ evenLabel) η :=
    ih.comp (continuous_pi fun i ↦ continuous_apply (evenLabel i))
  have h₁ : Continuous fun z : Fin (2 * cutCount D.m k) → UnitAddCircle ↦
      (moveGates (fun i ↦ D.W k (z (evenLabel i))) fun i ↦ D.W (k + 1) (z (evenLabel i))).val
        (D.movingVacuum k (z ∘ evenLabel) η) :=
    continuous_unitary_apply (continuous_moveGates (D.two_le_cutCount k) fun i w ↦
      (continuous_gate D.rotation (D.covariant_W k) (D.covariant_W (k + 1)) w).comp
        (hl evenLabel i)) h₀
  have h₂ (w) : Continuous fun z : Fin (2 * cutCount D.m k) → UnitAddCircle ↦
      (insertGates (fun i ↦ D.S (z (oddLabel i))) fun i ↦ D.W (k + 1) (z (oddLabel i))).val w := by
    simp only [insertGates_val]
    exact continuous_prod_gates (fun i ↦ evenLabel_ne_oddLabel i i) (fun i w ↦
      (continuous_gate D.rotation D.covariant_S (D.covariant_W (k + 1)) w).comp
        (hl oddLabel i)) _ w
  exact continuous_unitary_apply h₂
    ((fillSlots evenLabel A.vacuum A.vacuum_norm).continuous.comp h₁)

/-- The moving vacuum is strongly continuous in the configuration, for every stage.
`module: moving-vacuum.continuous` -/
theorem continuous_movingVacuum (k : ℕ) (η : H) : Continuous fun x ↦ D.movingVacuum k x η := by
  induction k with
  | zero => exact D.continuous_movingVacuum_zero η
  | succ k ih => exact D.continuous_movingVacuum_succ k η ih

end MovingVacuumData

end CftAnyons
