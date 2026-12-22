/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.Cylinder
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! # Double cones of the cylinder, time-zero cones and left arcs

A double cone of the cylinder is given by its preimage in the cover `ℝ²`, in the light-cone
coordinates `(a_R, a_L) = (t - x, t + x)`.
-/

@[expose] public section

open Set OnePoint

namespace CftAnyons

local notation "T" => (2 * Real.pi)

/-- A double cone of the cylinder, as its preimage in the cover: the deck translates of an open box
with both side lengths in `(0, 2π)`. `db: double-cone` -/
def DoubleCone :=
  {O : Set (ℝ × ℝ) // ∃ pR qR pL qL : ℝ, pR < qR ∧ qR - pR < 2 * Real.pi ∧ pL < qL ∧
    qL - pL < 2 * Real.pi ∧ O = cylinderLift (Set.Ioo pR qR ×ˢ Set.Ioo pL qL)}

namespace DoubleCone

/-- A double cone is a set of points of the cover. `db: double-cone` -/
instance : SetLike DoubleCone (ℝ × ℝ) := ⟨Subtype.val, Subtype.val_injective⟩

/-- The order on double cones is inclusion. `db: double-cone` -/
instance : PartialOrder DoubleCone := .ofSetLike DoubleCone

/-- The set coercion is injective. `db: double-cone` -/
@[ext] theorem ext {O₁ O₂ : DoubleCone} (h : (O₁ : Set (ℝ × ℝ)) = O₂) : O₁ = O₂ :=
  SetLike.coe_injective h

/-- Every double cone is the lift of a box with both side lengths in `(0, 2π)`.
`db: double-cone` -/
theorem exists_eq_cylinderLift (O : DoubleCone) :
    ∃ pR qR pL qL : ℝ, pR < qR ∧ qR - pR < 2 * Real.pi ∧ pL < qL ∧ qL - pL < 2 * Real.pi ∧
      (O : Set (ℝ × ℝ)) = cylinderLift (Set.Ioo pR qR ×ˢ Set.Ioo pL qL) :=
  O.property

/-- A double cone is open in the cover. `db: double-cone` -/
theorem isOpen (O : DoubleCone) : IsOpen (O : Set (ℝ × ℝ)) := by
  obtain ⟨pR, qR, pL, qL, -, -, -, -, hO⟩ := O.exists_eq_cylinderLift
  rw [hO]
  refine isOpen_iUnion fun k ↦ ?_
  have hk : cylinderDeck k = Homeomorph.addRight ((-(T * k), T * k) : ℝ × ℝ) := by
    funext x
    simp [cylinderDeck, sub_eq_add_neg, Prod.add_def]
  rw [hk]
  exact Homeomorph.isOpenMap _ _ (isOpen_Ioo.prod isOpen_Ioo)

/-- A double cone is invariant under the deck transformations. `db: double-cone` -/
theorem cylinderDeck_mem (O : DoubleCone) (k : ℤ) {x : ℝ × ℝ} (hx : x ∈ O) :
    cylinderDeck k x ∈ O := by
  obtain ⟨pR, qR, pL, qL, -, -, -, -, hO⟩ := O.exists_eq_cylinderLift
  rw [← SetLike.mem_coe, hO] at hx ⊢
  exact (cylinderDeck_image_cylinderLift k _).subset (mem_image_of_mem _ hx)

end DoubleCone

private theorem symm_exp (θ : ℝ) :
    netCayley.symm (Circle.exp θ) = circleTurnPoint (θ / T) := by
  rw [circleTurnPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne']

private theorem exp_add_period (θ : ℝ) (k : ℤ) : Circle.exp (θ + T * k) = Circle.exp θ := by
  rw [Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

-- An angle lies over a turn arc exactly when it lies in one sheet of the lifted interval.
private theorem symm_exp_mem_ofTurnIoo {a b θ : ℝ} (hab : a < b) (hb : b < a + 1) :
    netCayley.symm (Circle.exp θ) ∈ ProperArc.ofTurnIoo a b hab hb ↔
      ∃ k : ℤ, T * a + T * k < θ ∧ θ < T * b + T * k := by
  change _ ∈ circleTurnPoint '' Ioo a b ↔ _
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (netCayley.symm.injective he)
    have h₁ := mul_lt_mul_of_pos_left ht.1 Real.two_pi_pos
    have h₂ := mul_lt_mul_of_pos_left ht.2 Real.two_pi_pos
    refine ⟨-m, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h₁, h₂⟩
    refine ⟨(θ + T * (-k : ℤ)) / T, ⟨?_, ?_⟩, by rw [← symm_exp, exp_add_period]⟩
    · rw [lt_div_iff₀ Real.two_pi_pos]
      push_cast
      linarith
    · rw [div_lt_iff₀ Real.two_pi_pos]
      push_cast
      linarith

private theorem not_period_between {k m : ℤ} (h₁ : T * m < T * k) (h₂ : T * k < T * m + T) :
    False := by
  have h₃ : (m : ℝ) < k := lt_of_mul_lt_mul_left h₁ Real.two_pi_pos.le
  have h₄ : (k : ℝ) < m + 1 := lt_of_mul_lt_mul_left (by linarith) Real.two_pi_pos.le
  have h₅ : m < k := by exact_mod_cast h₃
  have h₆ : k < m + 1 := by exact_mod_cast h₄
  omega

private theorem setOf_uIcc_eq_cylinderLift (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    {x : ℝ × ℝ | ∀ θ ∈ uIcc (-x.1) x.2,
      netCayley.symm (Circle.exp θ) ∈ ProperArc.ofTurnIoo a b hab hb} =
      cylinderLift (timeZeroDiamond (T * a) (T * b)) := by
  have hlen : T * b < T * a + T := by linarith [mul_lt_mul_of_pos_left hb Real.two_pi_pos]
  ext x
  simp only [mem_ofPred_eq, symm_exp_mem_ofTurnIoo]
  constructor
  · intro h
    obtain ⟨k, hk₁, hk₂⟩ := h _ right_mem_uIcc
    -- An end point of the sheet of `x.2` lies in no sheet, so the closed interval avoids it.
    have hlo : T * a + T * k < -x.1 := by
      by_contra hc
      obtain ⟨m, h₁, h₂⟩ := h (T * a + T * k) (mem_uIcc.mpr (.inl ⟨not_lt.mp hc, hk₁.le⟩))
      exact not_period_between (k := k) (m := m) (by linarith) (by linarith)
    have hhi : -x.1 < T * b + T * k := by
      by_contra hc
      obtain ⟨m, h₁, h₂⟩ := h (T * b + T * k) (mem_uIcc.mpr (.inr ⟨hk₂.le, not_lt.mp hc⟩))
      exact not_period_between (k := m) (m := k) (by linarith) (by linarith)
    refine mem_iUnion.mpr ⟨k, (x.1 + T * k, x.2 - T * k), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · dsimp only; linarith
    · dsimp only; linarith
    · dsimp only; linarith
    · dsimp only; linarith
    · simp [cylinderDeck]
  · intro h θ hθ
    obtain ⟨k, y, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, rfl⟩ := mem_iUnion.mp h
    refine ⟨k, ?_⟩
    simp only [cylinderDeck, mem_uIcc] at hθ
    rcases hθ with hθ | hθ <;> constructor <;> linarith [hθ.1, hθ.2]

private theorem exists_box (I : ProperArc) :
    ∃ pR qR pL qL : ℝ, pR < qR ∧ qR - pR < T ∧ pL < qL ∧ qL - pL < T ∧
      {x : ℝ × ℝ | ∀ θ ∈ uIcc (-x.1) x.2, netCayley.symm (Circle.exp θ) ∈ I} =
        cylinderLift (Ioo pR qR ×ˢ Ioo pL qL) := by
  obtain ⟨p, hp⟩ := I.property.2.2
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (netCayley p)
  obtain rfl : circleTurnPoint (θ / T) = p := by
    rw [← symm_exp, hθ, netCayley.symm_apply_apply]
  rw [interior_compl] at hp
  obtain ⟨a, b, ha, hab, hb, hI⟩ := I.turnArc_of_cut hp
  have hb' : b < a + 1 := by linarith
  obtain rfl : I = ProperArc.ofTurnIoo a b hab hb' := ProperArc.ext hI
  have h₁ := mul_lt_mul_of_pos_left hab Real.two_pi_pos
  have h₂ := mul_lt_mul_of_pos_left hb' Real.two_pi_pos
  exact ⟨_, _, _, _, by linarith, by linarith, h₁, by linarith,
    setOf_uIcc_eq_cylinderLift a b hab hb'⟩

namespace ProperArc

/-- The time-zero double cone of an arc: the points `(a_R, a_L)` for which every angle between
`-a_R` and `a_L` lies over the arc. `db: time-zero-cone` -/
def timeZeroCone (I : ProperArc) : DoubleCone :=
  ⟨{x | ∀ θ ∈ Set.uIcc (-x.1) x.2, netCayley.symm (Circle.exp θ) ∈ I}, by
    exact exists_box I⟩

/-- The underlying set of a time-zero cone. `db: time-zero-cone` -/
theorem coe_timeZeroCone (I : ProperArc) : (I.timeZeroCone : Set (ℝ × ℝ)) =
    {x | ∀ θ ∈ Set.uIcc (-x.1) x.2, netCayley.symm (Circle.exp θ) ∈ I} := rfl

/-- The time-zero cone of a turn arc is the lift of the time-zero diamond of the arc in radians.
`db: time-zero-cone` -/
theorem coe_timeZeroCone_ofTurnIoo (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    ((ofTurnIoo a b hab hb).timeZeroCone : Set (ℝ × ℝ)) =
      cylinderLift (timeZeroDiamond (2 * Real.pi * a) (2 * Real.pi * b)) :=
  setOf_uIcc_eq_cylinderLift a b hab hb

/-- Time-zero cones are monotone in the arc. `db: time-zero-cone` -/
theorem timeZeroCone_mono : Monotone timeZeroCone :=
  fun _ _ h _ hx θ hθ ↦ h (hx θ hθ)

/-- The time-zero cones of disjoint arcs are spacelike. `db: time-zero-net` -/
theorem timeZeroCone_subset_causalCompl {I J : ProperArc}
    (h : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ))) :
    (I.timeZeroCone : Set (ℝ × ℝ)) ⊆ cylinderCausalCompl (J.timeZeroCone : Set (ℝ × ℝ)) := by
  refine interior_maximal (fun x hx y hy ↦ ?_) I.timeZeroCone.isOpen
  have hd : Disjoint (uIcc (-x.1) x.2) (uIcc (-y.1) y.2) :=
    disjoint_left.mpr fun θ h₁ h₂ ↦ disjoint_left.mp h (hx θ h₁) (hy θ h₂)
  rw [disjoint_iff_inter_eq_empty, uIcc, uIcc, Icc_inter_Icc, Icc_eq_empty_iff, not_le] at hd
  simp only [inf_lt_iff, lt_sup_iff, sup_lt_iff, lt_inf_iff, lt_self_iff_false, false_and,
    and_false, false_or, or_false] at hd
  rcases hd with ⟨⟨h₁, -⟩, -, h₂⟩ | ⟨⟨h₁, -⟩, -, h₂⟩
  · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- Rotating an arc by the angle `t` moves its time-zero cone by the spatial translation
`(a_R, a_L) ↦ (a_R - t, a_L + t)`. `db: time-zero-cone` -/
theorem coe_timeZeroCone_mobiusRot_smul (t : ℝ) (I : ProperArc) :
    ((mobiusRot t • I).timeZeroCone : Set (ℝ × ℝ)) =
      Prod.map (· - t) (· + t) '' (I.timeZeroCone : Set (ℝ × ℝ)) := by
  have hmem (θ : ℝ) : netCayley.symm (Circle.exp (θ + t)) ∈ mobiusRot t • I ↔
      netCayley.symm (Circle.exp θ) ∈ I := by
    have he : netCayley.symm (Circle.exp (θ + t)) =
        mobiusRot t • netCayley.symm (Circle.exp θ) := by
      apply netCayley.injective
      rw [netCayley_rot_smul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
        Circle.exp_add, mul_comm]
    rw [he, ← SetLike.mem_coe, coe_mobius_smul_arc]
    exact (MulAction.injective (mobiusRot t)).mem_set_image
  ext y
  have himage : y ∈ Prod.map (· - t) (· + t) '' (I.timeZeroCone : Set (ℝ × ℝ)) ↔
      (y.1 + t, y.2 - t) ∈ I.timeZeroCone := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · exact fun hy ↦ ⟨_, hy, by simp⟩
  rw [himage]
  change (∀ θ ∈ uIcc (-y.1) y.2, _) ↔ ∀ θ ∈ uIcc (-(y.1 + t)) (y.2 - t), _
  rw [neg_add, ← sub_eq_add_neg, ← preimage_add_const_uIcc]
  constructor
  · exact fun h θ hθ ↦ (hmem θ).mp (h _ hθ)
  · intro h θ hθ
    have := (hmem (θ - t)).mpr 
      (h _ (show θ - t + t ∈ uIcc (-y.1) y.2 by rwa [sub_add_cancel]))
    rwa [sub_add_cancel] at this

end ProperArc

private theorem symm_exp_image_Ioo (p q : ℝ) :
    (fun θ : ℝ ↦ netCayley.symm (Circle.exp θ)) '' Ioo p q =
      circleTurnPoint '' Ioo (p / T) (q / T) := by
  have h := image_mul_left_Ioo Real.two_pi_pos (p / T) (q / T)
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h
  rw [← h, image_image]
  rfl

private theorem image_snd_cylinderLift {pR qR : ℝ} (hR : pR < qR) (pL qL : ℝ) :
    (fun x : ℝ × ℝ ↦ netCayley.symm (Circle.exp x.2)) ''
      cylinderLift (Ioo pR qR ×ˢ Ioo pL qL) = circleTurnPoint '' Ioo (pL / T) (qL / T) := by
  simp only [cylinderLift, image_iUnion, image_image, cylinderDeck, exp_add_period, iUnion_const]
  rw [← image_image (fun θ ↦ netCayley.symm (Circle.exp θ)) Prod.snd,
    snd_image_prod (nonempty_Ioo.mpr hR), symm_exp_image_Ioo]

namespace DoubleCone

/-- The left arc of a double cone: the points of the circle at the angles `a_L` of the points
`(a_R, a_L)` of the cone. `db: double-cone-left-arc` -/
noncomputable def leftArc (O : DoubleCone) : ProperArc :=
  ⟨(fun x : ℝ × ℝ ↦ netCayley.symm (Circle.exp x.2)) '' (O : Set (ℝ × ℝ)), by
    obtain ⟨pR, qR, pL, qL, hR, -, hL, hL', hO⟩ := O.exists_eq_cylinderLift
    rw [hO, image_snd_cylinderLift hR]
    refine turnPoint_image_Ioo_proper (div_lt_div_of_pos_right hL Real.two_pi_pos) ?_
    rw [div_add_one Real.two_pi_pos.ne']
    exact div_lt_div_of_pos_right (by linarith) Real.two_pi_pos⟩

/-- The underlying set of the left arc. `db: double-cone-left-arc` -/
theorem coe_leftArc (O : DoubleCone) : (O.leftArc : Set (OnePoint ℝ)) =
    (fun x : ℝ × ℝ ↦ netCayley.symm (Circle.exp x.2)) '' (O : Set (ℝ × ℝ)) := rfl

/-- The left arc of the double cone of a box is the image of its second side.
`db: double-cone-left-arc` -/
theorem coe_leftArc_of_eq_cylinderLift {O : DoubleCone} {pR qR pL qL : ℝ} (hR : pR < qR)
    (hO : (O : Set (ℝ × ℝ)) = cylinderLift (Set.Ioo pR qR ×ˢ Set.Ioo pL qL)) :
    (O.leftArc : Set (OnePoint ℝ)) =
      (fun θ : ℝ ↦ netCayley.symm (Circle.exp θ)) '' Set.Ioo pL qL := by
  rw [coe_leftArc, hO, image_snd_cylinderLift hR, symm_exp_image_Ioo]

/-- Left arcs are monotone in the double cone. `db: double-cone-left-arc` -/
theorem leftArc_mono : Monotone leftArc := fun _ _ h ↦ image_mono h

/-- The left arc of a time-zero cone is the arc itself. `db: double-cone-left-arc` -/
@[simp] theorem leftArc_timeZeroCone (I : ProperArc) : I.timeZeroCone.leftArc = I := by
  refine ProperArc.ext (Subset.antisymm ?_ fun p hp ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact hx _ right_mem_uIcc
  · obtain ⟨θ, hθ⟩ := Circle.exp_surjective (netCayley p)
    have hθp : netCayley.symm (Circle.exp θ) = p := by rw [hθ, netCayley.symm_apply_apply]
    refine ⟨(-θ, θ), fun η hη ↦ ?_, hθp⟩
    obtain rfl : η = θ := by simpa using hη
    exact hθp ▸ hp

/-- Spacelike double cones have disjoint left arcs. `db: chiral-cylinder-net` -/
theorem leftArc_disjoint {O₁ O₂ : DoubleCone}
    (h : (O₁ : Set (ℝ × ℝ)) ⊆ cylinderCausalCompl (O₂ : Set (ℝ × ℝ))) :
    Disjoint (O₁.leftArc : Set (OnePoint ℝ)) (O₂.leftArc : Set (OnePoint ℝ)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (netCayley.symm.injective he)
  -- A deck translate of `y` has the same second coordinate as `x`.
  have hlt := interior_subset (h hx) _ (O₂.cylinderDeck_mem (-m) hy)
  have hzero : x.2 - (cylinderDeck (-m) y).2 = 0 := by
    simp only [cylinderDeck]
    push_cast
    linarith
  rw [hzero, mul_zero] at hlt
  exact hlt.false

/-- If the second factor of a pair of maps lifts a Möbius transformation `g`, the pair moves the
left arc by `g`. `db: double-cone-left-arc` -/
theorem leftArc_image {O O' : DoubleCone} {φR φL : ℝ → ℝ}
    {g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ}
    (hg : ∀ θ, Circle.exp (φL θ) = netCayley (g • netCayley.symm (Circle.exp θ)))
    (h : (O' : Set (ℝ × ℝ)) = Prod.map φR φL '' (O : Set (ℝ × ℝ))) :
    O'.leftArc = g • O.leftArc := by
  apply ProperArc.ext
  simp only [coe_mobius_smul_arc, coe_leftArc, h, image_image, Prod.map_snd, hg,
    Homeomorph.symm_apply_apply]

end DoubleCone

end CftAnyons
