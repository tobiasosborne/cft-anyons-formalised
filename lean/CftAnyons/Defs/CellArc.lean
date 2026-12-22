/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusAction
public import CftAnyons.Defs.CyclicArc
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.Interval.Set.Monoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Order.Interval.Set.Union

/-! # Equal-cell bins and arcs on the circle -/

@[expose] public section

open Set OnePoint Topology

namespace CftAnyons

/-- The point of the circle at `t` turns counterclockwise from the point `0` of the real chart;
`t = 1/2` is `∞`; for `|t| < 1/2` it is the finite chart point `tan (π t)`.
`db: circle-turn-point` -/
noncomputable def circleTurnPoint (t : ℝ) : OnePoint ℝ :=
  netCayley.symm (Circle.exp (2 * Real.pi * t))

/-- A point at `t` turns is rotated to `t + s` turns. `db: circle-turn-point` -/
theorem mobiusRot_smul_circleTurnPoint (s t : ℝ) :
    mobiusRot (2 * Real.pi * s) • circleTurnPoint t = circleTurnPoint (t + s) := by
  apply netCayley.injective
  simp only [netCayley_rot_smul, circleTurnPoint, Homeomorph.apply_symm_apply, mul_add,
    Circle.exp_add]
  exact mul_comm _ _

/-- The point at `t` turns depends continuously on `t`. `db: circle-turn-point` -/
theorem continuous_circleTurnPoint : Continuous circleTurnPoint :=
  netCayley.symm.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))

/-- Every point of the circle is the point at some number of turns. `db: circle-turn-point` -/
theorem circleTurnPoint_surjective : Function.Surjective circleTurnPoint :=
  netCayley.symm.surjective.comp (Circle.exp_surjective.comp
    (mul_left_surjective₀ (by positivity)))

/-- One full turn returns to the same point. `db: circle-turn-point` -/
theorem circleTurnPoint_periodic : Function.Periodic circleTurnPoint 1 := fun t ↦ by
  simp only [circleTurnPoint, mul_add, mul_one, Circle.exp_add_two_pi]

/-- An integer number of turns returns to the same point. `db: circle-turn-point` -/
theorem circleTurnPoint_add_int (t : ℝ) (q : ℤ) : circleTurnPoint (t + q) = circleTurnPoint t := by
  simpa using circleTurnPoint_periodic.int_mul q t

private theorem isOpenMap_turnPoint : IsOpenMap circleTurnPoint := by
  have he : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isOpenMap
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  exact netCayley.symm.isOpenMap.comp (he.comp (Homeomorph.mulLeft₀ _ hπ).isOpenMap)

/-- Different turns in a half-open interval of one turn give different points.
`db: circle-turn-point` -/
theorem circleTurnPoint_injOn_Ico (a : ℝ) : InjOn circleTurnPoint (Ico a (a + 1)) := by
  intro x hx y hy he
  have hπ : 0 < 2 * Real.pi := by positivity
  have hs : InjOn Circle.exp (Ico (2 * Real.pi * a) (2 * Real.pi * (a + 1))) := by
    apply Circle.exp_injOn_of_forall_sub_mem_Ioo
    intro u hu v hv
    exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  apply mul_left_cancel₀ hπ.ne'
  exact hs ⟨mul_le_mul_of_nonneg_left hx.1 hπ.le, mul_lt_mul_of_pos_left hx.2 hπ⟩
    ⟨mul_le_mul_of_nonneg_left hy.1 hπ.le, mul_lt_mul_of_pos_left hy.2 hπ⟩
    (netCayley.symm.injective he)

/-- Two turns with the same point of the circle differ by an integer. `db: circle-turn-point` -/
theorem exists_int_of_circleTurnPoint_eq {s t : ℝ} (h : circleTurnPoint s = circleTurnPoint t) :
    ∃ k : ℤ, s = t + k := by
  refine ⟨-⌊t - s⌋, ?_⟩
  have hper := circleTurnPoint_periodic.int_mul (-⌊t - s⌋) t
  have h₀ := Int.floor_le (t - s)
  have h₁ := Int.lt_floor_add_one (t - s)
  have := circleTurnPoint_injOn_Ico s ⟨le_rfl, by linarith⟩
    (x₂ := t + (-⌊t - s⌋ : ℤ) * 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
    (by rw [hper, h])
  simpa using this

/-- The chart point of a turn `t` with `|t - k| < 1 / 2` for the integer `k`.
`db: circle-turn-point` -/
theorem circleTurnPoint_eq_tan {k : ℤ} {t : ℝ} (h₁ : k - 1 / 2 < t) (h₂ : t < k + 1 / 2) :
    circleTurnPoint t = ((Real.tan (Real.pi * (t - k)) : ℝ) : OnePoint ℝ) := by
  have hper : circleTurnPoint t = circleTurnPoint (t - k) := by
    simpa using circleTurnPoint_periodic.int_mul k (t - k)
  rw [hper]
  apply netCayley.injective
  apply Subtype.ext
  set s := t - k with hs
  have hc : 0 < Real.cos (Real.pi * s) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  rw [netCayley_coe, circleTurnPoint, Homeomorph.apply_symm_apply, Circle.coe_exp]
  have hexp : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) =
      (Real.cos (Real.pi * s) + Real.sin (Real.pi * s) * Complex.I) ^ 2 := by
    rw [show ((2 * Real.pi * s : ℝ) * Complex.I : ℂ) =
      (Real.pi * s : ℝ) * Complex.I + (Real.pi * s : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, sq]
  rw [hexp, Real.tan_eq_sin_div_cos]
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * s)
  generalize Real.cos (Real.pi * s) = c at *
  generalize Real.sin (Real.pi * s) = d at *
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hsq' : (d : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  have hnum : (1 : ℂ) - (d / c : ℝ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.sub_re, Complex.re_ofReal_mul] at this
    simp at this
  rw [eq_div_iff hnum]
  push_cast
  field_simp
  linear_combination (c + d * Complex.I) * (hsq' - (d : ℂ) ^ 2 * Complex.I_sq)

/-- The chart point grows with the turn around the integer `k`. `db: circle-turn-point` -/
theorem tan_turn_lt {k : ℤ} {s t : ℝ} (hs : k - 1 / 2 < s) (hst : s < t)
    (ht : t < k + 1 / 2) : Real.tan (Real.pi * (s - k)) < Real.tan (Real.pi * (t - k)) := by
  apply Real.strictMonoOn_tan
  · constructor <;> nlinarith [Real.pi_pos]
  · constructor <;> nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- An interval of turns that stays away from infinity is an interval of the chart.
`db: circle-turn-point` -/
theorem image_circleTurnPoint_Ioo {k : ℤ} {s t : ℝ} (hs : k - 1 / 2 < s) (hst : s < t)
    (ht : t < k + 1 / 2) :
    circleTurnPoint '' Ioo s t = ((↑) : ℝ → OnePoint ℝ) ''
      Ioo (Real.tan (Real.pi * (s - k))) (Real.tan (Real.pi * (t - k))) := by
  have hπ := Real.pi_pos
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    rw [circleTurnPoint_eq_tan (hs.trans hu.1) (hu.2.trans ht)]
    exact mem_image_of_mem _ ⟨tan_turn_lt hs hu.1 (hu.2.trans ht),
      tan_turn_lt (hs.trans hu.1) hu.2 ht⟩
  · rintro _ ⟨y, hy, rfl⟩
    let v := k + Real.arctan y / Real.pi
    have hv₁ : k - 1 / 2 < v := by
      have := (lt_div_iff₀ hπ).2 (by linarith [Real.neg_pi_div_two_lt_arctan y] :
        (-(1 / 2)) * Real.pi < Real.arctan y)
      simp only [v]; linarith
    have hv₂ : v < k + 1 / 2 := by
      have := (div_lt_iff₀ hπ).2 (by linarith [Real.arctan_lt_pi_div_two y] :
        Real.arctan y < (1 / 2) * Real.pi)
      simp only [v]; linarith
    have hv : Real.tan (Real.pi * (v - k)) = y := by
      rw [show Real.pi * (v - k) = Real.arctan y by simp only [v]; field_simp; ring,
        Real.tan_arctan]
    refine ⟨v, ⟨?_, ?_⟩, by rw [circleTurnPoint_eq_tan hv₁ hv₂]; exact congrArg _ hv⟩
    · by_contra! h
      rcases h.eq_or_lt with h | h
      · exact hy.1.ne (by rw [← hv, h])
      · linarith [hy.1, tan_turn_lt hv₁ h (hst.trans ht)]
    · by_contra! h
      rcases h.eq_or_lt with h | h
      · exact hy.2.ne (by rw [← hv, h])
      · linarith [hy.2, tan_turn_lt (hs.trans hst) h hv₂]

/-- The turns that give infinity are the half-integers. `db: circle-turn-point` -/
theorem circleTurnPoint_half (k : ℤ) : circleTurnPoint (k + 1 / 2) = ∞ := by
  have hper : circleTurnPoint (k + 1 / 2) = circleTurnPoint (1 / 2) := by
    simpa [add_comm] using circleTurnPoint_periodic.int_mul k (1 / 2)
  rw [hper]
  apply netCayley.injective
  rw [circleTurnPoint, Homeomorph.apply_symm_apply, netCayley_infty]
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  exact Subtype.ext (by simp)

/-- A closed interval of turns that misses infinity lies strictly between two consecutive
half-integers. `db: circle-turn-point` -/
theorem exists_int_of_infty_notMem {s t : ℝ} (hst : s ≤ t)
    (h : ∞ ∉ circleTurnPoint '' Icc s t) : ∃ k : ℤ, k - 1 / 2 < s ∧ t < k + 1 / 2 := by
  have h₀ := Int.floor_le (s + 1 / 2)
  have h₁ := Int.lt_floor_add_one (s + 1 / 2)
  refine ⟨⌊s + 1 / 2⌋, lt_of_le_of_ne (by linarith) fun he ↦ h ?_, ?_⟩
  · refine ⟨s, ⟨le_rfl, hst⟩, ?_⟩
    rw [← he, ← circleTurnPoint_half (⌊s + 1 / 2⌋ - 1)]
    congr 1
    push_cast
    ring
  · by_contra! ht
    exact h ⟨_, ⟨by linarith, ht⟩, circleTurnPoint_half ⌊s + 1 / 2⌋⟩

/-- Turn intervals one turn apart have the same points. `db: circle-turn-point` -/
theorem image_circleTurnPoint_Ioo_add_one (a b : ℝ) :
    circleTurnPoint '' Ioo (a + 1) (b + 1) = circleTurnPoint '' Ioo a b := by
  rw [← image_add_const_Ioo, image_image]
  exact image_congr fun t _ ↦ circleTurnPoint_periodic t

private theorem turnPoint_image_disjoint {a b : ℝ} (hb : b < a + 1) :
    Disjoint (circleTurnPoint '' Ico a b) (circleTurnPoint '' Ioo b (a + 1)) := by
  refine disjoint_left.mpr ?_
  rintro p ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hyx := circleTurnPoint_injOn_Ico a ⟨(hx.1.trans hx.2.le).trans hy.1.le, hy.2⟩
    ⟨hx.1, hx.2.trans hb⟩ he
  exact (hx.2.trans hy.1).ne hyx.symm

/-- The image of an open turn interval shorter than one turn is a proper arc. `db: turn-arc` -/
theorem turnPoint_image_Ioo_proper {a b : ℝ} (hab : a < b) (hb : b < a + 1) :
    IsOpen (circleTurnPoint '' Ioo a b) ∧ IsConnected (circleTurnPoint '' Ioo a b) ∧
      (interior (circleTurnPoint '' Ioo a b)ᶜ).Nonempty := by
  refine ⟨isOpenMap_turnPoint _ isOpen_Ioo,
    (isConnected_Ioo hab).image _ continuous_circleTurnPoint.continuousOn, ?_⟩
  apply ((nonempty_Ioo.mpr hb).image circleTurnPoint).mono
  apply interior_maximal _ (isOpenMap_turnPoint _ isOpen_Ioo)
  exact ((turnPoint_image_disjoint hb).mono_left (image_mono Ioo_subset_Ico_self)).subset_compl_left

/-- Closing an open turn interval image includes both endpoints. `db: turn-arc` -/
theorem closure_turnPoint_image_Ioo {a b : ℝ} (hab : a < b) :
    closure (circleTurnPoint '' Ioo a b) = circleTurnPoint '' Icc a b := by
  apply subset_antisymm
  · exact (isCompact_Icc.image continuous_circleTurnPoint).isClosed.closure_subset_iff.mpr
      (image_mono Ioo_subset_Icc_self)
  · rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image continuous_circleTurnPoint

/-- The proper arc from turn `a` to turn `b`, with length less than one turn. `db: turn-arc` -/
noncomputable def ProperArc.ofTurnIoo (a b : ℝ) (hab : a < b) (hb : b < a + 1) : ProperArc :=
  ⟨circleTurnPoint '' Ioo a b, turnPoint_image_Ioo_proper hab hb⟩

/-- The carrier of a turn arc is the image of the open turn interval. `db: turn-arc` -/
@[simp] theorem ProperArc.coe_ofTurnIoo (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    (ProperArc.ofTurnIoo a b hab hb : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo a b :=
  rfl

/-- The closure of a turn arc is the image of the closed turn interval. `db: turn-arc` -/
theorem ProperArc.closure_ofTurnIoo (a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    closure (ProperArc.ofTurnIoo a b hab hb : Set (OnePoint ℝ)) = circleTurnPoint '' Icc a b :=
  closure_turnPoint_image_Ioo hab

/-- Cutting the circle at a point off the closure of a proper arc gives turn coordinates for the
arc within one turn from the cut. `db: turn-arc` -/
theorem ProperArc.turnArc_of_cut (I : ProperArc) {c : ℝ}
    (hc : circleTurnPoint c ∉ closure (I : Set (OnePoint ℝ))) :
    ∃ a b : ℝ, c < a ∧ a < b ∧ b < c + 1 ∧
      (I : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo a b := by
  let U := Ioo c (c + 1)
  let f : U → OnePoint ℝ := circleTurnPoint ∘ Subtype.val
  have he : IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (continuous_circleTurnPoint.comp continuous_subtype_val)
    (fun x y h ↦ Subtype.ext (circleTurnPoint_injOn_Ico c (Ioo_subset_Ico_self x.property)
      (Ioo_subset_Ico_self y.property) h))
    (isOpenMap_turnPoint.comp isOpen_Ioo.isOpenMap_subtype_val)
  have hcover : (I : Set (OnePoint ℝ)) ⊆ range f := by
    intro p hp
    obtain ⟨x, hx⟩ := Circle.exp_surjective (netCayley p)
    have hp' : p ∈ range circleTurnPoint := ⟨x / (2 * Real.pi), by
      rw [circleTurnPoint, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), hx,
        netCayley.symm_apply_apply]⟩
    obtain ⟨t, ht, htp⟩ := (circleTurnPoint_periodic.image_Ioc zero_lt_one c).symm ▸ hp'
    refine ⟨⟨t, ht.1, lt_of_le_of_ne ht.2 ?_⟩, htp⟩
    rintro rfl
    rw [circleTurnPoint_periodic c] at htp
    exact hc (subset_closure (htp.symm ▸ hp))
  have himage : f '' (f ⁻¹' (I : Set (OnePoint ℝ))) = (I : Set (OnePoint ℝ)) := by
    rw [image_preimage_eq_inter_range, inter_eq_left.mpr hcover]
  let V := Subtype.val '' (f ⁻¹' (I : Set (OnePoint ℝ)))
  have hVopen : IsOpen V :=
    isOpen_Ioo.isOpenMap_subtype_val _ (I.isOpen.preimage he.continuous)
  have hVconn : IsConnected V := by
    apply IsConnected.image _ _ continuous_subtype_val.continuousOn
    exact ⟨image_nonempty.mp (himage.symm ▸ I.isConnected.nonempty),
      he.isEmbedding.isInducing.isPreconnected_image.mp (by
        rw [himage]
        exact I.isConnected.isPreconnected)⟩
  have hVU : V ⊆ U := by rintro _ ⟨x, -, rfl⟩; exact x.property
  have hlo : BddBelow V := ⟨c, fun _ hx ↦ (hVU hx).1.le⟩
  have hhi : BddAbove V := ⟨c + 1, fun _ hx ↦ (hVU hx).2.le⟩
  have hV : V = Ioo (sInf V) (sSup V) := by
    refine le_antisymm ?_ (hVconn.Ioo_csInf_csSup_subset hlo hhi)
    simpa only [interior_Icc] using interior_maximal (subset_Icc_csInf_csSup hlo hhi) hVopen
  have hab : sInf V < sSup V := nonempty_Ioo.mp (hV ▸ hVconn.nonempty)
  have hIV : (I : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo (sInf V) (sSup V) := by
    rw [← hV, show V = _ from rfl, image_image]
    exact himage.symm
  have hclosed : closure (I : Set (OnePoint ℝ)) = circleTurnPoint '' Icc (sInf V) (sSup V) := by
    rw [hIV, closure_turnPoint_image_Ioo hab]
  refine ⟨sInf V, sSup V, lt_of_le_of_ne (le_csInf hVconn.nonempty (fun _ hx ↦ (hVU hx).1.le)) ?_,
    hab, lt_of_le_of_ne (csSup_le hVconn.nonempty (fun _ hx ↦ (hVU hx).2.le)) ?_, hIV⟩
  · intro h
    apply hc
    rw [hclosed, h]
    exact mem_image_of_mem _ (left_mem_Icc.mpr hab.le)
  · intro h
    apply hc
    rw [hclosed, ← circleTurnPoint_periodic c, ← h]
    exact mem_image_of_mem _ (right_mem_Icc.mpr hab.le)

private theorem interior_turnPoint_image_Ico {a b : ℝ} (hb : b < a + 1) :
    interior (circleTurnPoint '' Ico a b) = circleTurnPoint '' Ioo a b := by
  apply subset_antisymm _ (interior_maximal (image_mono Ioo_subset_Ico_self)
    (isOpenMap_turnPoint _ isOpen_Ioo))
  intro p hp
  obtain ⟨x, hx, rfl⟩ := interior_subset hp
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, hx.2⟩, rfl⟩
  intro he
  subst x
  have hsub : circleTurnPoint '' Ioo b (a + 1) ⊆ (interior (circleTurnPoint '' Ico a b))ᶜ :=
    ((turnPoint_image_disjoint hb).mono_left interior_subset).subset_compl_left
  have hclosure := closure_minimal hsub isOpen_interior.isClosed_compl
  rw [closure_turnPoint_image_Ioo hb] at hclosure
  have hmem := hclosure (mem_image_of_mem circleTurnPoint (right_mem_Icc.mpr hb.le))
  rw [circleTurnPoint_periodic a] at hmem
  exact hmem hp

private theorem turn_bounds {M k : ℕ} [NeZero M] (j : ZMod M) (hk : 0 < k) (hkM : k < M) :
    (j.val : ℝ) / M < ((j.val + k : ℕ) : ℝ) / M ∧
      ((j.val + k : ℕ) : ℝ) / M < (j.val : ℝ) / M + 1 := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkM' : (k : ℝ) < M := by exact_mod_cast hkM
  push_cast
  constructor
  · exact div_lt_div_of_pos_right (lt_add_of_pos_right _ hk') hM
  · rw [add_div, add_lt_add_iff_left, div_lt_one hM]
    exact hkM'

/-- The half-open bin of cell `i` on a ring of `M` cells: the points at turns in
`[i/M, (i+1)/M)`. `db: cell-bin` -/
noncomputable def cellBin (M : ℕ) [NeZero M] (i : ZMod M) : Set (OnePoint ℝ) :=
  circleTurnPoint '' Ico ((i.val : ℝ) / M) (((i.val + 1 : ℕ) : ℝ) / M)

/-- Two bins of the same ring with a common point agree. `db: cell-bin` -/
theorem cellBin_eq_of_mem {M : ℕ} [NeZero M] {i j : ZMod M} {p : OnePoint ℝ}
    (hi : p ∈ cellBin M i) (hj : p ∈ cellBin M j) : i = j := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  obtain ⟨x, hx, rfl⟩ := hi
  obtain ⟨y, hy, he⟩ := hj
  have key (k : ZMod M) (z : ℝ) (hz : z ∈ Ico ((k.val : ℝ) / M) (((k.val + 1 : ℕ) : ℝ) / M)) :
      z ∈ Ico (0 : ℝ) (0 + 1) ∧ (k.val : ℝ) ≤ z * M ∧ z * M < k.val + 1 := by
    have h1 := (div_le_iff₀ hM).1 hz.1
    have h2 := (lt_div_iff₀ hM).1 hz.2
    have h3 : ((k.val : ℝ)) + 1 ≤ M := by exact_mod_cast k.val_lt
    push_cast at h2
    refine ⟨⟨(by positivity : (0 : ℝ) ≤ k.val / M).trans hz.1, ?_⟩, h1, h2⟩
    nlinarith
  obtain ⟨hx0, hx1, hx2⟩ := key i x hx
  obtain ⟨hy0, hy1, hy2⟩ := key j y hy
  obtain rfl := circleTurnPoint_injOn_Ico 0 hy0 hx0 he
  apply ZMod.val_injective
  have h1 : (i.val : ℝ) < j.val + 1 := hx1.trans_lt hy2
  have h2 : (j.val : ℝ) < i.val + 1 := hy1.trans_lt hx2
  have h1' : i.val < j.val + 1 := by exact_mod_cast h1
  have h2' : j.val < i.val + 1 := by exact_mod_cast h2
  omega

/-- The open arc of `k` consecutive cells `j, …, j + k - 1` on a ring of `M` equal cells, cell `i`
occupying the turns `[i/M, (i+1)/M)`: the points at turns in `(j/M, (j+k)/M)`.
`db: cell-arc` -/
noncomputable def cellArc (M k : ℕ) [NeZero M] (j : ZMod M) (hk : 0 < k) (hkM : k < M) :
    ProperArc :=
  ProperArc.ofTurnIoo ((j.val : ℝ) / M) (((j.val + k : ℕ) : ℝ) / M)
    (by exact (turn_bounds j hk hkM).1)
    (by exact (turn_bounds j hk hkM).2)

-- Reducing a cell index modulo M subtracts an integer number of turns from both endpoints.
private theorem div_index_mod (M n k : ℕ) [NeZero M] :
    ((n + k : ℕ) : ℝ) / M = ((n % M + k : ℕ) : ℝ) / M + (n / M : ℕ) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hn : (n : ℝ) = (n % M : ℕ) + (M : ℝ) * (n / M : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n M).symm
  push_cast
  rw [hn]
  field_simp
  ring

private theorem div_index_mod_start (M n : ℕ) [NeZero M] :
    (n : ℝ) / M = (n % M : ℕ) / (M : ℝ) + (n / M : ℕ) := by
  simpa only [Nat.add_zero] using div_index_mod M n 0

private theorem image_turnPoint_shift_nat (s : Set ℝ) (q : ℕ) :
    circleTurnPoint '' ((fun t : ℝ ↦ t + (q : ℝ)) '' s) = circleTurnPoint '' s := by
  simpa only [image_image, Int.cast_natCast] using
    image_congr fun t (_ : t ∈ s) ↦ circleTurnPoint_add_int t q

private theorem cellBin_natCast (M n : ℕ) [NeZero M] :
    circleTurnPoint '' Ico ((n : ℝ) / M) (((n + 1 : ℕ) : ℝ) / M) = cellBin M (n : ZMod M) := by
  rw [cellBin, ZMod.val_natCast, div_index_mod_start M n, div_index_mod M n 1,
    ← image_add_const_Ico, image_turnPoint_shift_nat]

private theorem turnPoint_Ioo_natCast (M n k : ℕ) [NeZero M] :
    circleTurnPoint '' Ioo ((n : ℝ) / M) (((n + k : ℕ) : ℝ) / M) =
      circleTurnPoint '' Ioo (((n : ZMod M).val : ℝ) / M)
        ((((n : ZMod M).val + k : ℕ) : ℝ) / M) := by
  rw [ZMod.val_natCast, div_index_mod_start M n, div_index_mod M n k,
    ← image_add_const_Ioo, image_turnPoint_shift_nat]

private theorem union_cellBins (M k : ℕ) [NeZero M] (j : ZMod M) :
    (⋃ i ∈ cyclicArc M k j, cellBin M i) =
      circleTurnPoint '' Ico ((j.val : ℝ) / M) (((j.val + k : ℕ) : ℝ) / M) := by
  let a (r : ℕ) : ℝ := ((j.val + r : ℕ) : ℝ) / M
  have ha : Monotone a := by
    intro r s hrs
    dsimp [a]
    gcongr
  have hunion : (⋃ r ∈ Finset.range k, Ico (a r) (a (r + 1))) = Ico (a 0) (a k) := by
    apply subset_antisymm _ (Ico_subset_biUnion_Ico k a)
    exact iUnion₂_subset fun r hr ↦ Ico_subset_Ico (ha (Nat.zero_le r))
      (ha (Finset.mem_range.mp hr))
  change _ = circleTurnPoint '' Ico (a 0) (a k)
  rw [← hunion]
  simp only [image_iUnion]
  have hbin (r : ℕ) : circleTurnPoint '' Ico (a r) (a (r + 1)) = cellBin M (j + (r : ZMod M)) := by
    simpa only [a, Nat.add_assoc, Nat.cast_add (R := ZMod M), ZMod.natCast_zmod_val] using
      cellBin_natCast M (j.val + r)
  simp only [hbin]
  ext p
  simp only [mem_iUnion, mem_cyclicArc, Finset.mem_range]
  exact ⟨fun ⟨i, ⟨r, hr, hir⟩, hp⟩ ↦ ⟨r, hr, hir ▸ hp⟩,
    fun ⟨r, hr, hp⟩ ↦ ⟨j + (r : ZMod M), ⟨r, hr, rfl⟩, hp⟩⟩

private theorem rotate_turnPoint_image (s : ℝ) (S : Set ℝ) :
    (mobiusRot (2 * Real.pi * s) • ·) '' (circleTurnPoint '' S) =
      circleTurnPoint '' ((fun t : ℝ ↦ t + s) '' S) := by
  simp only [image_image, mobiusRot_smul_circleTurnPoint]

/-- Rotation by `s` turns adds `s` to both ends of a turn arc. `db: turn-arc` -/
theorem ProperArc.mobiusRot_smul_ofTurnIoo (s a b : ℝ) (hab : a < b) (hb : b < a + 1) :
    mobiusRot (2 * Real.pi * s) • ProperArc.ofTurnIoo a b hab hb =
      ProperArc.ofTurnIoo (a + s) (b + s) (by linarith) (by linarith) := by
  apply ProperArc.ext
  rw [coe_mobius_smul_arc, ProperArc.coe_ofTurnIoo, ProperArc.coe_ofTurnIoo,
    rotate_turnPoint_image, image_add_const_Ioo]

private theorem div_index_succ (M n : ℕ) :
    (n : ℝ) / M + 1 / M = ((n + 1 : ℕ) : ℝ) / M := by
  rw [Nat.cast_add, Nat.cast_one, add_div]

/-- The arc of a run is the interior of the union of its half-open bins. `db: cell-arc` -/
theorem coe_cellArc_eq_interior (M k : ℕ) [NeZero M] (j : ZMod M) (hk : 0 < k) (hkM : k < M) :
    (cellArc M k j hk hkM : Set (OnePoint ℝ)) = interior (⋃ i ∈ cyclicArc M k j, cellBin M i) := by
  rw [union_cellBins, interior_turnPoint_image_Ico (turn_bounds j hk hkM).2]
  rfl

/-- The arc of a run whose start is given by any integer. `db: cell-arc` -/
theorem coe_cellArc_intCast' (M L : ℕ) [NeZero M] (i : ℤ) (hpos : 0 < L) (hL : L < M) :
    (cellArc M L (i : ZMod M) hpos hL : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo ((i : ℝ) / M) (((i : ℝ) + L) / M) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hv : (((i : ZMod M).val : ℕ) : ℝ) = (i : ℝ) - M * ((i / M : ℤ) : ℝ) := by
    have h : (((i : ZMod M).val : ℕ) : ℤ) = i - M * (i / M) := by
      rw [ZMod.val_intCast, Int.emod_def]
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
  have h₁ : (i : ℝ) / M = ((i : ZMod M).val : ℝ) / M + ((i / M : ℤ) : ℝ) := by
    rw [hv]; field_simp; ring
  have h₂ : ((i : ℝ) + L) / M =
      (((i : ZMod M).val + L : ℕ) : ℝ) / M + ((i / M : ℤ) : ℝ) := by
    rw [Nat.cast_add, hv]; field_simp; ring
  rw [h₁, h₂, ← image_add_const_Ioo, image_image]
  simp only [circleTurnPoint_add_int]
  rfl

/-- The closure of the arc of a run is the image of the closed turn interval. `db: cell-arc` -/
theorem closure_cellArc (M k : ℕ) [NeZero M] (j : ZMod M) (hk : 0 < k) (hkM : k < M) :
    closure (cellArc M k j hk hkM : Set (OnePoint ℝ)) =
      circleTurnPoint '' Icc ((j.val : ℝ) / M) (((j.val + k : ℕ) : ℝ) / M) :=
  closure_turnPoint_image_Ioo (turn_bounds j hk hkM).1

/-- Rotation by one cell moves each bin to the next one, also across the seam. `db: cell-bin` -/
theorem mobiusRot_smul_cellBin (M : ℕ) [NeZero M] (i : ZMod M) :
    (mobiusRot (2 * Real.pi * (1 / M)) • ·) '' cellBin M i = cellBin M (i + 1) := by
  rw [cellBin, rotate_turnPoint_image, image_add_const_Ico, div_index_succ, div_index_succ,
    cellBin_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]

/-- Rotation by one cell moves the arc by one cell, also across the seam. `db: cell-arc` -/
theorem mobiusRot_smul_cellArc (M k : ℕ) [NeZero M] (j : ZMod M) (hk : 0 < k) (hkM : k < M) :
    mobiusRot (2 * Real.pi * (1 / M)) • cellArc M k j hk hkM = cellArc M k (j + 1) hk hkM := by
  apply ProperArc.ext
  rw [coe_mobius_smul_arc]
  change (mobiusRot (2 * Real.pi * (1 / M)) • ·) ''
      (circleTurnPoint '' Ioo ((j.val : ℝ) / M) (((j.val + k : ℕ) : ℝ) / M)) =
    circleTurnPoint '' Ioo (((j + 1).val : ℝ) / M) ((((j + 1).val + k : ℕ) : ℝ) / M)
  rw [rotate_turnPoint_image, image_add_const_Ioo, div_index_succ, div_index_succ,
    show j.val + k + 1 = j.val + 1 + k by omega, turnPoint_Ioo_natCast,
    Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]

end CftAnyons
