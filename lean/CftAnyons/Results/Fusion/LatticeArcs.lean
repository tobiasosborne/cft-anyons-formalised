/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.CyclicArc
public import CftAnyons.Defs.LatticeArc
public import CftAnyons.Defs.ProperArc
public import CftAnyons.Defs.StageAlgebra
import CftAnyons.Results.Fusion.StageAlgebra

/-! # Isotony and locality of the arc algebras of a stage -/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

namespace CftAnyons

private theorem cellBin_eq_of_mem {M : ℕ} [NeZero M] {i j : ZMod M} {p : OnePoint ℝ}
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

/-- The midpoint of a cell lies in the open arc of a run exactly if the cell belongs to the run.
-/
private theorem midpoint_mem_cellArc {M k : ℕ} [NeZero M] {j : ZMod M} (hk : 0 < k) (hkM : k < M)
    (i : ZMod M) : circleTurnPoint (((i.val : ℝ) + 1 / 2) / M) ∈ cellArc M k j hk hkM ↔
      i ∈ cyclicArc M k j := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hmid : ((i.val : ℝ) + 1 / 2) / M ∈
      Ioo ((i.val : ℝ) / M) (((i.val + 1 : ℕ) : ℝ) / M) := by
    push_cast
    constructor <;> (apply div_lt_div_of_pos_right _ hM; linarith)
  have hbin := mem_image_of_mem circleTurnPoint (Ioo_subset_Ico_self hmid)
  rw [← SetLike.mem_coe, coe_cellArc_eq_interior]
  constructor
  · intro h
    obtain ⟨l, hl, hp⟩ := mem_iUnion₂.1 (interior_subset h)
    rwa [cellBin_eq_of_mem hbin hp]
  · intro h
    have hlt : (i.val : ℝ) / M < ((i.val + 1 : ℕ) : ℝ) / M := hmid.1.trans hmid.2
    have hle : ((i.val + 1 : ℕ) : ℝ) / M < (i.val : ℝ) / M + 1 := by
      have h1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
      push_cast
      rw [add_div, add_lt_add_iff_left, div_lt_one hM]
      exact h1
    refine interior_maximal ?_ (turnPoint_image_Ioo_proper hlt hle).1 (mem_image_of_mem _ hmid)
    exact (image_mono Ioo_subset_Ico_self).trans (subset_iUnion₂_of_subset i h subset_rfl)

private theorem cyclicArc_subset_of_cellArc_le {M k k' : ℕ} [NeZero M] {j j' : ZMod M} {hk : 0 < k}
    {hkM : k < M} {hk' : 0 < k'} {hkM' : k' < M}
    (h : cellArc M k j hk hkM ≤ cellArc M k' j' hk' hkM') : cyclicArc M k j ⊆ cyclicArc M k' j' :=
  fun i hi ↦ (midpoint_mem_cellArc hk' hkM' i).1 (h ((midpoint_mem_cellArc hk hkM i).2 hi))

private theorem disjoint_cyclicArc_of_cellArc {M k k' : ℕ} [NeZero M] {j j' : ZMod M} {hk : 0 < k}
    {hkM : k < M} {hk' : 0 < k'} {hkM' : k' < M} {I J : ProperArc}
    (hIJ : Disjoint (I : Set (OnePoint ℝ)) J) (h : cellArc M k j hk hkM ≤ I)
    (h' : cellArc M k' j' hk' hkM' ≤ J) : Disjoint (cyclicArc M k j) (cyclicArc M k' j') :=
  Finset.disjoint_left.2 fun i hi hi' ↦ Set.disjoint_left.1 hIJ
    (h ((midpoint_mem_cellArc hk hkM i).2 hi)) (h' ((midpoint_mem_cellArc hk' hkM' i).2 hi'))

/-- The arc of a run whose start is given by any integer. A private lemma of
`CollarArithmetic.lean`. -/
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
  have hp (t : ℝ) (q : ℤ) : circleTurnPoint (t + q) = circleTurnPoint t := by
    simp only [circleTurnPoint, mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  rw [h₁, h₂, ← image_add_const_Ioo, image_image]
  simp only [hp]
  rfl

/-- `I ⋐ J` in turns from one cut: with a common chart the ends of `I` lie strictly between those
of `J`. -/
theorem ProperArc.CompactlyInside.exists_turns {I J : ProperArc} (h : I.CompactlyInside J) :
    ∃ a a' b' b : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧ b < a + 1 ∧
      (I : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo a' b' ∧
      (J : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo a b := by
  obtain ⟨p, hp⟩ := J.2.2.2
  rw [interior_compl] at hp
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective p
  have hcI : circleTurnPoint c ∉ closure (I : Set (OnePoint ℝ)) :=
    fun hc ↦ hp (subset_closure (h hc))
  obtain ⟨a, b, hca, hab, hbc, hJ⟩ := J.turnArc_of_cut hp
  obtain ⟨a', b', hca', hab', hbc', hI⟩ := I.turnArc_of_cut hcI
  have hcl : closure (I : Set (OnePoint ℝ)) = circleTurnPoint '' Icc a' b' := by
    rw [hI, closure_turnPoint_image_Ioo hab']
  have key : ∀ x ∈ Icc a' b', x ∈ Ioo a b := by
    intro x hx
    have hxJ : circleTurnPoint x ∈ (J : Set (OnePoint ℝ)) :=
      h (by rw [hcl]; exact mem_image_of_mem _ hx)
    rw [hJ] at hxJ
    obtain ⟨y, hy, he⟩ := hxJ
    rwa [← circleTurnPoint_injOn_Ico c ⟨(hca.trans hy.1).le, hy.2.trans hbc⟩
      ⟨hca'.le.trans hx.1, hx.2.trans_lt hbc'⟩ he]
  exact ⟨a, a', b', b, (key a' (left_mem_Icc.2 hab'.le)).1, hab',
    (key b' (right_mem_Icc.2 hab'.le)).2, by linarith, hI, hJ⟩

end CftAnyons

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Isotony. `module: lattice-arcs.mono` -/
theorem latticeArc_mono (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) [NeZero M]
    {I J : ProperArc} (h : I ≤ J) : latticeArc Y Y' M I ≤ latticeArc Y Y' M J :=
  StarAlgebra.adjoin_mono fun _ ⟨r, j, hr, hrM, hI, ha⟩ ↦ ⟨r, j, hr, hrM, hI.trans h, ha⟩

/-- The algebra of a run lies in that of every arc that contains its cell arc.
`module: lattice-arcs.run` -/
theorem stageArc_le_latticeArc (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {r l M : ℕ}
    [NeZero M]
    (h : r + l = M) (j : ZMod M) (hr : 0 < r) (hrM : r < M) {I : ProperArc}
    (hI : cellArc M r j hr hrM ≤ I) : stageArc Y Y' h j ≤ latticeArc Y Y' M I := by
  obtain rfl : l = M - r := by omega
  exact fun a ha ↦ StarAlgebra.subset_adjoin ℂ _ ⟨r, j, hr, hrM, hI, ha⟩

/-- The algebra of an arc lies in that of every proper run whose cell arc contains the arc.
`module: lattice-arcs.le_run` -/
theorem latticeArc_le_stageArc (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {r l M : ℕ}
    [NeZero M]
    (h : r + l = M) (j : ZMod M) (hr : 0 < r) (hrM : r < M) {I : ProperArc}
    (hI : I ≤ cellArc M r j hr hrM) : latticeArc Y Y' M I ≤ stageArc Y Y' h j :=
  StarAlgebra.adjoin_le fun _ ⟨_, _, _, _, hI', ha⟩ ↦
    stageArc_mono Y Y' _ h _ _ hrM (cyclicArc_subset_of_cellArc_le (hI'.trans hI)) ha

/-- Locality, also at the seam and at the point `∞`. `module: lattice-arcs.commute` -/
theorem latticeArc_commute (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) [NeZero M]
    {I J : ProperArc} (h : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)))
    {a b : StageAlgebra C Y M} (ha : a ∈ latticeArc Y Y' M I) (hb : b ∈ latticeArc Y Y' M J) :
    Commute a b := by
  let S (I : ProperArc) : Set (StageAlgebra C Y M) := {a | ∃ (r : ℕ) (j : ZMod M) (hr : 0 < r)
    (hrM : r < M), cellArc M r j hr hrM ≤ I ∧ a ∈ stageArc Y Y' (Nat.add_sub_of_le hrM.le) j}
  have hS {x y} (hx : x ∈ S I) (hy : y ∈ S J) : Commute x y := by
    obtain ⟨r, j, hr, hrM, hI, hx⟩ := hx
    obtain ⟨r', j', hr', hrM', hJ, hy⟩ := hy
    exact stageArc_commute Y Y' _ _ j j' (disjoint_cyclicArc_of_cellArc h hI hJ) x y hx hy
  have hstar {y} (hy : y ∈ S J) : star y ∈ S J := by
    obtain ⟨r', j', hr', hrM', hJ, hy⟩ := hy
    exact ⟨r', j', hr', hrM', hJ, star_mem hy⟩
  have hle : latticeArc Y Y' M I ≤ StarSubalgebra.centralizer ℂ (S J) :=
    StarAlgebra.adjoin_le fun x hx ↦ (StarSubalgebra.mem_centralizer_iff ℂ).2 fun y hy ↦
      ⟨(hS hx hy).symm.eq, (hS hx (hstar hy)).symm.eq⟩
  have hb' := StarAlgebra.adjoin_le_centralizer_centralizer ℂ (S J) hb
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 hb' a (hle ha)).1

end CategoryTheory.Center
