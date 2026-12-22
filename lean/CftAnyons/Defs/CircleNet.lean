/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.TrivialMobiusNet
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-! # Nets of von Neumann algebras on the circle -/

@[expose] public section

open Set Filter OnePoint Topology

namespace CftAnyons

/-- `J` is compactly inside `I`: the closure of `J` in the circle lies in `I`.
`db: compactly-inside` -/
def ProperArc.CompactlyInside (J I : ProperArc) : Prop :=
  closure (J : Set (OnePoint ℝ)) ⊆ (I : Set (OnePoint ℝ))

/-- `I ⋐ J` in turns from one cut: with a common chart the ends of `I` lie strictly between those
of `J`. `db: compactly-inside` -/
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

private theorem closure_coe_Ioo {a b : ℝ} (hab : a < b) :
    closure (((↑) : ℝ → OnePoint ℝ) '' Ioo a b) = ((↑) : ℝ → OnePoint ℝ) '' Icc a b := by
  apply subset_antisymm
  · exact (isCompact_Icc.image OnePoint.continuous_coe).isClosed.closure_subset_iff.mpr
      (image_mono Ioo_subset_Icc_self)
  · rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image OnePoint.continuous_coe

/-- Interpolation: between two compactly nested arcs lies a third. `db: compactly-inside` -/
theorem ProperArc.exists_compactlyInside_between {J I : ProperArc} (h : J.CompactlyInside I) :
    ∃ K : ProperArc, J.CompactlyInside K ∧ K.CompactlyInside I := by
  obtain ⟨p, hp⟩ := I.property.2.2
  let e := (netCayley.trans (Homeomorph.mulLeft (-((netCayley p)⁻¹)))).trans netCayley.symm
  have ep : e p = ∞ := by
    apply netCayley.injective
    simp [e]
  have hmap : (J.map e).CompactlyInside (I.map e) := by
    simpa only [ProperArc.CompactlyInside, ProperArc.coe_map, ← e.image_closure] using image_mono h
  have hI : ∞ ∈ interior ((I.map e : Set (OnePoint ℝ))ᶜ) := by
    rw [ProperArc.coe_map, ← e.image_compl, ← e.image_interior, ← ep]
    exact mem_image_of_mem e hp
  have hJ : ∞ ∈ interior ((J.map e : Set (OnePoint ℝ))ᶜ) := by
    rw [interior_compl] at hI ⊢
    exact fun hmem ↦ hI (subset_closure (hmap hmem))
  obtain ⟨a, b, hab, hI'⟩ := (I.map e).eq_ofIoo_of_infty_mem_interior_compl hI
  obtain ⟨c, d, hcd, hJ'⟩ := (J.map e).eq_ofIoo_of_infty_mem_interior_compl hJ
  rw [hI', hJ', ProperArc.CompactlyInside, ProperArc.coe_ofIoo, ProperArc.coe_ofIoo,
    closure_coe_Ioo hcd] at hmap
  have hsub : Icc c d ⊆ Ioo a b := by
    intro x hx
    exact OnePoint.coe_injective.mem_set_image.mp (hmap (mem_image_of_mem _ hx))
  obtain ⟨u, hau, huc⟩ := exists_between (hsub (left_mem_Icc.mpr hcd.le)).1
  obtain ⟨v, hdv, hvb⟩ := exists_between (hsub (right_mem_Icc.mpr hcd.le)).2
  have huv := huc.trans (hcd.trans hdv)
  let L := ofIoo u v huv
  have pull {X Y : ProperArc} (hh : X.CompactlyInside Y) :
      (X.map e.symm).CompactlyInside (Y.map e.symm) := by
    simpa only [ProperArc.CompactlyInside, ProperArc.coe_map, ← e.symm.image_closure] using
      image_mono (f := e.symm) hh
  have hleft : (J.map e).CompactlyInside L := by
    rw [hJ', ProperArc.CompactlyInside, ProperArc.coe_ofIoo, closure_coe_Ioo hcd]
    rw [show (L : Set (OnePoint ℝ)) = _ from coe_ofIoo u v huv]
    exact image_mono (show Icc c d ⊆ Ioo u v from
      fun _ hx ↦ ⟨huc.trans_le hx.1, hx.2.trans_lt hdv⟩)
  have hright : L.CompactlyInside (I.map e) := by
    rw [hI', ProperArc.CompactlyInside, ProperArc.coe_ofIoo]
    rw [closure_coe_Ioo huv, coe_ofIoo]
    exact image_mono (show Icc u v ⊆ Ioo a b from
      fun _ hx ↦ ⟨hau.trans_le hx.1, hx.2.trans_lt hvb⟩)
  have unmap (X : ProperArc) : (X.map e).map e.symm = X := by
    apply ProperArc.ext
    simp [image_image]
  exact ⟨L.map e.symm, unmap J ▸ pull hleft, unmap I ▸ pull hright⟩

/-- The translated positive half-line is the image of `(a, ∞)`. `db: net-positive-half-line` -/
theorem coe_mobiusTranslate_smul_positiveHalfLine (a : ℝ) :
    ((mobiusTranslate a • ProperArc.positiveHalfLine : ProperArc) : Set (OnePoint ℝ)) =
      ((↑) : ℝ → OnePoint ℝ) '' Ioi a := by
  rw [coe_mobius_smul_arc, ProperArc.coe_positiveHalfLine, image_image]
  simp only [mobiusTranslate_smul_coe, ← image_image, image_add_const_Ioi, zero_add]

/-- The complement of the translated positive half-line is the image of `(-∞, a)`.
`db: net-positive-half-line` -/
theorem coe_compl_mobiusTranslate_smul_positiveHalfLine (a : ℝ) :
    ((mobiusTranslate a • ProperArc.positiveHalfLine).compl : Set (OnePoint ℝ)) =
      ((↑) : ℝ → OnePoint ℝ) '' Iio a := by
  rw [ProperArc.coe_compl, coe_mobiusTranslate_smul_positiveHalfLine]
  ext p
  induction p using OnePoint.rec with
  | infty =>
    rw [interior_compl]
    have ht := OnePoint.tendsto_coe_infty (X := ℝ)
    have hmem : (∞ : OnePoint ℝ) ∈ closure (((↑) : ℝ → OnePoint ℝ) '' Ioi a) :=
      mem_closure_of_tendsto
        (ht.mono_left (atTop_le_cocompact.trans cocompact_le_coclosedCompact))
        ((eventually_gt_atTop a).mono fun _ h ↦ mem_image_of_mem _ h)
    simp [hmem]
  | coe x =>
    change x ∈ ((↑) : ℝ → OnePoint ℝ) ⁻¹' interior _ ↔ _
    rw [OnePoint.isOpenMap_coe.preimage_interior_eq_interior_preimage OnePoint.continuous_coe,
      preimage_compl, preimage_image_eq _ OnePoint.coe_injective, compl_Ioi, interior_Iic]
    exact OnePoint.coe_injective.mem_set_image.symm

/-- Removing `∞` from the complement of a bounded interval leaves the two outer half-lines.
`db: net-affine-interval` -/
theorem coe_compl_ofIoo_diff_infty (a b : ℝ) (h : a < b) :
    ((ProperArc.ofIoo a b h).compl : Set (OnePoint ℝ)) \ {∞} =
      ((↑) : ℝ → OnePoint ℝ) '' Iio a ∪ ((↑) : ℝ → OnePoint ℝ) '' Ioi b := by
  rw [ProperArc.coe_compl, ProperArc.coe_ofIoo, interior_compl, closure_coe_Ioo h]
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe x =>
    simp only [Set.mem_sdiff, mem_compl_iff, mem_singleton_iff, coe_ne_infty, not_false_eq_true,
      and_true, mem_union, OnePoint.coe_injective.mem_set_image, mem_Icc, mem_Iio, mem_Ioi]
    rw [not_and_or, not_le, not_le]

/-- `∞` lies in the complement of a bounded interval. `db: net-affine-interval` -/
theorem infty_mem_compl_ofIoo (a b : ℝ) (h : a < b) :
    (∞ : OnePoint ℝ) ∈ ((ProperArc.ofIoo a b h).compl : Set (OnePoint ℝ)) := by
  rw [ProperArc.coe_compl, ProperArc.coe_ofIoo, interior_compl, closure_coe_Ioo h]
  simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A local net on proper circle arcs with a unit vacuum: isotony, locality and a vector of
norm one, nothing else. `db: circle-net` -/
structure CircleNet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The inclusion-monotone assignment of local von Neumann algebras (isotony). -/
  algebras : ProperArc →o VonNeumannAlgebra H
  /-- Operators localised in disjoint arcs commute. -/
  locality {I J : ProperArc} :
    Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ a ∈ algebras I, ∀ b ∈ algebras J, Commute a b
  /-- The distinguished vacuum vector. -/
  vacuum : H
  /-- The vacuum is normalised. -/
  vacuum_norm : ‖vacuum‖ = 1

/-- Forget covariance and positive energy. `db: local-mobius-net-to-circle-net` -/
def LocalMobiusNet.toCircleNet (A : LocalMobiusNet H) : CircleNet H where
  algebras := A.algebras
  locality := A.locality
  vacuum := A.vacuum
  vacuum_norm := A.vacuum_norm

namespace CircleNet

/-- Irreducibility: the commutant of all local algebras consists of the scalars.
`db: circle-net-irreducible` -/
def IsIrreducible (A : CircleNet H) : Prop :=
  Set.centralizer (⋃ I : ProperArc, (A.algebras I : Set (H →L[ℂ] H))) ⊆
    Set.range fun z : ℂ ↦ z • (1 : H →L[ℂ] H)

/-- The vacuum is cyclic and separating for the algebra of every proper arc.
`db: circle-net-cyclic-separating` -/
def HasCyclicSeparatingVacuum (A : CircleNet H) : Prop :=
  ∀ I : ProperArc,
    Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))) ∧
      ∀ a ∈ A.algebras I, a A.vacuum = 0 → a = 0

/-- Haag duality: the algebra of the complementary arc is the commutant.
`db: circle-net-haag-dual` -/
def IsHaagDual (A : CircleNet H) : Prop :=
  ∀ I : ProperArc, A.algebras I.compl = (A.algebras I).commutant

/-- Inner continuity: the algebra of an arc is generated by the algebras of the arcs compactly
inside it. `db: circle-net-inner-continuous` -/
def IsInnerContinuous (A : CircleNet H) : Prop :=
  ∀ I : ProperArc, (A.algebras I : Set (H →L[ℂ] H)) =
    Set.centralizer (Set.centralizer
      (⋃ (J : ProperArc) (_ : J.CompactlyInside I), (A.algebras J : Set (H →L[ℂ] H))))

/-- Strong additivity: removing one point `p` of an arc, the algebras of the two remaining arcs
generate the algebra of the arc. The point may be `∞` of the real chart.
`db: circle-net-strongly-additive` -/
def IsStronglyAdditive (A : CircleNet H) : Prop :=
  ∀ (I I₁ I₂ : ProperArc) (p : OnePoint ℝ), p ∈ I →
    (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂ →
      (A.algebras I : Set (H →L[ℂ] H)) =
        Set.centralizer (Set.centralizer
          ((A.algebras I₁ : Set (H →L[ℂ] H)) ∪ A.algebras I₂))

/-- `R` is a strongly continuous unitary representation of the rotations with period one turn
(`R x` rotates counterclockwise by `x` turns, `R 1 = 1`) that fixes the vacuum and acts covariantly
on the net. No sign condition on the generator. `db: circle-net-rotations` -/
structure IsRotationCovariant (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) : Prop where
  map_zero : R 0 = 1
  map_add : ∀ x y, R (x + y) = R x * R y
  map_one : R 1 = 1
  continuous : ∀ ξ : H, Continuous fun x ↦ (R x : H →L[ℂ] H) ξ
  vacuum : ∀ x, (R x : H →L[ℂ] H) A.vacuum = A.vacuum
  covariant : ∀ (x : ℝ) (I : ProperArc),
    (fun T : H →L[ℂ] H ↦ (R x : H →L[ℂ] H) * T * star (R x : H →L[ℂ] H)) ''
      (A.algebras I : Set (H →L[ℂ] H)) =
        (A.algebras (mobiusRot (2 * Real.pi * x) • I) : Set (H →L[ℂ] H))

end CircleNet

/-- The trivial net on `ℂ` as a `CircleNet`, forgotten from `trivialMobiusNet`.
`db: trivial-circle-net` -/
noncomputable def trivialCircleNet : CircleNet ℂ := trivialMobiusNet.toCircleNet

section examples
open CircleNet

private theorem trivial_algebras (I : ProperArc) :
    (trivialCircleNet.algebras I : Set (ℂ →L[ℂ] ℂ)) = univ :=
  trivialMobiusNet_algebras I

private theorem eq_smul_one (T : ℂ →L[ℂ] ℂ) : T = T 1 • (1 : ℂ →L[ℂ] ℂ) := by
  ext
  simp

private theorem centralizer_complex (s : Set (ℂ →L[ℂ] ℂ)) : Set.centralizer s = univ := by
  ext T
  simp only [Set.mem_centralizer_iff, mem_univ, iff_true]
  intro X _
  rw [eq_smul_one X]
  simp


/-- The trivial circle net is irreducible.
`db: trivial-circle-net` -/
theorem trivialCircleNet_isIrreducible : trivialCircleNet.IsIrreducible := by
  exact fun T _ ↦ ⟨T 1, (eq_smul_one T).symm⟩
/-- The trivial circle net has a cyclic and separating vacuum.
`db: trivial-circle-net` -/
theorem trivialCircleNet_hasCyclicSeparatingVacuum :
    trivialCircleNet.HasCyclicSeparatingVacuum := by
  intro I
  change Dense ((fun T : ℂ →L[ℂ] ℂ ↦ T trivialMobiusNet.vacuum) ''
    (trivialCircleNet.algebras I : Set (ℂ →L[ℂ] ℂ))) ∧ _
  rw [trivial_algebras, trivialMobiusNet_vacuum, image_univ, range_eq_univ.mpr]
  · refine ⟨dense_univ, fun T _ hT ↦ ?_⟩
    change T trivialMobiusNet.vacuum = 0 at hT
    rw [trivialMobiusNet_vacuum] at hT
    rw [eq_smul_one T, hT, zero_smul]
  · exact fun z ↦ ⟨z • (1 : ℂ →L[ℂ] ℂ), by simp [smul_eq_mul]⟩
/-- The trivial circle net is Haag dual.
`db: trivial-circle-net` -/
theorem trivialCircleNet_isHaagDual : trivialCircleNet.IsHaagDual := by
  intro I
  apply SetLike.coe_injective
  rw [trivial_algebras, VonNeumannAlgebra.coe_commutant, centralizer_complex]
/-- The trivial circle net is inner continuous.
`db: trivial-circle-net` -/
theorem trivialCircleNet_isInnerContinuous : trivialCircleNet.IsInnerContinuous := by
  intro I
  rw [trivial_algebras, centralizer_complex]
/-- The trivial circle net is strongly additive.
`db: trivial-circle-net` -/
theorem trivialCircleNet_isStronglyAdditive : trivialCircleNet.IsStronglyAdditive := by
  intro I _ _ _ _ _
  rw [trivial_algebras, centralizer_complex]
/-- The constant representation gives rotation covariance of the trivial circle net.
`db: trivial-circle-net` -/
theorem trivialCircleNet_isRotationCovariant :
    trivialCircleNet.IsRotationCovariant fun _ ↦ 1 := by
  refine ⟨rfl, fun _ _ ↦ (one_mul _).symm, rfl, ?_, ?_, ?_⟩
  · intro ξ
    exact continuous_const
  · intro x
    simp
  · intro x I
    rw [trivial_algebras, trivial_algebras]
    simp

/-- The rotations of a local Möbius-covariant net, in turns, are rotation covariant.
`db: circle-net-rotations` -/
theorem LocalMobiusNet.toCircleNet_isRotationCovariant (A : LocalMobiusNet H) :
    A.toCircleNet.IsRotationCovariant fun x ↦ A.U (mobiusRot (2 * Real.pi * x)) := by
  refine ⟨?_, ?_, ?_, ?_, fun x ↦ A.vacuum_invariant (mobiusRot (2 * Real.pi * x)), ?_⟩
  · have h := mobiusRot_add 0 (2 * Real.pi)
    simp only [zero_add, mobiusRot_two_pi, mul_one] at h
    simp only [mul_zero, ← h, map_one]
  · intro x y
    rw [mul_add, mobiusRot_add, map_mul]
  · rw [mul_one, mobiusRot_two_pi, map_one]
  · intro ξ
    exact (A.stronglyContinuous ξ).comp (continuous_mobiusRot.comp (continuous_const.mul
      continuous_id))
  · intro x I
    have hc := A.covariance (mobiusRot (2 * Real.pi * x)) I
    rw [map_inv, show (↑(A.U (mobiusRot (2 * Real.pi * x)))⁻¹ : H →L[ℂ] H) =
      star (A.U (mobiusRot (2 * Real.pi * x)) : H →L[ℂ] H) from Unitary.coe_star] at hc
    exact hc

end examples

end CftAnyons
