/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.SplitProperty
import CftAnyons.Defs.BoundedArc
import CftAnyons.Defs.ShortArc
import CftAnyons.ForMathlib.IsometryRestrictCommute
import CftAnyons.ForMathlib.UnitaryGroupSum
import CftAnyons.ForMathlib.WeakCoefficientLimit
import CftAnyons.Results.Nets.ChargedIsometries
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.SpatialSplit

/-!
# Strong additivity of the net of fixed points

Let the point `p` cut the arc `I` into `I₁` and `I₂`.

* `CftAnyons.LocalMobiusNet.exists_mobius_shrink`: there are Möbius maps that preserve `I₁` and `I₂`
  and whose implementers conjugate every operator of the arc `I` to a sequence that tends weakly to
  its vacuum expectation. The maps are dilations that shrink `I` to `p`. By locality a weak limit
  point commutes with the algebras of all arcs that do not contain `p`, and by strong additivity
  with all arc algebras, so it is a scalar.
* `CftAnyons.IsFixedPointNet.isStronglyAdditive`: the net of fixed points of a finite symmetry group
  `G` is strongly additive. For `a₁`, `ψ₁` of the arc `I₁` and `a₂`, `ψ₂` of the arc `I₂` the
  products of the averages of `a₁ ψ₁,ₙ*` and `ψ₂,ₙ a₂`, with the operators `ψ` shrunk to `p`, tend
  weakly to `∑ u v, ⟪ψ₁ Ω, u⁻¹ v ψ₂ Ω⟫ • (u a₁ u*) (v a₂ v*)`. The members of `G` are linearly
  independent, so the coefficients span all functions of `u⁻¹ v`. The delta function gives the
  average of `a₁ a₂`, and the products `a₁ a₂` generate the algebra of the arc `I`.
-/

@[expose] public section

open ContinuousLinearMap Filter OnePoint Set
open scoped Pointwise Topology

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

/-! ### Cutting an arc at a point -/

/-- A point of an arc cuts it into two disjoint arcs. -/
private theorem ProperArc.exists_cut {J : ProperArc} {p : OnePoint ℝ} (hp : p ∈ J) :
    ∃ J₁ J₂ : ProperArc, (J : Set (OnePoint ℝ)) \ {p} = (J₁ : Set (OnePoint ℝ)) ∪ J₂ ∧
      Disjoint (J₁ : Set (OnePoint ℝ)) J₂ := by
  obtain ⟨q, hq⟩ := J.property.2.2
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective q
  rw [interior_compl] at hq
  obtain ⟨a, b, hca, hab, hbc, hJ⟩ := J.turnArc_of_cut hq
  have hb : b < a + 1 := by linarith
  obtain rfl : J = .ofTurnIoo a b hab hb := ProperArc.ext (by rw [hJ, coe_ofTurnIoo])
  rw [← SetLike.mem_coe, coe_ofTurnIoo] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  exact ⟨_, _, ofTurnIoo_sdiff_singleton hab hb ht.1 ht.2,
    disjoint_ofTurnIoo _ _ _ _ le_rfl (by linarith)⟩

/-- Two arcs that together are an arc without one of its points are disjoint. -/
private theorem ProperArc.disjoint_of_cut {I I₁ I₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I)
    (hI : (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂) :
    Disjoint (I₁ : Set (OnePoint ℝ)) I₂ := by
  obtain ⟨J₁, J₂, hJ, hd⟩ := ProperArc.exists_cut hp
  rw [hJ] at hI
  have hside {L : ProperArc} (hL : (L : Set (OnePoint ℝ)) ⊆ (J₁ : Set (OnePoint ℝ)) ∪ J₂) :=
    L.isConnected.isPreconnected.subset_or_subset J₁.isOpen J₂.isOpen hd hL
  rcases hside (subset_union_left.trans hI.symm.subset) with h₁ | h₁ <;>
    rcases hside (subset_union_right.trans hI.symm.subset) with h₂ | h₂
  · obtain ⟨x, hx⟩ := J₂.isConnected.nonempty
    exact absurd hx (disjoint_left.mp hd (union_subset h₁ h₂ (hI.subset (.inr hx))))
  · exact hd.mono h₁ h₂
  · exact hd.symm.mono h₁ h₂
  · obtain ⟨x, hx⟩ := J₁.isConnected.nonempty
    exact absurd (union_subset h₁ h₂ (hI.subset (.inl hx))) (disjoint_left.mp hd hx)

/-! ### Dilations that shrink an arc to a point -/

/-- A Möbius map takes a point `p` of an arc to `0` and the arc to a bounded interval. -/
private theorem exists_mobius_chart {I : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I) :
    ∃ (g : PSL) (a b : ℝ), a < 0 ∧ 0 < b ∧ g • p = ((0 : ℝ) : OnePoint ℝ) ∧
      ((g • I : ProperArc) : Set (OnePoint ℝ)) = (↑) '' Ioo a b := by
  obtain ⟨r, hr⟩ := I.property.2.2
  obtain ⟨h, hh⟩ : ∃ h : PSL, h • r = ∞ := by
    induction r using OnePoint.rec with
    | infty => exact ⟨1, one_smul _ _⟩
    | coe r =>
      let m : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
        ⟨!![0, -1; 1, -r], by simp [Matrix.det_fin_two]⟩
      exact ⟨m, by rw [mobius_mk_smul_coe, ite_eq_left (by simp [m])]⟩
  have hinf : ∞ ∈ interior (((h • I : ProperArc) : Set (OnePoint ℝ))ᶜ) := by
    rw [← ProperArc.coe_compl, ← mobius_smul_compl, coe_mobius_smul_arc, ← hh]
    exact mem_image_of_mem _ (I.coe_compl ▸ hr)
  obtain ⟨a, b, hab, hI⟩ := (h • I).eq_ofIoo_of_infty_mem_interior_compl hinf
  obtain ⟨q, hq, hqp⟩ : h • p ∈ ((↑) : ℝ → OnePoint ℝ) '' Ioo a b := by
    rw [← ProperArc.coe_ofIoo a b hab, ← hI, coe_mobius_smul_arc]
    exact mem_image_of_mem _ hp
  refine ⟨mobiusTranslate (-q) * h, a - q, b - q, by linarith [hq.1], by linarith [hq.2], ?_, ?_⟩
  · rw [mul_smul, ← hqp, mobiusTranslate_smul_coe, add_neg_cancel]
  · rw [mul_smul, hI, coe_mobius_smul_arc, ProperArc.coe_ofIoo, image_image]
    simp only [mobiusTranslate_smul_coe, ← sub_eq_add_neg]
    rw [← image_sub_const_Ioo, image_image]

/-- If the arc `I` without its point `p` is the union of the arcs `I₁` and `I₂`, there are Möbius
maps that take each of these two arcs into itself and shrink `I` to `p`. -/
private theorem exists_mobius_shrink_arc {I I₁ I₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I)
    (hI : (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂) :
    ∃ m : ℕ → PSL, (∀ n, m n • I₁ ≤ I₁) ∧ (∀ n, m n • I₂ ≤ I₂) ∧
      ∀ O : Set (OnePoint ℝ), IsOpen O → p ∈ O →
        ∀ᶠ n in atTop, ((m n • I : ProperArc) : Set (OnePoint ℝ)) ⊆ O := by
  obtain ⟨g, a, b, ha, hb, hgp, hgI⟩ := exists_mobius_chart hp
  let d (s : ℝ) : PSL := g⁻¹ * mobiusDilate (-s) * g
  have hd (s : ℝ) (x : OnePoint ℝ) : d s • x = g⁻¹ • mobiusDilate (-s) • g • x := by
    simp only [d, mul_smul]
  have hdp (s : ℝ) : d s • p = p := by
    rw [hd, hgp, mobiusDilate_smul_coe, mul_zero, ← hgp, inv_smul_smul]
  -- A point of `I` has a real coordinate, which the dilation multiplies by `exp (-s)`.
  have hchart {x : OnePoint ℝ} (hx : x ∈ I) : ∃ t ∈ Ioo a b, ∀ s,
      d s • x = g⁻¹ • ((Real.exp (-s) * t : ℝ) : OnePoint ℝ) := by
    obtain ⟨t, ht, htx⟩ := hgI.subset (coe_mobius_smul_arc g I ▸ mem_image_of_mem _ hx)
    exact ⟨t, ht, fun s ↦ by rw [hd, ← mobiusDilate_smul_coe, htx]⟩
  have hdI {x : OnePoint ℝ} (hx : x ∈ I) {s : ℝ} (hs : 0 ≤ s) : d s • x ∈ I := by
    obtain ⟨t, ht, htx⟩ := hchart hx
    have h₀ := Real.exp_pos (-s)
    have h₁ : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmem : ((Real.exp (-s) * t : ℝ) : OnePoint ℝ) ∈ ((g • I : ProperArc) : Set _) :=
      hgI.symm.subset (mem_image_of_mem _
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
    rw [coe_mobius_smul_arc] at hmem
    obtain ⟨y, hy, hyt⟩ := hmem
    rw [htx, ← hyt]
    simpa using hy
  -- The orbit of a point of one of the two arcs is connected and avoids `p`.
  have hle {L L' : ProperArc} (hL : (I : Set (OnePoint ℝ)) \ {p} = (L : Set (OnePoint ℝ)) ∪ L')
      {s : ℝ} (hs : 0 ≤ s) : d s • L ≤ L := by
    change ((d s • L : ProperArc) : Set (OnePoint ℝ)) ⊆ L
    rw [coe_mobius_smul_arc]
    rintro _ ⟨x, hx, rfl⟩
    have hxI := hL.symm.subset (.inl hx)
    have hc : Continuous fun s ↦ d s • x := by
      have h₁ : Continuous fun s : ℝ ↦ mobiusDilate (-s) • g • x :=
        (continuous_mobiusDilate.comp continuous_neg).smul continuous_const
      simp only [hd]
      exact (continuous_mobius_smul g⁻¹).comp h₁
    have horbit : IsPreconnected ((fun s ↦ d s • x) '' Ici 0) :=
      isPreconnected_Ici.image _ hc.continuousOn
    have hcov : (fun s ↦ d s • x) '' Ici 0 ⊆ (L : Set (OnePoint ℝ)) ∪ L' := by
      rintro _ ⟨t, ht, rfl⟩
      refine hL.subset ⟨hdI hxI.1 ht, fun h ↦ hxI.2 (MulAction.injective (d t) ?_)⟩
      exact (mem_singleton_iff.mp h).trans (hdp t).symm
    have h₀ : x ∈ (fun s ↦ d s • x) '' Ici 0 := ⟨0, self_mem_Ici, by simp [d]⟩
    exact horbit.subset_left_of_subset_union L.isOpen L'.isOpen (ProperArc.disjoint_of_cut hp hL)
      hcov ⟨x, h₀, hx⟩ (mem_image_of_mem (fun s ↦ d s • x) (mem_Ici.mpr hs))
  refine ⟨fun n ↦ d n, fun n ↦ hle hI n.cast_nonneg,
    fun n ↦ hle (hI.trans (union_comm _ _)) n.cast_nonneg, fun O hO hpO ↦ ?_⟩
  have hV : IsOpen {t : ℝ | g⁻¹ • (t : OnePoint ℝ) ∈ O} :=
    hO.preimage ((continuous_mobius_smul g⁻¹).comp OnePoint.continuous_coe)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV 0 (by
    change g⁻¹ • ((0 : ℝ) : OnePoint ℝ) ∈ O
    rwa [← hgp, inv_smul_smul])
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-n) * (b - a)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).mul_const (b - a)
  filter_upwards [hlim.eventually_lt_const hδ] with n hn
  rw [coe_mobius_smul_arc]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht, htx⟩ := hchart hx
  change d n • x ∈ O
  rw [htx]
  refine hball ?_
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans_lt hn
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-! ### The weak limit of the dilated operators -/

/-- **Dilated operators tend to their vacuum expectation.** If the point `p` cuts the arc `I` into
`I₁` and `I₂`, there are Möbius maps that preserve `I₁` and `I₂` and whose implementers conjugate
every operator of the arc `I` to a sequence that tends weakly to its vacuum expectation.
`module: fixed-point-additive.limit` -/
theorem LocalMobiusNet.exists_mobius_shrink {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H}
    (hhaag : A.toCircleNet.IsHaagDual) (hadd : A.toCircleNet.IsStronglyAdditive)
    (hs : A.toCircleNet.HasSplitProperty) [TopologicalSpace.SeparableSpace H]
    {I I₁ I₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I)
    (hI : (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂) :
    ∃ m : ℕ → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ,
      (∀ n, m n • I₁ ≤ I₁) ∧ (∀ n, m n • I₂ ≤ I₂) ∧
      ∀ z ∈ A.algebras I, ∀ ξ η : H, Filter.Tendsto
        (fun n ↦ inner ℂ ξ (((A.U (m n) : H →L[ℂ] H) * z * star (A.U (m n) : H →L[ℂ] H)) η))
        Filter.atTop (nhds (inner ℂ A.vacuum (z A.vacuum) * inner ℂ ξ η)) := by
  obtain ⟨m, hm₁, hm₂, hm⟩ := exists_mobius_shrink_arc hp hI
  refine ⟨m, hm₁, hm₂, fun z hz ξ η ↦ (tendsto_iff_ultrafilter _ _ _).mpr fun F hF ↦ ?_⟩
  let X (n : ℕ) : H →L[ℂ] H := (A.U (m n) : H →L[ℂ] H) * z * star (A.U (m n) : H →L[ℂ] H)
  have hX (n : ℕ) : X n ∈ A.algebras (m n • I) := (A.mem_algebras_iff_conj_mem _ _ _).mp hz
  have hXn (n : ℕ) : ‖X n‖ ≤ ‖z‖ := by
    simp only [X]
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  obtain ⟨Y, -, hY⟩ := exists_tendsto_inner_of_norm_le F hXn
  -- `Y` commutes with the algebra of every arc.
  have h₁ (J : ProperArc) (hJ : p ∉ closure (J : Set (OnePoint ℝ))) :
      ∀ b ∈ A.algebras J, Commute b Y := fun b hb ↦ by
    refine commute_of_tendsto_inner hY (hF ((hm _ isClosed_closure.isOpen_compl hJ).mono
      fun n hn ↦ A.locality ?_ b hb _ (hX n)))
    exact (disjoint_compl_right.mono_left subset_closure).mono_right hn
  have h₂ (J : ProperArc) (hJ : p ∉ J) : ∀ b ∈ A.algebras J, Commute b Y := fun b hb ↦ by
    have hb' := (hadd.isInnerContinuous A.toCircleNet_isRotationCovariant J).subset hb
    refine (hb' Y fun c hc ↦ ?_).symm
    obtain ⟨J', hJ', hc⟩ := mem_iUnion₂.mp hc
    exact h₁ J' (fun h ↦ hJ (hJ' h)) c hc
  have h₃ (J : ProperArc) : ∀ b ∈ A.algebras J, Commute b Y := by
    by_cases hJ : p ∈ J
    · intro b hb
      obtain ⟨J₁, J₂, hcut, -⟩ := ProperArc.exists_cut hJ
      refine ((hadd J J₁ J₂ p hJ hcut).subset hb Y fun c hc ↦ ?_).symm
      exact hc.elim (h₂ J₁ (fun h ↦ (hcut.symm.subset (.inl h)).2 rfl) c)
        (h₂ J₂ (fun h ↦ (hcut.symm.subset (.inr h)).2 rfl) c)
    · exact h₂ J hJ
  have hsplit := CircleNet.HasSplitProperty.hasSpatialSplit A.toCircleNet
    A.toCircleNet_isRotationCovariant hadd hhaag hs
  obtain ⟨c, hc⟩ := hsplit.isIrreducible hhaag (a := Y) (mem_centralizer_iff.mpr fun b hb ↦ by
    obtain ⟨J, hb⟩ := mem_iUnion.mp hb
    exact h₃ J b hb)
  obtain rfl : c • (1 : H →L[ℂ] H) = Y := hc
  have hstar (n : ℕ) : star (A.U (m n) : H →L[ℂ] H) A.vacuum = A.vacuum := by
    rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv]
    exact A.vacuum_invariant _
  have hconst (n : ℕ) : inner ℂ A.vacuum (X n A.vacuum) = inner ℂ A.vacuum (z A.vacuum) := by
    simp only [X, mul_apply_eq_comp, hstar]
    rw [← adjoint_inner_left, ← star_eq_adjoint, hstar]
  have hcΩ : c = inner ℂ A.vacuum (z A.vacuum) := by
    have h := tendsto_nhds_unique (hY A.vacuum A.vacuum)
      (tendsto_const_nhds.congr fun n ↦ (hconst n).symm)
    simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, A.vacuum_norm] using h
  have h := hY η ξ
  simp only [smul_apply, one_apply_eq_self, inner_smul_right, hcΩ] at h
  exact h

/-! ### Averages over the group -/

section average

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} [Fintype G]

/-- The member `u` of the group as an operator. -/
private abbrev op (u : G) : H →L[ℂ] H := ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H)

/-- The sum of the conjugates of an operator by the members of the group. -/
private noncomputable abbrev orbitSum (G : Subgroup (unitary (H →L[ℂ] H))) [Fintype G]
    (x : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ u : G, op u * x * star (op u)

omit [Fintype G] in
private theorem star_op_mul (u v : G) : star (op u) * op v = op (u⁻¹ * v) := rfl

omit [Fintype G] in
private theorem star_op_mul_self (u : G) : star (op u) * op u = 1 :=
  Unitary.coe_star_mul_self _

/-- The sum of the conjugates of an operator of an arc algebra is in the arc algebra. -/
private theorem orbitSum_mem (hG : A.IsSymmetryGroup G) {L : ProperArc} {x : H →L[ℂ] H}
    (hx : x ∈ A.algebras L) : orbitSum G x ∈ A.algebras L :=
  sum_mem fun u _ ↦ hG.conj_mem u u.2 L x hx

/-- Let `m` be Möbius maps that preserve the arcs `I₁` and `I₂` and whose implementers conjugate the
operators of `I` to sequences that tend weakly to the vacuum expectation. An operator that commutes
with the fixed points of the two arcs commutes with the weak limit of products of averages. -/
private theorem commute_twisted_sum (hG : A.IsSymmetryGroup G) {I I₁ I₂ : ProperArc} (h₁ : I₁ ≤ I)
    (h₂ : I₂ ≤ I) {m : ℕ → PSL} (hm₁ : ∀ n, m n • I₁ ≤ I₁) (hm₂ : ∀ n, m n • I₂ ≤ I₂)
    (hlim : ∀ z ∈ A.algebras I, ∀ ξ η : H, Tendsto
      (fun n ↦ inner ℂ ξ (((A.U (m n) : H →L[ℂ] H) * z * star (A.U (m n) : H →L[ℂ] H)) η))
      atTop (𝓝 (inner ℂ A.vacuum (z A.vacuum) * inner ℂ ξ η))) {Z : H →L[ℂ] H}
    (hZ₁ : ∀ x ∈ A.algebras I₁, (∀ u ∈ G, Commute x (u : H →L[ℂ] H)) → Commute Z x)
    (hZ₂ : ∀ x ∈ A.algebras I₂, (∀ u ∈ G, Commute x (u : H →L[ℂ] H)) → Commute Z x)
    {a₁ ψ₁ a₂ ψ₂ : H →L[ℂ] H} (ha₁ : a₁ ∈ A.algebras I₁) (hψ₁ : ψ₁ ∈ A.algebras I₁)
    (ha₂ : a₂ ∈ A.algebras I₂) (hψ₂ : ψ₂ ∈ A.algebras I₂) :
    Commute Z (∑ u : G, ∑ v : G, inner ℂ (ψ₁ A.vacuum) (op (u⁻¹ * v) (ψ₂ A.vacuum)) •
      ((op u * a₁ * star (op u)) * (op v * a₂ * star (op v)))) := by
  let U (n : ℕ) : H →L[ℂ] H := A.U (m n)
  let c (n : ℕ) (x : H →L[ℂ] H) : H →L[ℂ] H := U n * x * star (U n)
  have hc₁ (n : ℕ) {x : H →L[ℂ] H} (hx : x ∈ A.algebras I₁) : c n x ∈ A.algebras I₁ :=
    A.algebras.monotone (hm₁ n) ((A.mem_algebras_iff_conj_mem _ _ _).mp hx)
  have hc₂ (n : ℕ) {x : H →L[ℂ] H} (hx : x ∈ A.algebras I₂) : c n x ∈ A.algebras I₂ :=
    A.algebras.monotone (hm₂ n) ((A.mem_algebras_iff_conj_mem _ _ _).mp hx)
  refine commute_of_tendsto_inner (F := atTop)
    (X := fun n ↦ orbitSum G (a₁ * star (c n ψ₁)) * orbitSum G (c n ψ₂ * a₂)) (fun ξ η ↦ ?_)
    (.of_forall fun n ↦ .mul_right ?_ ?_)
  · -- The summand for `u` and `v` has a dilated operator between two fixed operators.
    have hterm (n : ℕ) (u v : G) : op u * (a₁ * star (c n ψ₁)) * star (op u) *
        (op v * (c n ψ₂ * a₂) * star (op v)) =
        (op u * a₁) * c n (star ψ₁ * (op (u⁻¹ * v) * ψ₂ * star (op (u⁻¹ * v)))) *
          (op (u⁻¹ * v) * a₂ * star (op v)) := by
      set w := u⁻¹ * v
      have hw : star (op u) * op v = op w := rfl
      have hU : star (U n) * U n = 1 := Unitary.coe_star_mul_self _
      have hwU : op w * U n = U n * op w := (hG.commute _ w.2 (m n)).eq
      have hwU' : star (U n) * star (op w) = star (op w) * star (U n) := by
        rw [← star_mul, ← star_mul, hwU]
      have hl (x : H →L[ℂ] H) : op w * (U n * x) = U n * (op w * x) := by
        rw [← mul_assoc, hwU, mul_assoc]
      have hr (x : H →L[ℂ] H) :
          star (U n) * (star (op w) * x) = star (op w) * (star (U n) * x) := by
        rw [← mul_assoc, hwU', mul_assoc]
      calc _ = op u * a₁ * U n * star ψ₁ * star (U n) * (star (op u) * op v) * U n * ψ₂ *
            star (U n) * a₂ * star (op v) := by simp only [c, star_mul, star_star, mul_assoc]
        _ = op u * a₁ * U n * star ψ₁ * (star (U n) * U n) * op w * ψ₂ *
            star (U n) * a₂ * star (op v) := by rw [hw]; simp only [mul_assoc, hl]
        _ = op u * a₁ * U n * star ψ₁ * op w * ψ₂ * star (U n) * (star (op w) * op w) * a₂ *
            star (op v) := by rw [hU, star_op_mul_self, mul_one, mul_one]
        _ = _ := by simp only [c, mul_assoc, hr]
    simp only [orbitSum, Finset.sum_mul_sum, sum_apply, inner_sum, hterm]
    refine tendsto_finsetSum _ fun u _ ↦ tendsto_finsetSum _ fun v _ ↦ ?_
    set w := u⁻¹ * v
    have hz : star ψ₁ * (op w * ψ₂ * star (op w)) ∈ A.algebras I :=
      mul_mem (A.algebras.monotone h₁ (star_mem hψ₁))
        (hG.conj_mem _ w.2 I _ (A.algebras.monotone h₂ hψ₂))
    have h := hlim _ hz (adjoint (op u * a₁) η) ((op w * a₂ * star (op v)) ξ)
    simp only [adjoint_inner_left] at h
    have hΩ : star (op w) A.vacuum = A.vacuum := hG.vacuum _ (inv_mem w.2)
    have e₁ : inner ℂ A.vacuum ((star ψ₁ * (op w * ψ₂ * star (op w))) A.vacuum) =
        inner ℂ (ψ₁ A.vacuum) (op w (ψ₂ A.vacuum)) := by
      simp only [mul_apply_eq_comp, hΩ]
      rw [star_eq_adjoint, adjoint_inner_right]
    have e₂ : (op u * a₁ * star (op u)) * (op v * a₂ * star (op v)) =
        (op u * a₁) * (op w * a₂ * star (op v)) := by
      rw [show op w = star (op u) * op v from rfl]
      simp only [mul_assoc]
    rw [smul_apply, inner_smul_right, ← e₁, e₂]
    exact h
  · refine hZ₁ _ (orbitSum_mem hG (mul_mem ha₁ (star_mem (hc₁ n hψ₁)))) fun u hu ↦ ?_
    exact commute_sum_conj _ ⟨u, hu⟩
  · refine hZ₂ _ (orbitSum_mem hG (mul_mem (hc₂ n hψ₂) ha₂)) fun u hu ↦ ?_
    exact commute_sum_conj _ ⟨u, hu⟩

omit [Fintype G] in
/-- If the members of the group are linearly independent and the vacuum is cyclic for two arcs, the
matrix elements of the group between vectors of the two arcs span all functions on the group. -/
private theorem span_matrixElements [Finite G]
    (hind : LinearIndependent ℂ fun u : G ↦ op u) (hcyc : A.toCircleNet.HasCyclicSeparatingVacuum)
    (I₁ I₂ : ProperArc) :
    Submodule.span ℂ {f : G → ℂ | ∃ ψ₁ ∈ A.algebras I₁, ∃ ψ₂ ∈ A.algebras I₂,
      f = fun w ↦ inner ℂ (ψ₁ A.vacuum) (op w (ψ₂ A.vacuum))} = ⊤ := by
  classical
  have := Fintype.ofFinite G
  by_contra hne
  obtain ⟨d, hd, hd₀⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
  have hdf (f : G → ℂ) : d f = ∑ w, f w * d (Pi.single w 1) := by
    conv_lhs => rw [← Finset.univ_sum_single f, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← smul_eq_mul, ← _root_.map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hdense (L : ProperArc) : Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) ''
    (A.algebras L : Set (H →L[ℂ] H))) := (hcyc L).1
  have hD : ∑ w, d (Pi.single w 1) • op w = 0 := by
    refine coeFn_injective (Continuous.ext_on (hdense I₂) (map_continuous _) continuous_zero ?_)
    rintro _ ⟨ψ₂, hψ₂, rfl⟩
    refine ext_inner_left ℂ fun ξ ↦ congrFun (Continuous.ext_on (hdense I₁)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) ?_) ξ
    rintro _ ⟨ψ₁, hψ₁, rfl⟩
    have h : d (fun w ↦ inner ℂ (ψ₁ A.vacuum) (op w (ψ₂ A.vacuum))) = 0 :=
      (Submodule.mem_bot ℂ).mp (hd₀ ▸ Submodule.mem_map_of_mem
        (Submodule.subset_span ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩))
    rw [hdf] at h
    simpa [sum_apply, inner_sum, inner_smul_right, mul_comm] using h
  refine hd (LinearMap.ext fun f ↦ ?_)
  rw [hdf]
  simp [Fintype.linearIndependent_iff.mp hind _ hD]

end average

/-! ### Strong additivity -/

/-- Let the point `p` cut the arc `I` into `I₁` and `I₂`. An operator that commutes with the fixed
points of the group in the algebras of `I₁` and `I₂` commutes with those in the algebra of `I`. -/
private theorem LocalMobiusNet.IsSymmetryGroup.commute_of_cut {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} [Finite G]
    (hG : A.IsSymmetryGroup G) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty)
    {I I₁ I₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I)
    (hI : (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂) {Z : H →L[ℂ] H}
    (hZ₁ : ∀ x ∈ A.algebras I₁, (∀ u ∈ G, Commute x (u : H →L[ℂ] H)) → Commute Z x)
    (hZ₂ : ∀ x ∈ A.algebras I₂, (∀ u ∈ G, Commute x (u : H →L[ℂ] H)) → Commute Z x)
    {x : H →L[ℂ] H} (hx : x ∈ A.algebras I) (hxG : ∀ u ∈ G, Commute x (u : H →L[ℂ] H)) :
    Commute Z x := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨m, hm₁, hm₂, hlim⟩ := LocalMobiusNet.exists_mobius_shrink hhaag hadd hs hp hI
  have hle : (I₁ : Set (OnePoint ℝ)) ∪ I₂ ⊆ I := hI.symm.subset.trans sdiff_subset
  have hmul (a₁ : H →L[ℂ] H) (ha₁ : a₁ ∈ A.algebras I₁) (a₂ : H →L[ℂ] H)
      (ha₂ : a₂ ∈ A.algebras I₂) : Commute Z (orbitSum G (a₁ * a₂)) := by
    -- The coefficient can be any function on the group.
    have hf (f : G → ℂ) : Commute Z (∑ u : G, ∑ v : G, f (u⁻¹ * v) •
        ((op u * a₁ * star (op u)) * (op v * a₂ * star (op v)))) := by
      have hmem : f ∈ (⊤ : Submodule ℂ (G → ℂ)) := Submodule.mem_top
      rw [← span_matrixElements (hG.linearIndependent hs) A.hasCyclicSeparatingVacuum I₁ I₂] at hmem
      induction hmem using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩ := hf
        exact commute_twisted_sum hG (subset_union_left.trans hle) (subset_union_right.trans hle)
          hm₁ hm₂ hlim hZ₁ hZ₂ ha₁ hψ₁ ha₂ hψ₂
      | zero => simp
      | add f g _ _ hf hg =>
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        exact hf.add_right hg
      | smul c f _ hf =>
        simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]
        exact hf.smul_right c
    convert hf (Pi.single 1 1) using 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single u (fun v _ hv ↦ ?_) (by simp)]
    · rw [inv_mul_cancel, Pi.single_eq_same, one_smul]
      calc op u * (a₁ * a₂) * star (op u) = op u * a₁ * 1 * a₂ * star (op u) := by
            simp only [mul_assoc, one_mul]
        _ = _ := by rw [← star_op_mul_self u]; simp only [mul_assoc]
    · rw [Pi.single_eq_of_ne (fun h ↦ hv (inv_mul_eq_one.mp h).symm), zero_smul]
  have h := commute_sum_conj_of_forall_mul (G := G)
    (A.locality (ProperArc.disjoint_of_cut hp hI)) hmul ((hadd I I₁ I₂ p hp hI).subset hx)
  rw [sum_conj_of_commute hxG, ← Nat.cast_smul_eq_nsmul ℂ] at h
  simpa using h.smul_right (Fintype.card G : ℂ)⁻¹

/-- An operator that commutes with the group restricts to the invariant vectors. -/
private theorem exists_restrict {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) {b : H →L[ℂ] H}
    (hb : ∀ u ∈ G, Commute b (u : H →L[ℂ] H)) : ∃ T : K →L[ℂ] K, ∀ ξ, j (T ξ) = b (j ξ) := by
  refine j.exists_restrict_of_mem_range fun ξ ↦ ?_
  have hξ : j ξ ∈ {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ} := hj ▸ mem_range_self ξ
  rw [hj]
  intro u hu
  have h := DFunLike.congr_fun (hb u hu).eq (j ξ)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hξ u hu] at h
  exact h.symm

/-- **The net of fixed points is strongly additive.** `module: fixed-point-additive.main` -/
theorem IsFixedPointNet.isStronglyAdditive {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty) :
    B.toCircleNet.IsStronglyAdditive := by
  intro I I₁ I₂ p hp hI
  have hle : (I₁ : Set (OnePoint ℝ)) ∪ I₂ ⊆ I := hI.symm.subset.trans sdiff_subset
  refine Subset.antisymm (fun T hT Y hY ↦ ?_) ?_
  · obtain ⟨x, hx, hxG, hxT⟩ := (h.mem_algebras I T).mp hT
    -- Extend `Y` by zero to an operator that commutes with the fixed points of the two arcs.
    let Z : H →L[ℂ] H := j.toContinuousLinearMap ∘L Y ∘L adjoint j.toContinuousLinearMap
    have hZ {L : ProperArc} (hL : (B.algebras L : Set (K →L[ℂ] K)) ⊆
        (B.algebras I₁ : Set (K →L[ℂ] K)) ∪ B.algebras I₂) (b : H →L[ℂ] H)
        (hb : b ∈ A.algebras L) (hbG : ∀ u ∈ G, Commute b (u : H →L[ℂ] H)) : Commute Z b := by
      have hbG' : ∀ u ∈ G, Commute (star b) (u : H →L[ℂ] H) := fun u hu ↦ by
        have h' := (hbG u⁻¹ (inv_mem hu)).star_star
        rwa [← Unitary.star_eq_inv, Unitary.coe_star, star_star] at h'
      obtain ⟨T₁, hT₁⟩ := exists_restrict h.range hbG
      obtain ⟨T₂, hT₂⟩ := exists_restrict h.range hbG'
      exact (LinearIsometry.commute_comp_comp_adjoint_of_restrict hT₁ hT₂
        (hY T₁ (hL ((h.mem_algebras L T₁).mpr ⟨b, hb, hbG, hT₁⟩)))).symm
    have hZx := hG.commute_of_cut hhaag hadd hs hp hI (hZ subset_union_left)
      (hZ subset_union_right) hx hxG
    refine ContinuousLinearMap.ext fun ξ ↦ j.injective ?_
    have hξ := DFunLike.congr_fun hZx.eq (j ξ)
    simp only [Z, mul_apply_eq_comp, comp_apply, LinearIsometry.coe_toContinuousLinearMap, ← hxT,
      j.adjoint_toContinuousLinearMap_apply] at hξ
    exact hξ
  · change _ ⊆ (B.algebras I : Set (K →L[ℂ] K))
    rw [← (B.algebras I).centralizer_centralizer]
    exact centralizer_subset (centralizer_subset (union_subset
      (B.algebras.monotone (subset_union_left.trans hle))
      (B.algebras.monotone (subset_union_right.trans hle))))

end CftAnyons
