/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocallyNormalFamily
public import CftAnyons.Defs.ShortArc
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.ArcLifts
import CftAnyons.Results.Nets.NormalExtension
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Topology.Algebra.Group.Basic

/-! # Commutation and covariance of a locally normal family

In a strongly additive net the maps of a locally normal family on all proper arcs commute on
disjoint arcs, and the image of a local implementer conjugates the family as the implementer
conjugates the net. The step of conjugation by one local implementer is stated for any set of
arcs, because the extension from short arcs uses it before the family on all arcs exists. -/

@[expose] public section

open Set

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}

/-! ### Rules for implementers -/

section implementers
variable {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}

/-- Conjugation by a local implementer takes the algebra of an arc into that of its image.
`module: short-arc-extension.extension` -/
theorem LocalImplementers.conj_mem (hU : LocalImplementers A circleDiffeoGroup U)
    (g : circleDiffeoGroup) {I : ProperArc} {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) :
    (U g : H →L[ℂ] H) * a * star (U g : H →L[ℂ] H) ∈ A.algebras (I.map g.val) := by
  rw [← SetLike.mem_coe, ← hU.covariant g I]
  exact mem_image_of_mem _ ha

/-- The phase of a product of local implementers cancels in the conjugation.
`module: short-arc-extension.extension` -/
theorem LocalImplementers.conj_mul (hU : LocalImplementers A circleDiffeoGroup U)
    (g h : circleDiffeoGroup) (a : H →L[ℂ] H) :
    (U g : H →L[ℂ] H) * ((U h : H →L[ℂ] H) * a * star (U h : H →L[ℂ] H)) *
        star (U g : H →L[ℂ] H) =
      (U (g * h) : H →L[ℂ] H) * a * star (U (g * h) : H →L[ℂ] H) := by
  obtain ⟨z, hz, hzU⟩ := hU.projective_mul g h
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  calc _ = ((U g : H →L[ℂ] H) * U h) * a * star ((U g : H →L[ℂ] H) * U h) := by
        simp only [star_mul, mul_assoc]
    _ = _ := by
        rw [hzU, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hzz, one_smul]

/-- The implementer of the neutral element conjugates trivially.
`module: short-arc-extension.extension` -/
theorem LocalImplementers.conj_one (hU : LocalImplementers A circleDiffeoGroup U)
    (a : H →L[ℂ] H) : (U 1 : H →L[ℂ] H) * a * star (U 1 : H →L[ℂ] H) = a := by
  have h := hU.conj_mul 1 1 a
  rw [mul_one] at h
  exact (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (U 1)).injective h

/-- The image of an arc under a product. `module: short-arc-extension.extension` -/
theorem ProperArc.map_map_circleDiffeo (g h : circleDiffeoGroup) (I : ProperArc) :
    (I.map h.val).map g.val = I.map (g * h).val :=
  ProperArc.ext (by simp only [ProperArc.coe_map, image_image]; rfl)

/-- The neutral diffeomorphism does not change an arc. `module: short-arc-extension.extension` -/
theorem ProperArc.map_one_circleDiffeo (I : ProperArc) : I.map (1 : circleDiffeoGroup).val = I :=
  ProperArc.ext (by rw [ProperArc.coe_map]; exact image_id _)

end implementers

/-- Removing one point from an arc leaves two disjoint arcs.
`module: short-arc-extension.commute` -/
theorem ProperArc.exists_cut (I : ProperArc) {p : OnePoint ℝ} (hp : p ∈ I) :
    ∃ I₁ I₂ : ProperArc, (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂ ∧
      Disjoint (I₁ : Set (OnePoint ℝ)) I₂ := by
  obtain ⟨a, b, hab, hb, rfl⟩ := I.exists_eq_ofTurnIoo
  obtain ⟨t, ht, rfl⟩ := hp
  exact ⟨_, _, ProperArc.ofTurnIoo_sdiff_singleton hab hb ht.1 ht.2,
    ProperArc.disjoint_ofTurnIoo _ _ _ _ le_rfl hb.le⟩

/-- Disjoint arcs lie in the complements of each other. `module: short-arc-extension.commute` -/
theorem ProperArc.le_compl_of_disjoint {I J : ProperArc}
    (h : Disjoint (I : Set (OnePoint ℝ)) J) : I ≤ J.compl := by
  change (I : Set (OnePoint ℝ)) ⊆ J.compl
  rw [ProperArc.coe_compl]
  exact interior_maximal h.subset_compl_right I.isOpen

namespace CircleNet

/-! ### Rules for one locally normal representation -/

/-- A locally normal representation takes unitaries of the algebra to unitaries.
`module: short-arc-extension.covariant` -/
theorem IsLocallyNormalRep.map_mem_unitary {I : ProperArc} {π : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (h : A.IsLocallyNormalRep {I} π) {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (huI : u ∈ A.algebras I) : π u ∈ unitary (K →L[ℂ] K) := by
  rw [Unitary.mem_iff, ← h.map_star I rfl u huI, ← h.map_mul I rfl _ (star_mem huI) _ huI,
    ← h.map_mul I rfl _ huI _ (star_mem huI), Unitary.star_mul_self_of_mem hu,
    Unitary.mul_star_self_of_mem hu]
  exact ⟨h.map_one, h.map_one⟩

/-- A unitary that conjugates one local algebra into another carries locally normal
representations back. `module: short-arc-extension.covariant` -/
theorem IsLocallyNormalRep.comp_conj {I J : ProperArc} {π : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (h : A.IsLocallyNormalRep {J} π) (u : unitary (H →L[ℂ] H))
    (hu : ∀ a ∈ A.algebras I, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ A.algebras J) :
    A.IsLocallyNormalRep {I} (fun a ↦ π ((u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H))) := by
  have c := (isLocallyNormalRep_id A {I}).conj u
  refine ⟨(congrArg π c.map_one).trans h.map_one, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
  · exact fun a ha b hb ↦ (congrArg π (c.map_add _ rfl a ha b hb)).trans
      (h.map_add J rfl _ (hu a ha) _ (hu b hb))
  · exact fun z a ha ↦ (congrArg π (c.map_smul _ rfl z a ha)).trans (h.map_smul J rfl z _ (hu a ha))
  · exact fun a ha b hb ↦ (congrArg π (c.map_mul _ rfl a ha b hb)).trans
      (h.map_mul J rfl _ (hu a ha) _ (hu b hb))
  · exact fun a ha ↦ (congrArg π (c.map_star _ rfl a ha)).trans (h.map_star J rfl _ (hu a ha))
  · exact (h.normal J rfl).comp (c.normal _ rfl) fun r ↦ ⟨r, fun X hX hr ↦
      ⟨hu X hX, (c.norm_apply_le rfl hX).trans hr⟩⟩

/-- An operator that commutes with the image of a generating set commutes with the image of the
whole algebra. `module: short-arc-extension.commute` -/
theorem IsLocallyNormalRep.commute_of_generating {I : ProperArc}
    {π : (H →L[ℂ] H) → (K →L[ℂ] K)} (h : A.IsLocallyNormalRep {I} π) {G : Set (H →L[ℂ] H)}
    (hG : G ⊆ A.algebras I) (hstar : ∀ a ∈ G, star a ∈ G)
    (hgen : Set.centralizer (Set.centralizer G) = (A.algebras I : Set (H →L[ℂ] H)))
    {T : K →L[ℂ] K} (hT : ∀ a ∈ G, Commute (π a) T) :
    ∀ a ∈ A.algebras I, Commute (π a) T := by
  -- The commutant of the image of `G` is spanned by its unitaries.
  let N := StarSubalgebra.centralizer ℂ (π '' G)
  have hN : IsClosed (N : Set (K →L[ℂ] K)) := by
    rw [StarSubalgebra.coe_centralizer]
    exact Set.isClosed_centralizer _
  let _ : CStarAlgebra N := StarSubalgebra.cstarAlgebra N (h_closed := hN)
  have hTN : T ∈ N := by
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [← h.map_star I rfl a (hG ha)]
    exact ⟨(hT a ha).eq, (hT _ (hstar a ha)).eq⟩
  intro a ha
  have hunit (V : N) (hV : V ∈ unitary N) : Commute (π a) (V : K →L[ℂ] K) := by
    let V' : unitary (K →L[ℂ] K) :=
      ⟨V, congrArg Subtype.val hV.1, congrArg Subtype.val hV.2⟩
    have hc := h.conj V'
    have key := eqOn_of_eqOn_generating (A.algebras I) _ π (hc.normal I rfl) (h.normal I rfl)
      (hc.map_add I rfl) (h.map_add I rfl) (hc.map_smul I rfl) (h.map_smul I rfl)
      (hc.map_mul I rfl) (h.map_mul I rfl) (hc.map_star I rfl) (h.map_star I rfl)
      (hc.map_one.trans h.map_one.symm) G hG hgen fun b hb ↦ by
        have hb' : π b * V = V * π b :=
          ((StarSubalgebra.mem_centralizer_iff ℂ).1 V.2 _ (mem_image_of_mem π hb)).1
        change (V : K →L[ℂ] K) * π b * star (V : K →L[ℂ] K) = π b
        rw [← hb', mul_assoc]
        exact (congrArg (π b * ·) (Unitary.coe_mul_star_self V')).trans (mul_one _)
    have ha' : (V : K →L[ℂ] K) * π a * star (V : K →L[ℂ] K) = π a := key ha
    calc π a * V = (V : K →L[ℂ] K) * π a * star (V : K →L[ℂ] K) * V := by rw [ha']
      _ = V * π a := by
        rw [mul_assoc]
        exact (congrArg (V * π a * ·) (Unitary.coe_star_mul_self V')).trans (mul_one _)
  have hspan : (⟨T, hTN⟩ : N) ∈ Submodule.span ℂ (unitary N : Set N) := by
    rw [CStarAlgebra.span_unitary]
    trivial
  refine Submodule.span_induction (p := fun (V : N) _ ↦ Commute (π a) (V : K →L[ℂ] K))
    (fun V hV ↦ hunit V hV) (Commute.zero_right _) (fun _ _ _ _ hx hy ↦ hx.add_right hy)
    (fun z _ _ hx ↦ hx.smul_right z) hspan

/-! ### Conjugation by one local implementer -/

/-- Let `J` contain the closed support of `c`. If the arc `I` is disjoint from `J` or lies with `J`
in one arc of the family, the image of `U c` conjugates the map of `I` into the map of `c I`.
`module: short-arc-extension.covariant` -/
theorem IsLocallyNormalFamily.conj_implementer {S : Set ProperArc}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (h : A.IsLocallyNormalFamily S π)
    (hloc : ∀ I ∈ S, ∀ J ∈ S, Disjoint (I : Set (OnePoint ℝ)) J →
      ∀ a ∈ A.algebras I, ∀ b ∈ A.algebras J, Commute (π I a) (π J b))
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    {c : circleDiffeoGroup} {I J : ProperArc} (hI : I ∈ S) (hJ : J ∈ S) (hcI : I.map c.val ∈ S)
    (hc : closure {p | c.val p ≠ p} ⊆ (J : Set (OnePoint ℝ)))
    (hIJ : Disjoint (I : Set (OnePoint ℝ)) J ∨ ∃ L ∈ S, I ≤ L ∧ J ≤ L) :
    ∀ a ∈ A.algebras I, π J (U c) * π I a * star (π J (U c)) =
      π (I.map c.val) ((U c : H →L[ℂ] H) * a * star (U c : H →L[ℂ] H)) := by
  intro a ha
  have hUJ := hU.local_mem c J hc
  have hfix : ∀ p, p ∉ (J : Set (OnePoint ℝ)) → c.val p = p := fun p hp ↦ by
    by_contra hne
    exact hp (hc (subset_closure hne))
  rcases hIJ with hd | ⟨L, hL, hIL, hJL⟩
  · -- `c` fixes `I`, and both conjugations are trivial.
    have hcI' : I.map c.val = I := ProperArc.ext <| by
      rw [ProperArc.coe_map]
      exact (image_congr fun p hp ↦ hfix p (disjoint_left.1 hd hp)).trans (image_id _)
    rw [hcI', ← (A.locality hd a ha _ hUJ).eq, ← (hloc I hI J hJ hd a ha _ hUJ).eq, mul_assoc,
      mul_assoc, Unitary.mul_star_self_of_mem (U c).2, mul_one,
      Unitary.mul_star_self_of_mem ((h.rep J hJ).map_mem_unitary (U c).2 hUJ), mul_one]
  · -- All three arcs lie in `L`, and the map of `L` is multiplicative.
    have hcL : I.map c.val ≤ L := by
      change (I.map c.val : Set (OnePoint ℝ)) ⊆ L
      rw [ProperArc.coe_map]
      rintro _ ⟨p, hp, rfl⟩
      by_contra hpL
      have : c.val p = p := c.val.injective (hfix _ fun hJ' ↦ hpL (hJL hJ'))
      rw [this] at hpL
      exact hpL (hIL hp)
    have hUL := A.algebras.monotone hJL hUJ
    have haL := A.algebras.monotone hIL ha
    have r := h.rep L hL
    rw [h.compatible J hJ L hL hJL _ hUJ, h.compatible I hI L hL hIL a ha,
      h.compatible _ hcI L hL hcL _ (hU.conj_mem c ha),
      r.map_mul L rfl _ (mul_mem hUL haL) _ (star_mem hUL), r.map_mul L rfl _ hUL _ haL,
      r.map_star L rfl _ hUL]

/-- In a strongly additive net the values of a locally normal family on disjoint arcs commute, also
when the two arcs are complementary. `module: short-arc-extension.commute` -/
theorem IsLocallyNormalFamily.commute (hA : A.IsStronglyAdditive)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (h : A.IsLocallyNormalFamily univ π)
    {I J : ProperArc} (hd : Disjoint (I : Set (OnePoint ℝ)) J) :
    ∀ a ∈ A.algebras I, ∀ b ∈ A.algebras J, Commute (π I a) (π J b) := by
  -- Two arcs in a common arc `L`: the map of `L` is multiplicative.
  have common {I' L : ProperArc} (hI' : I' ≤ L) (hJ : J ≤ L)
      (hd' : Disjoint (I' : Set (OnePoint ℝ)) J) (a : H →L[ℂ] H) (ha : a ∈ A.algebras I')
      (b : H →L[ℂ] H) (hb : b ∈ A.algebras J) : Commute (π I' a) (π J b) := by
    have r := h.rep L (mem_univ _)
    have haL := A.algebras.monotone hI' ha
    have hbL := A.algebras.monotone hJ hb
    rw [h.compatible I' (mem_univ _) L (mem_univ _) hI' a ha,
      h.compatible J (mem_univ _) L (mem_univ _) hJ b hb]
    change _ * _ = _ * _
    rw [← r.map_mul L rfl _ haL _ hbL, ← r.map_mul L rfl _ hbL _ haL, (A.locality hd' a ha b hb).eq]
  -- Cut `I` at a point into `I₁` and `I₂`.
  obtain ⟨p, hp⟩ := I.isConnected.nonempty
  obtain ⟨I₁, I₂, hcut, h₁₂⟩ := I.exists_cut hp
  have h₁ : I₁ ≤ I := subset_union_left.trans (hcut.symm.subset.trans sdiff_subset)
  have h₂ : I₂ ≤ I := subset_union_right.trans (hcut.symm.subset.trans sdiff_subset)
  intro a ha b hb
  refine (h.rep I (mem_univ _)).commute_of_generating
    (union_subset (A.algebras.monotone h₁) (A.algebras.monotone h₂))
    (fun a ha ↦ ha.imp star_mem star_mem) (hA I I₁ I₂ p hp hcut).symm ?_ a ha
  rintro a (ha | ha)
  · rw [← h.compatible I₁ (mem_univ _) I (mem_univ _) h₁ a ha]
    exact common (ProperArc.le_compl_of_disjoint h₁₂)
      (ProperArc.le_compl_of_disjoint (hd.symm.mono_right h₂)) (hd.mono_left h₁) a ha b hb
  · rw [← h.compatible I₂ (mem_univ _) I (mem_univ _) h₂ a ha]
    exact common (ProperArc.le_compl_of_disjoint h₁₂.symm)
      (ProperArc.le_compl_of_disjoint (hd.symm.mono_right h₁)) (hd.mono_left h₂) a ha b hb

/-- If the closed support of `g` lies in the arc `J`, the image of `U g` conjugates the map of
every proper arc `I` into the map of `g I`. `module: short-arc-extension.covariant` -/
theorem IsLocallyNormalFamily.covariant (hA : A.IsStronglyAdditive)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (h : A.IsLocallyNormalFamily univ π)
    (g : circleDiffeoGroup) (J : ProperArc)
    (hg : closure {p | g.val p ≠ p} ⊆ (J : Set (OnePoint ℝ))) (I : ProperArc) :
    ∀ a ∈ A.algebras I, π J (U g) * π I a * star (π J (U g)) =
      π (I.map g.val) ((U g : H →L[ℂ] H) * a * star (U g : H →L[ℂ] H)) := by
  have hV := (h.rep J (mem_univ _)).map_mem_unitary (U g).2 (hU.local_mem g J hg)
  obtain ⟨c, d, hcd, hd, rfl⟩ := J.exists_eq_ofTurnIoo
  -- An arc that misses the two ends of `J` lies in `J` or is disjoint from it.
  refine hA.eqOn_of_finite I (F := {circleTurnPoint c, circleTurnPoint d}) (by simp)
    ((h.rep I (mem_univ _)).conj ⟨_, hV⟩)
    ((h.rep (I.map g.val) (mem_univ _)).comp_conj (U g) fun a ↦ hU.conj_mem g)
    fun I' hI' hF a ha ↦ ?_
  have hc : circleTurnPoint c ∉ I' := fun hm ↦ disjoint_left.1 hF hm (by simp)
  have hd' : circleTurnPoint d ∉ I' := fun hm ↦ disjoint_left.1 hF hm (by simp)
  have hstep := h.conj_implementer (fun I _ J _ hd ↦ h.commute hA hd) hU (mem_univ I')
    (mem_univ _) (mem_univ _) hg (by
      by_cases hdis : Disjoint (I' : Set (OnePoint ℝ)) (ProperArc.ofTurnIoo c d hcd hd)
      · exact Or.inl hdis
      · obtain ⟨_, hp, t, ht, rfl⟩ := not_disjoint_iff.1 hdis
        exact Or.inr ⟨_, mem_univ _, ProperArc.le_ofTurnIoo_of_mem hcd hd hc hd' ht hp, le_rfl⟩)
    a ha
  rw [← h.compatible I' (mem_univ _) I (mem_univ _) hI' a ha, hstep]
  exact h.compatible _ (mem_univ _) _ (mem_univ _) (image_mono hI') _ (hU.conj_mem g ha)

private theorem star_conj_conj {E : Type*} [Monoid E] [StarMul E] {u : E} (hu : u ∈ unitary E)
    (x : E) : star u * (u * x * star u) * u = x := by
  rw [mul_assoc u, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul, mul_assoc,
    Unitary.star_mul_self_of_mem hu, mul_one]

/-- The covariance of a locally normal family for the inverse of a diffeomorphism, written with
the adjoint of its implementer. `module: short-arc-extension.covariant_symm` -/
theorem IsLocallyNormalFamily.covariant_symm (hA : A.IsStronglyAdditive)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (h : A.IsLocallyNormalFamily univ π)
    (g : circleDiffeoGroup) (J : ProperArc)
    (hg : closure {p | g.val p ≠ p} ⊆ (J : Set (OnePoint ℝ))) (I : ProperArc) :
    ∀ a ∈ A.algebras I, star (π J (U g)) * π I a * π J (U g) =
      π (I.map g⁻¹.val) (star (U g : H →L[ℂ] H) * a * (U g : H →L[ℂ] H)) := by
  intro a ha
  have hV := (h.rep J (mem_univ _)).map_mem_unitary (U g).2 (hU.local_mem g J hg)
  have hmap : (I.map g⁻¹.val).map g.val = I := by
    rw [ProperArc.map_map_circleDiffeo, mul_inv_cancel, ProperArc.map_one_circleDiffeo]
  -- By (D1) `a` is the conjugate of a member `b` of the algebra of the arc `g⁻¹ I`.
  obtain ⟨b, hb, rfl⟩ : a ∈ (fun b : H →L[ℂ] H ↦ (U g : H →L[ℂ] H) * b *
      star (U g : H →L[ℂ] H)) '' (A.algebras (I.map g⁻¹.val) : Set (H →L[ℂ] H)) := by
    rw [hU.covariant g, hmap]
    exact ha
  have hcov := h.covariant hA hU g J hg (I.map g⁻¹.val) b hb
  rw [hmap] at hcov
  dsimp only
  rw [← hcov, star_conj_conj hV, star_conj_conj (U g).2]

end CircleNet
end CftAnyons
