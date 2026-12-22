/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Defs.ShortArc
import CftAnyons.Results.Nets.ArcLifts

/-!
# Two properties of a net on the circle that follow from the others

Inner continuity follows from strong additivity and rotation covariance, and irreducibility from the
spatial split and Haag duality. So neither is a hypothesis of the uniform inverse theorem.
-/

@[expose] public section

open Set Filter OnePoint Topology

namespace CftAnyons

open scoped HilbertTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If the conjugates of `a` by the rotations `R x` lie in a commutant for small `x`, on one side of
`0` or on both, then so does `a`. -/
private theorem mem_of_eventually_conj {R : ℝ → unitary (H →L[ℂ] H)} {A : CircleNet H}
    (hR : A.IsRotationCovariant R) {S : Set (H →L[ℂ] H)} {a : H →L[ℂ] H} {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 0)
    (h : ∀ᶠ x in l, (R x : H →L[ℂ] H) * a * star (R x : H →L[ℂ] H) ∈ S.centralizer) :
    a ∈ S.centralizer := by
  have hinv (x : ℝ) : star (R x : H →L[ℂ] H) = R (-x) := by
    have h1 : R x * R (-x) = 1 := by rw [← hR.map_add, add_neg_cancel, hR.map_zero]
    rw [← Unitary.coe_star, Unitary.star_eq_inv, eq_comm, eq_inv_of_mul_eq_one_right h1]
  have hlim (ξ : H) : Tendsto (fun x ↦ ((R x : H →L[ℂ] H) * a * star (R x : H →L[ℂ] H)) ξ) l
      (𝓝 (a ξ)) := by
    have h0 (η : H) : Tendsto (fun x ↦ (R x : H →L[ℂ] H) η) (𝓝 0) (𝓝 η) := by
      simpa [hR.map_zero] using (hR.continuous η).tendsto 0
    have h1 : Tendsto (fun x ↦ a ((R (-x) : H →L[ℂ] H) ξ) - a ξ) (𝓝 0) (𝓝 0) := by
      have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝 0) (𝓝 0) := by simpa using tendsto_neg (0 : ℝ)
      have := (h0 ξ).comp hneg
      simpa using ((a.continuous.tendsto ξ).comp this).sub_const (a ξ)
    have h2 : Tendsto (fun x ↦ (R x : H →L[ℂ] H) (a ((R (-x) : H →L[ℂ] H) ξ) - a ξ)) (𝓝 0)
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
      refine h1.congr fun x ↦ ?_
      exact (ContinuousLinearMap.norm_map_of_mem_unitary (R x).2 _).symm
    have h3 := (h2.add (h0 (a ξ))).mono_left hl
    simp only [zero_add] at h3
    refine h3.congr fun x ↦ ?_
    rw [hinv]
    simp
  rw [Set.mem_centralizer_iff]
  intro Z hZ
  ext ξ
  have e1 := (Z.continuous.tendsto _).comp (hlim ξ)
  refine tendsto_nhds_unique e1 ((hlim (Z ξ)).congr' ?_)
  filter_upwards [h] with x hx
  exact (congrArg (fun T : H →L[ℂ] H ↦ T ξ) (Set.mem_centralizer_iff.mp hx Z hZ)).symm

/-- A strongly additive and rotation covariant net is inner continuous. Cut the arc at an interior
point and turn each part away from its outer end point; the conjugates by the rotations converge
strongly. `module: circle-net-consequences.inner` -/
theorem CircleNet.IsStronglyAdditive.isInnerContinuous {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)}
    (hA : A.IsStronglyAdditive) (hR : A.IsRotationCovariant Rot) : A.IsInnerContinuous := by
  intro I
  have hbi (K : ProperArc) : Set.centralizer (Set.centralizer (A.algebras K : Set (H →L[ℂ] H))) =
      A.algebras K := (A.algebras K).centralizer_centralizer
  set U : Set (H →L[ℂ] H) :=
    ⋃ (J : ProperArc) (_ : J.CompactlyInside I), (A.algebras J : Set (H →L[ℂ] H)) with hU
  have hsub {J : ProperArc} (hJ : J.CompactlyInside I) :
      (A.algebras J : Set (H →L[ℂ] H)) ⊆ U.centralizer.centralizer :=
    fun T hT ↦ Set.subset_centralizer_centralizer (mem_iUnion₂.mpr ⟨J, hJ, hT⟩)
  apply Subset.antisymm
  · obtain ⟨a, b, hab, hb, rfl⟩ := I.exists_eq_ofTurnIoo
    have hac : a < (a + b) / 2 := by linarith
    have hcb : (a + b) / 2 < b := by linarith
    have hs := ProperArc.ofTurnIoo_sdiff_singleton hab hb hac hcb
    have hp : circleTurnPoint ((a + b) / 2) ∈ ProperArc.ofTurnIoo a b hab hb := by
      rw [← SetLike.mem_coe, ProperArc.coe_ofTurnIoo]
      exact mem_image_of_mem _ ⟨hac, hcb⟩
    rw [hA _ _ _ _ hp hs, ← Set.centralizer_centralizer_centralizer U.centralizer]
    refine Set.centralizer_subset (Set.centralizer_subset (union_subset ?_ ?_))
    · intro T hT
      refine mem_of_eventually_conj (l := 𝓝[>] 0) hR nhdsWithin_le_nhds ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (b - a) / 2 by linarith)] with x hx
      refine hsub (J := mobiusRot (2 * Real.pi * x) • ProperArc.ofTurnIoo a ((a + b) / 2) hac
        (by linarith)) ?_ ?_
      · rw [ProperArc.mobiusRot_smul_ofTurnIoo, ProperArc.CompactlyInside,
          ProperArc.closure_ofTurnIoo, ProperArc.coe_ofTurnIoo]
        exact image_mono fun y hy ↦ ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩
      · rw [← hR.covariant]
        exact mem_image_of_mem _ hT
    · intro T hT
      refine mem_of_eventually_conj (l := 𝓝[<] 0) hR nhdsWithin_le_nhds ?_
      filter_upwards [Ioo_mem_nhdsLT (show -((b - a) / 2) < (0 : ℝ) by linarith)] with x hx
      refine hsub (J := mobiusRot (2 * Real.pi * x) • ProperArc.ofTurnIoo ((a + b) / 2) b hcb
        (by linarith)) ?_ ?_
      · rw [ProperArc.mobiusRot_smul_ofTurnIoo, ProperArc.CompactlyInside,
          ProperArc.closure_ofTurnIoo, ProperArc.coe_ofTurnIoo]
        exact image_mono fun y hy ↦ ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩
      · rw [← hR.covariant]
        exact mem_image_of_mem _ hT
  · rw [← hbi I]
    refine Set.centralizer_subset (Set.centralizer_subset (iUnion₂_subset fun J hJ ↦ ?_))
    exact A.algebras.monotone (show J ≤ I from subset_closure.trans hJ)

/-- A Haag dual and spatially split net is irreducible. An operator that commutes with all local
algebras lies in each of them by duality, and the split identity of two arcs makes it a scalar.
`module: circle-net-consequences.irreducible` -/
theorem CircleNet.HasSpatialSplit.isIrreducible {A : CircleNet H}
    (hs : A.HasSpatialSplit) (hA : A.IsHaagDual) : A.IsIrreducible := by
  intro Z hZ
  have hmem (I : ProperArc) : Z ∈ A.algebras I := by
    have h := hA I.compl
    rw [ProperArc.compl_compl] at h
    rw [h, VonNeumannAlgebra.mem_commutant_iff]
    exact fun g hg ↦ Set.mem_centralizer_iff.mp hZ g (mem_iUnion.mpr ⟨_, hg⟩)
  let I₁ := ProperArc.ofIoo 0 1 one_pos
  let I₂ := ProperArc.ofIoo 2 3 (by norm_num)
  have hc {a b : ℝ} (h : a < b) :
      closure (ProperArc.ofIoo a b h : Set (OnePoint ℝ)) ⊆ ((↑) : ℝ → OnePoint ℝ) '' Icc a b := by
    rw [ProperArc.coe_ofIoo]
    exact (isCompact_Icc.image OnePoint.continuous_coe).isClosed.closure_subset_iff.mpr
      (image_mono Ioo_subset_Icc_self)
  have hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))) := by
    refine Disjoint.mono (hc _) (hc _) ((Set.disjoint_image_iff OnePoint.coe_injective).mpr ?_)
    exact Set.disjoint_left.mpr fun x hx hy ↦ by linarith [hx.2, hy.1]
  obtain ⟨W, hW⟩ := hs I₁ I₂ hd
  have hp : HilbertTensor.map Z 1 = HilbertTensor.map 1 Z := by
    rw [← hW Z (hmem _) 1 (one_mem _), ← hW 1 (one_mem _) Z (hmem _), mul_one, one_mul]
  refine ⟨inner ℂ A.vacuum (Z A.vacuum), ?_⟩
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  have ht := congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦
    inner ℂ (HilbertTensor.tmul y A.vacuum) (T (HilbertTensor.tmul x A.vacuum))) hp
  simp only [HilbertTensor.map_tmul, HilbertTensor.inner_tmul, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, A.vacuum_norm] at ht
  simpa [inner_smul_right, mul_comm] using ht.symm

end CftAnyons
