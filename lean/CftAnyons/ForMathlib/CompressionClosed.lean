/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.KaplanskyDensity
public import CftAnyons.ForMathlib.StarHomLift
public import CftAnyons.ForMathlib.WotCompactBall
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Compression of a commutant by an isometry -/

@[expose] public section

open ContinuousLinearMap Filter
open scoped CStarAlgebra InnerProduct InnerProductSpace Pointwise Topology

namespace CftAnyons

private theorem eq_bicommutant_of_isClosed_WOT_closedBall
    {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (D : StarSubalgebra ℂ (𝓗 →L[ℂ] 𝓗))
    (hclosed : ∀ r : ℝ, IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((D : Set (𝓗 →L[ℂ] 𝓗)) ∩ Metric.closedBall 0 r))) :
    Set.centralizer (Set.centralizer (D : Set (𝓗 →L[ℂ] 𝓗))) = (D : Set (𝓗 →L[ℂ] 𝓗)) := by
  classical
  have hclosed_norm (r : ℝ) :
      IsClosed ((D : Set (𝓗 →L[ℂ] 𝓗)) ∩ Metric.closedBall 0 r) := by
    simpa using (hclosed r).preimage
      (ContinuousLinearMapWOT.continuous_ofCLM :
        Continuous (ContinuousLinearMapWOT.ofCLM : (𝓗 →L[ℂ] 𝓗) → (𝓗 →WOT[ℂ] 𝓗)))
  have hDclosed : IsClosed (D : Set (𝓗 →L[ℂ] 𝓗)) := by
    refine isClosed_of_closure_subset fun b hb ↦ ?_
    suffices b ∈ closure ((D : Set (𝓗 →L[ℂ] 𝓗)) ∩ Metric.closedBall 0 (‖b‖ + 1)) by
      rw [(hclosed_norm (‖b‖ + 1)).closure_eq] at this
      exact this.1
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a, ha, hab⟩ := Metric.mem_closure_iff.mp hb (min ε 1) (lt_min hε zero_lt_one)
    refine ⟨a, ⟨ha, mem_closedBall_zero_iff.mpr ?_⟩, hab.trans_le (min_le_left ..)⟩
    calc
      ‖a‖ ≤ ‖a - b‖ + ‖b‖ := (norm_le_insert' a b).trans_eq (add_comm _ _)
      _ ≤ ‖b‖ + 1 := by
        rw [← dist_eq_norm, dist_comm, add_comm]
        gcongr
        exact (hab.trans_le (min_le_right ..)).le
  have hunit (b : 𝓗 →L[ℂ] 𝓗) (hb : b ∈ Set.centralizer (Set.centralizer (D : Set (𝓗 →L[ℂ] 𝓗))))
      (hsa : IsSelfAdjoint b) (hb₁ : ‖b‖ ≤ 1) : b ∈ D := by
    -- Index Kaplansky approximants by finite vector sets and a decreasing tolerance.
    have hex (p : Finset 𝓗 × ℕ) : ∃ a ∈ D, ‖a‖ ≤ 1 ∧
        ∀ x ∈ p.1, ‖b x - a x‖ < 1 / ((p.2 : ℝ) + 1) := by
      let e := p.1.equivFin.symm
      obtain ⟨a, ha, _, hn, happrox⟩ :=
        StarSubalgebra.exists_norm_le_one_forall_norm_sub_lt D hDclosed b hb hsa hb₁
          (fun i ↦ (e i : 𝓗)) (show (0 : ℝ) < 1 / ((p.2 : ℝ) + 1) by positivity)
      exact ⟨a, ha, hn, fun x hx ↦ by simpa using happrox (e.symm ⟨x, hx⟩)⟩
    choose a ha hnorm happrox using hex
    have ht (x : 𝓗) : Tendsto (fun p ↦ a p x) atTop (𝓝 (b x)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      filter_upwards [eventually_ge_atTop ({x}, n)] with p hp
      rw [dist_comm, dist_eq_norm]
      exact (happrox p x (hp.1 (Finset.mem_singleton_self x))).trans
        ((one_div_le_one_div_of_le (show (0 : ℝ) < n + 1 by positivity)
          (by exact_mod_cast Nat.succ_le_succ hp.2)).trans_lt hn)
    have hw : Tendsto (fun p ↦ ContinuousLinearMapWOT.ofCLM (a p)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM b)) :=
      ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun x y ↦
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp (ht x)
    obtain ⟨z, hz, he⟩ := (hclosed 1).mem_of_tendsto hw
      (Eventually.of_forall fun p ↦ ⟨a p, ⟨ha p, mem_closedBall_zero_iff.mpr (hnorm p)⟩, rfl⟩)
    exact ContinuousLinearMapWOT.equiv.symm.injective he ▸ hz.1
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  let A := StarSubalgebra.centralizer ℂ (D : Set (𝓗 →L[ℂ] 𝓗))
  let B := StarSubalgebra.centralizer ℂ (A : Set (𝓗 →L[ℂ] 𝓗))
  have hB : (B : Set (𝓗 →L[ℂ] 𝓗)) = Set.centralizer (Set.centralizer (D : Set (𝓗 →L[ℂ] 𝓗))) :=
    StarSubalgebra.coe_centralizer_centralizer ℂ (D : Set (𝓗 →L[ℂ] 𝓗)) |>.trans
      (by rw [StarMemClass.star_coe_eq, Set.union_self])
  have hsa_mem (b : 𝓗 →L[ℂ] 𝓗) (hb : b ∈ B) (hsa : IsSelfAdjoint b) : b ∈ D := by
    let r := 1 + ‖b‖
    have hr : 0 < r := by dsimp [r]; positivity
    have hc₀ : IsSelfAdjoint ((r⁻¹ : ℝ) : ℂ) := by simp [isSelfAdjoint_iff]
    have hnorm : ‖((r⁻¹ : ℝ) : ℂ) • b‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_iff₀ hr, mul_one]
      exact le_add_of_nonneg_left zero_le_one
    have hd := hunit (((r⁻¹ : ℝ) : ℂ) • b) (by
      rw [← hB]
      exact B.smul_mem hb _) (hc₀.smul hsa) hnorm
    have hrℂ : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simpa [smul_smul, hrℂ] using
      D.smul_mem hd (r : ℂ)
  intro b hb
  have hbB : b ∈ B := by
    change b ∈ (B : Set (𝓗 →L[ℂ] 𝓗))
    rwa [hB]
  have hstar : star b ∈ B := star_mem hbB
  have hreal := hsa_mem (b + star b) (B.add_mem hbB hstar) (IsSelfAdjoint.add_star_self b)
  have himag : Complex.I • (b - star b) ∈ D := by
    apply hsa_mem _ (B.smul_mem (B.sub_mem hbB hstar) Complex.I)
    rw [isSelfAdjoint_iff, star_smul, star_sub, star_star,
      show star Complex.I = -Complex.I by simp, neg_smul, ← smul_neg, neg_sub]
  have hdiff : b - star b ∈ D := by
    simpa [smul_smul, Complex.I_mul_I] using D.smul_mem himag (-Complex.I)
  simpa [add_add_sub_cancel, ← two_smul ℂ b, smul_smul] using
    D.smul_mem (D.add_mem hreal hdiff) ((2 : ℂ)⁻¹)

/-- Compressing a commutant to the range of an isometry gives a bicommutant when the range
projection belongs to the adjoint-closed set defining the commutant.
`module: compression-closed.main` -/
theorem centralizer_centralizer_image_compression
    {H 𝓗 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (T : Set (H →L[ℂ] H)) (hT : ∀ x ∈ T, star x ∈ T) (J : 𝓗 →ₗᵢ[ℂ] H)
    (hP : J.toContinuousLinearMap ∘L J.toContinuousLinearMap† ∈ T) :
    Set.centralizer (Set.centralizer ((fun X ↦ J.toContinuousLinearMap† ∘L X ∘L
      J.toContinuousLinearMap) '' Set.centralizer T)) =
    (fun X ↦ J.toContinuousLinearMap† ∘L X ∘L J.toContinuousLinearMap) '' Set.centralizer T := by
  classical
  let V := J.toContinuousLinearMap
  have hV : V† ∘L V = 1 := J.adjoint_comp_self
  let N := StarSubalgebra.centralizer ℂ T
  have hN : (N : Set (H →L[ℂ] H)) = Set.centralizer T := by
    rw [StarSubalgebra.coe_centralizer, Set.union_eq_left.mpr]
    intro x hx
    simpa only [star_star] using hT (star x) (Set.mem_star.mp hx)
  have hNclosed : IsClosed (N : Set (H →L[ℂ] H)) := hN ▸ Set.isClosed_centralizer T
  let : CStarAlgebra N := @StarSubalgebra.cstarAlgebra _ _ _ _ _ _ _ N hNclosed
  let φ : N →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗) :=
    { toFun := fun X ↦ V† ∘L (X : H →L[ℂ] H) ∘L V
      map_one' := hV
      map_zero' := by simp
      map_mul' := fun X Y ↦ by
        have hY : (V ∘L V†) ∘L (Y : H →L[ℂ] H) =
            (Y : H →L[ℂ] H) ∘L (V ∘L V†) :=
          (show (Y : H →L[ℂ] H) ∈ (N : Set _) from Y.property) |> fun h ↦
            (hN ▸ h) _ hP
        change V† ∘L ((X : H →L[ℂ] H) ∘L (Y : H →L[ℂ] H)) ∘L V =
          (V† ∘L (X : H →L[ℂ] H) ∘L V) ∘L (V† ∘L (Y : H →L[ℂ] H) ∘L V)
        symm
        change V† ∘L (X : H →L[ℂ] H) ∘L
          (((V ∘L V†) ∘L (Y : H →L[ℂ] H)) ∘L V) = _
        rw [hY]
        change V† ∘L (X : H →L[ℂ] H) ∘L (Y : H →L[ℂ] H) ∘L (V ∘L (V† ∘L V)) = _
        rw [hV]
        rfl
      map_add' := fun X Y ↦ by simp [comp_add, add_comp]
      commutes' := fun c ↦ by
        change V† ∘L (algebraMap ℂ (H →L[ℂ] H) c) ∘L V = _
        simp only [Algebra.algebraMap_eq_smul_one, smul_comp, comp_smul]
        exact congrArg (c • ·) hV
      map_star' := fun X ↦ by
        change V† ∘L (star (X : H →L[ℂ] H)) ∘L V = star (V† ∘L (X : H →L[ℂ] H) ∘L V)
        simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc] }
  let D := φ.range
  have hD : (D : Set (𝓗 →L[ℂ] 𝓗)) =
      (fun X ↦ V† ∘L X ∘L V) '' Set.centralizer T := by
    rw [← hN]
    ext X
    exact ⟨fun ⟨Y, hY⟩ ↦ ⟨Y, Y.property, hY⟩, fun ⟨Y, hY, hXY⟩ ↦ ⟨⟨Y, hY⟩, hXY⟩⟩
  let compress (X : H →WOT[ℂ] H) : 𝓗 →WOT[ℂ] 𝓗 :=
    ContinuousLinearMapWOT.ofCLM (V† ∘L ContinuousLinearMapWOT.toCLM X ∘L V)
  have hc : Continuous compress := ContinuousLinearMapWOT.continuous_iff.mpr fun x y ↦ by
    change Continuous (fun X : H →WOT[ℂ] H ↦ ⟪y, (V†) (X (V x))⟫_ℂ)
    simpa only [adjoint_inner_right, id_eq] using
      (ContinuousLinearMapWOT.continuous_inner_apply (f := id) continuous_id (V x) (V y))
  have hcomm : IsClosed (Set.centralizer
      (ContinuousLinearMapWOT.ofCLM '' T : Set (H →WOT[ℂ] H))) := Set.isClosed_centralizer _
  -- Bounded lifts identify each range ball with the continuous image of a compact set.
  have hclosed (r : ℝ) : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((D : Set (𝓗 →L[ℂ] 𝓗)) ∩ Metric.closedBall 0 r)) := by
    let K := (ContinuousLinearMapWOT.equiv.symm '' Metric.closedBall (0 : H →L[ℂ] H) r) ∩
      Set.centralizer (ContinuousLinearMapWOT.ofCLM '' T)
    have hK : IsCompact K :=
      (ContinuousLinearMapWOT.isCompact_equiv_symm_closedBall r).inter_right hcomm
    have hmem (X : H →L[ℂ] H) : ContinuousLinearMapWOT.ofCLM X ∈
        Set.centralizer (ContinuousLinearMapWOT.ofCLM '' T) ↔ X ∈ N := by
      rw [← SetLike.mem_coe, hN]
      constructor
      · intro h Y hY
        exact ContinuousLinearMapWOT.equiv.symm.injective
          (h _ (Set.mem_image_of_mem _ hY))
      · rintro h _ ⟨Y, hY, rfl⟩
        exact congrArg ContinuousLinearMapWOT.ofCLM (h Y hY)
    have himage : compress '' K = ContinuousLinearMapWOT.ofCLM ''
        ((D : Set (𝓗 →L[ℂ] 𝓗)) ∩ Metric.closedBall 0 r) := by
      ext Z
      constructor
      · rintro ⟨_, ⟨⟨X, hX, rfl⟩, hcommX⟩, rfl⟩
        let x : N := ⟨X, (hmem X).mp hcommX⟩
        have hx : ‖x‖ ≤ r := by simpa [x] using hX
        exact ⟨φ x, ⟨⟨x, rfl⟩, mem_closedBall_zero_iff.mpr
          ((NonUnitalStarAlgHom.norm_apply_le φ x).trans hx)⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, rfl⟩, hx⟩, rfl⟩
        obtain ⟨y, hy, hnorm⟩ := StarAlgHom.exists_apply_eq_norm_le φ x
        refine ⟨ContinuousLinearMapWOT.ofCLM (y : H →L[ℂ] H),
          ⟨⟨y, mem_closedBall_zero_iff.mpr
            (hnorm.trans (mem_closedBall_zero_iff.mp hx)), rfl⟩, (hmem y).mpr y.property⟩,
          congrArg ContinuousLinearMapWOT.ofCLM hy⟩
    rw [← himage]
    exact (hK.image hc).isClosed
  change Set.centralizer (Set.centralizer ((fun X ↦ V† ∘L X ∘L V) '' Set.centralizer T)) = _
  rw [← hD]
  exact eq_bicommutant_of_isClosed_WOT_closedBall D hclosed

end CftAnyons
