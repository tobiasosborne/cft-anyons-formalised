/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NormalMap
public import CftAnyons.ForMathlib.VonNeumannAlgebra
import CftAnyons.ForMathlib.KaplanskyDensity

/-! # Agreement of normal maps on a generated von Neumann algebra -/

@[expose] public section

open Set Filter Topology

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Two normal maps preserving the algebra operations and adjoints on a von Neumann algebra
agree throughout the algebra if they agree at the unit and on a set whose double commutant is
the algebra. `module: normal-extension.agree` -/
theorem eqOn_of_eqOn_generating
    (M : VonNeumannAlgebra H) (π₁ π₂ : (H →L[ℂ] H) → (K →L[ℂ] K))
    (hπ₁ : IsNormalOn (M : Set (H →L[ℂ] H)) π₁) (hπ₂ : IsNormalOn (M : Set (H →L[ℂ] H)) π₂)
    (hadd₁ : ∀ a ∈ M, ∀ b ∈ M, π₁ (a + b) = π₁ a + π₁ b)
    (hadd₂ : ∀ a ∈ M, ∀ b ∈ M, π₂ (a + b) = π₂ a + π₂ b)
    (hsmul₁ : ∀ (z : ℂ), ∀ a ∈ M, π₁ (z • a) = z • π₁ a)
    (hsmul₂ : ∀ (z : ℂ), ∀ a ∈ M, π₂ (z • a) = z • π₂ a)
    (hmul₁ : ∀ a ∈ M, ∀ b ∈ M, π₁ (a * b) = π₁ a * π₁ b)
    (hmul₂ : ∀ a ∈ M, ∀ b ∈ M, π₂ (a * b) = π₂ a * π₂ b)
    (hstar₁ : ∀ a ∈ M, π₁ (star a) = star (π₁ a))
    (hstar₂ : ∀ a ∈ M, π₂ (star a) = star (π₂ a))
    (hone : π₁ 1 = π₂ 1)
    (S : Set (H →L[ℂ] H)) (hSM : S ⊆ M)
    (hgen : Set.centralizer (Set.centralizer S) = (M : Set (H →L[ℂ] H)))
    (heq : EqOn π₁ π₂ S) :
    EqOn π₁ π₂ (M : Set (H →L[ℂ] H)) := by
  classical
  -- The whole equalizer serves as the norm-closed algebra for Kaplansky density.
  let D : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {b | b ∈ M ∧ π₁ b = π₂ b}
      one_mem' := ⟨one_mem _, hone⟩
      zero_mem' := ⟨zero_mem _, by
        have h₁ := hsmul₁ 0 1 (one_mem M)
        have h₂ := hsmul₂ 0 1 (one_mem M)
        simp only [zero_smul] at h₁ h₂
        exact h₁.trans h₂.symm⟩
      add_mem' := fun {b d} hb hd ↦ ⟨add_mem hb.1 hd.1, by
        rw [hadd₁ b hb.1 d hd.1, hadd₂ b hb.1 d hd.1, hb.2, hd.2]⟩
      mul_mem' := fun {b d} hb hd ↦ ⟨mul_mem hb.1 hd.1, by
        rw [hmul₁ b hb.1 d hd.1, hmul₂ b hb.1 d hd.1, hb.2, hd.2]⟩
      star_mem' := fun {b} hb ↦ ⟨star_mem hb.1, by rw [hstar₁ b hb.1, hstar₂ b hb.1, hb.2]⟩
      algebraMap_mem' := fun z ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact ⟨M.toStarSubalgebra.smul_mem (one_mem _) z, by
          rw [hsmul₁ z 1 (one_mem _), hsmul₂ z 1 (one_mem _), hone]⟩ }
  have hDclosed : IsClosed (D : Set (H →L[ℂ] H)) := by
    refine IsSeqClosed.isClosed fun b x hb hx ↦ ?_
    have hxb := M.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun n ↦ (hb n).1)
    have hbound : ∀ᶠ n in atTop, b n ∈ M ∧ ‖b n‖ ≤ ‖x‖ + 1 :=
      (hx.norm.eventually_lt_const (lt_add_one ‖x‖)).mono fun n hn ↦ ⟨(hb n).1, hn.le⟩
    have hstrong (ξ : H) : Tendsto (fun n ↦ b n ξ) atTop (𝓝 (x ξ)) :=
      (ContinuousLinearMap.apply ℂ H ξ).continuous.continuousAt.tendsto.comp hx
    refine ⟨hxb, ContinuousLinearMap.ext fun η ↦ ?_⟩
    exact tendsto_nhds_unique
      (hπ₁.tendsto_apply hbound ⟨hxb, (lt_add_one _).le⟩ hstrong η)
      ((hπ₂.tendsto_apply hbound ⟨hxb, (lt_add_one _).le⟩ hstrong η).congr
        fun n ↦ congrArg (fun z : K →L[ℂ] K ↦ z η) (hb n).2.symm)
  have hSD : S ⊆ D := fun b hb ↦ ⟨hSM hb, heq hb⟩
  have hsaBall (b : H →L[ℂ] H) (hb : b ∈ M) (hsa : IsSelfAdjoint b)
      (hn : ‖b‖ ≤ 1) : π₁ b = π₂ b := by
    refine ContinuousLinearMap.ext fun η ↦ eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨s₁, δ₁, hs₁, hδ₁, htest₁⟩ :=
      isNormalOn_iff_finite_tests.mp hπ₁ 1 b hb hn η (ε / 2) hhalf
    obtain ⟨s₂, δ₂, hs₂, hδ₂, htest₂⟩ :=
      isNormalOn_iff_finite_tests.mp hπ₂ 1 b hb hn η (ε / 2) hhalf
    let s := s₁ ∪ s₂
    let : Fintype s := (hs₁.union hs₂).fintype
    let e := Fintype.equivFin s
    have hbD : b ∈ Set.centralizer (Set.centralizer (D : Set (H →L[ℂ] H))) :=
      Set.centralizer_subset (Set.centralizer_subset hSD) (hgen.symm ▸ hb)
    obtain ⟨z, hz, -, hzn, htest⟩ :=
      CftAnyons.StarSubalgebra.exists_norm_le_one_forall_norm_sub_lt D hDclosed b hbD hsa hn
        (fun i ↦ (e.symm i : H)) (lt_min hδ₁ hδ₂)
    have hclose (ξ : H) (hξ : ξ ∈ s) : ‖z ξ - b ξ‖ < min δ₁ δ₂ := by
      simpa only [e.symm_apply_apply, norm_sub_rev] using htest (e ⟨ξ, hξ⟩)
    have hzM : z ∈ M := hz.1
    have h₁ := htest₁ z hzM hzn fun ξ hξ ↦
      (hclose ξ (Or.inl hξ)).trans_le (min_le_left _ _)
    have h₂ := htest₂ z hzM hzn fun ξ hξ ↦
      (hclose ξ (Or.inr hξ)).trans_le (min_le_right _ _)
    have hzEq : π₁ z = π₂ z := hz.2
    rw [zero_add, ← add_halves ε]
    exact
      (dist_triangle (π₁ b η) (π₁ z η) (π₂ b η)).trans_lt
        (add_lt_add (by simpa only [dist_eq_norm, norm_sub_rev] using h₁)
          (by simpa only [hzEq, dist_eq_norm] using h₂))
  have hsa (b : H →L[ℂ] H) (hb : b ∈ M) (hs : IsSelfAdjoint b) : π₁ b = π₂ b := by
    let r : ℝ := ‖b‖ + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hscaled := hsaBall ((r : ℂ)⁻¹ • b) (M.toStarSubalgebra.smul_mem hb _)
      (IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) hs) (by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
          inv_mul_eq_div, div_le_one hr]
        exact (lt_add_one _).le)
    rw [hsmul₁ _ _ hb, hsmul₂ _ _ hb] at hscaled
    exact (smul_right_injective (K →L[ℂ] K) (inv_ne_zero hrC)) hscaled
  intro b hb
  let x : M.toStarSubalgebra := ⟨b, hb⟩
  let re : H →L[ℂ] H := ((realPart x : M.toStarSubalgebra) : H →L[ℂ] H)
  let im : H →L[ℂ] H := ((imaginaryPart x : M.toStarSubalgebra) : H →L[ℂ] H)
  have hre : re ∈ M := (realPart x).val.property
  have him : im ∈ M := (imaginaryPart x).val.property
  have hre' : IsSelfAdjoint re := congrArg Subtype.val (realPart x).property
  have him' : IsSelfAdjoint im := congrArg Subtype.val (imaginaryPart x).property
  have hsum : re + Complex.I • im = b :=
    congrArg Subtype.val (realPart_add_I_smul_imaginaryPart x)
  have himI := M.toStarSubalgebra.smul_mem him Complex.I
  rw [← hsum, hadd₁ _ hre _ himI, hadd₂ _ hre _ himI,
    hsmul₁ _ _ him, hsmul₂ _ _ him, hsa re hre hre', hsa im him him']

end CftAnyons
