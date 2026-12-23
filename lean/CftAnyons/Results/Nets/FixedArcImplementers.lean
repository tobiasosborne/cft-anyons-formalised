/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocalMobiusNet

/-!
# Implementers of maps that fix an arc

Projective local implementers of a group of homeomorphisms of the circle lie in the algebra of an
arc if the map moves only points inside. On a local Möbius-covariant net this implies the condition
of the literature on diffeomorphism covariance: the implementer of a map that fixes every point of
an arc commutes with the algebra of the arc.

## Main result

* `CftAnyons.LocalImplementers.mem_commutant`

## Proof

Möbius maps `m n → 1` take the arc `I` compactly inside itself. The moved points of `g` lie in the
complement of `I`, so `U g` lies in the algebra of the complementary arc of `m n • I` and commutes
with the algebra of `m n • I`. The conjugates of `a ∈ A(I)` by the unitaries of `m n` lie there and
converge strongly to `a`.
-/

public section

open Filter Set Topology

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Möbius maps near the identity that push an arc compactly inside itself. -/
private theorem exists_mobius_shrink (I : ProperArc) :
    ∃ m : ℕ → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ, Tendsto m atTop (𝓝 1) ∧
      ∀ n, (m n • I).CompactlyInside I := by
  obtain ⟨r, hr⟩ := I.property.2.2
  obtain ⟨m, hm⟩ : ∃ m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ, m • r = OnePoint.infty := by
    induction r using OnePoint.rec with
    | infty => exact ⟨1, one_smul _ _⟩
    | coe r =>
      let m : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
        ⟨!![0, -1; 1, -r], by simp [Matrix.det_fin_two]⟩
      exact ⟨m, by rw [mobius_mk_smul_coe, ite_eq_left (by simp [m])]⟩
  have hbdd : (OnePoint.infty : OnePoint ℝ) ∈
      interior ((m • I : ProperArc) : Set (OnePoint ℝ))ᶜ := by
    have : (OnePoint.infty : OnePoint ℝ) ∈ ((m • I).compl : Set (OnePoint ℝ)) := by
      rw [← mobius_smul_compl, coe_mobius_smul_arc, ← hm]
      exact mem_image_of_mem _ (I.coe_compl ▸ hr)
    rwa [ProperArc.coe_compl] at this
  obtain ⟨a, b, hab, hmI⟩ := (m • I).eq_ofIoo_of_infty_mem_interior_compl hbdd
  let q := (a + b) / 2
  let d : ℕ → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ := fun n ↦
    mobiusTranslate q * mobiusDilate (-(1 / ((n : ℝ) + 1))) * mobiusTranslate (-q)
  have hd (n : ℕ) (x : ℝ) : d n • (x : OnePoint ℝ) =
      ↑(q + Real.exp (-(1 / ((n : ℝ) + 1))) * (x - q)) := by
    simp only [d, mul_smul, mobiusTranslate_smul_coe, mobiusDilate_smul_coe]
    congr 1
    ring
  refine ⟨fun n ↦ m⁻¹ * d n * m, ?_, fun n ↦ ?_⟩
  · have h0 : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have h1 := (continuous_mobiusDilate.tendsto 0).comp h0
    have h2 := (((h1.const_mul (mobiusTranslate q)).mul_const (mobiusTranslate (-q))).const_mul
      m⁻¹).mul_const m
    have h3 : m⁻¹ * (mobiusTranslate q * mobiusDilate 0 * mobiusTranslate (-q)) * m = 1 := by
      rw [mobiusDilate_zero, mul_one, ← mobiusTranslate_add, add_neg_cancel, mobiusTranslate_zero,
        mul_one, inv_mul_cancel]
    rw [h3] at h2
    exact h2
  · have key : (d n • (m • I)).CompactlyInside (m • I) := by
      have he0 : 0 < Real.exp (-(1 / ((n : ℝ) + 1))) := Real.exp_pos _
      have he1 : Real.exp (-(1 / ((n : ℝ) + 1))) < 1 := by
        rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity
      set e := Real.exp (-(1 / ((n : ℝ) + 1)))
      rw [ProperArc.CompactlyInside, hmI, coe_mobius_smul_arc, ProperArc.coe_ofIoo]
      have hsub : (fun p ↦ d n • p) '' (((↑) : ℝ → OnePoint ℝ) '' Ioo a b) ⊆
          ((↑) : ℝ → OnePoint ℝ) '' Icc (q + e * (a - q)) (q + e * (b - q)) := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨_, ⟨?_, ?_⟩, (hd n x).symm⟩ <;> nlinarith [hx.1, hx.2]
      have hcl : IsClosed (((↑) : ℝ → OnePoint ℝ) '' Icc (q + e * (a - q)) (q + e * (b - q))) :=
        (isCompact_Icc.image OnePoint.continuous_coe).isClosed
      refine (closure_minimal hsub hcl).trans (image_mono fun x hx ↦ ⟨?_, ?_⟩)
      · have := hx.1; simp only [q] at this ⊢; nlinarith
      · have := hx.2; simp only [q] at this ⊢; nlinarith
    have h4 : (m⁻¹ * d n * m) • I = m⁻¹ • (d n • (m • I)) := by simp only [mul_smul]
    rw [h4]
    have hcont : Continuous fun p : OnePoint ℝ ↦ m • p := continuous_mobius_smul m
    rw [ProperArc.CompactlyInside] at key ⊢
    intro p hp
    have h5 : m • p ∈ closure ((d n • (m • I) : ProperArc) : Set (OnePoint ℝ)) := by
      have : m • p ∈ (fun p : OnePoint ℝ ↦ m • p) ''
          closure ((m⁻¹ • (d n • (m • I)) : ProperArc) : Set (OnePoint ℝ)) := ⟨p, hp, rfl⟩
      have h6 := image_closure_subset_closure_image hcont this
      rwa [← coe_mobius_smul_arc, smul_inv_smul] at h6
    have h7 := key h5
    rw [coe_mobius_smul_arc] at h7
    obtain ⟨p', hp', he⟩ := h7
    exact (MulAction.injective m he) ▸ hp'

/-- If the homeomorphism `g` fixes every point of the arc `I`, a local implementer of `g` commutes
with the algebra of `I`. `module: fixed-arc-implementers.commutant` -/
theorem LocalImplementers.mem_commutant (A : LocalMobiusNet H)
    {G : Subgroup (OnePoint ℝ ≃ₜ OnePoint ℝ)} {U : G → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A.toCircleNet G U) (g : G) (I : ProperArc)
    (hg : ∀ p ∈ (I : Set (OnePoint ℝ)), g.val p = p) :
    (U g : H →L[ℂ] H) ∈ (A.algebras I).commutant := by
  obtain ⟨m, hm, hmI⟩ := exists_mobius_shrink I
  have hmem (n : ℕ) : (U g : H →L[ℂ] H) ∈ A.algebras (m n • I).compl := by
    refine hU.local_mem g _ ?_
    have h1 : closure {p | g.val p ≠ p} ⊆ (I : Set (OnePoint ℝ))ᶜ :=
      closure_minimal (fun p hp hI ↦ hp (hg p hI)) I.isOpen.isClosed_compl
    refine h1.trans ?_
    rw [ProperArc.coe_compl, interior_compl]
    exact compl_subset_compl.mpr (hmI n)
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro a ha
  ext ξ
  have hc (n : ℕ) : ((A.U (m n) : H →L[ℂ] H) * a * (A.U (m n)⁻¹ : H →L[ℂ] H)) *
      (U g : H →L[ℂ] H) = (U g : H →L[ℂ] H) *
        ((A.U (m n) : H →L[ℂ] H) * a * (A.U (m n)⁻¹ : H →L[ℂ] H)) := by
    have h2 : (A.U (m n) : H →L[ℂ] H) * a * (A.U (m n)⁻¹ : H →L[ℂ] H) ∈
        (A.algebras (m n • I) : Set (H →L[ℂ] H)) := by
      rw [← A.covariance]; exact ⟨a, ha, rfl⟩
    exact A.locality (ProperArc.disjoint_compl _) _ h2 _ (hmem n)
  have ht (η : H) : Tendsto (fun n ↦ ((A.U (m n) : H →L[ℂ] H) * a *
      (A.U (m n)⁻¹ : H →L[ℂ] H)) η) atTop (𝓝 (a η)) := by
    have hinv : Tendsto (fun n ↦ (m n)⁻¹) atTop (𝓝 1) := by simpa using hm.inv
    have h3 : Tendsto (fun n ↦ a ((A.U (m n)⁻¹ : H →L[ℂ] H) η)) atTop (𝓝 (a η)) := by
      have := ((A.stronglyContinuous η).tendsto 1).comp hinv
      have h7 := (a.continuous.tendsto _).comp this
      rw [show (A.U 1 : H →L[ℂ] H) η = η by simp] at h7
      exact h7
    have h4 : Tendsto (fun n ↦ (A.U (m n) : H →L[ℂ] H) (a η)) atTop (𝓝 (a η)) := by
      have h7 := ((A.stronglyContinuous (a η)).tendsto 1).comp hm
      rw [show (A.U 1 : H →L[ℂ] H) (a η) = a η by simp] at h7
      exact h7
    have h5 : Tendsto (fun n ↦ (A.U (m n) : H →L[ℂ] H)
        (a ((A.U (m n)⁻¹ : H →L[ℂ] H) η) - a η)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h6 := (tendsto_iff_norm_sub_tendsto_zero.mp h3)
      refine h6.congr fun n ↦ ?_
      exact (ContinuousLinearMap.norm_map_of_mem_unitary (A.U (m n)).2 _).symm
    have := h5.add h4
    simpa using this
  refine tendsto_nhds_unique (ht ((U g : H →L[ℂ] H) ξ)) ?_
  refine Tendsto.congr (fun n ↦ ?_) (((U g : H →L[ℂ] H).continuous.tendsto _).comp (ht ξ))
  exact (congrArg (fun T : H →L[ℂ] H ↦ T ξ) (hc n)).symm

end CftAnyons
