/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalisedEndomorphism
import CftAnyons.ForMathlib.KaplanskyDensity
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Transport on one cell of a strongly additive circle net -/

@[expose] public section

open Set Filter Topology

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem isClosed_vonNeumannAlgebra (M : VonNeumannAlgebra H) :
    IsClosed (M : Set (H →L[ℂ] H)) := by
  rw [← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

private theorem eqOn_of_eqOn_generating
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
    have hxb := (isClosed_vonNeumannAlgebra M).mem_of_tendsto hx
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

namespace CircleNet

private theorem ofIoo_le_of_endpoints {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    (hca : c ≤ a) (hbd : b ≤ d) : ProperArc.ofIoo a b hab ≤ ProperArc.ofIoo c d hcd := by
  change (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) ⊆ ProperArc.ofIoo c d hcd
  simpa only [ProperArc.coe_ofIoo] using
    Set.image_mono (f := OnePoint.some) (Set.Ioo_subset_Ioo hca hbd)

private theorem centralizer_ofIoo_split (A : CircleNet H) (hSA : A.IsStronglyAdditive)
    {l x r : ℝ} (hlx : l < x) (hxr : x < r) :
    Set.centralizer (A.algebras (ProperArc.ofIoo l r (hlx.trans hxr)) : Set (H →L[ℂ] H)) =
      Set.centralizer (A.algebras (ProperArc.ofIoo l x hlx) : Set (H →L[ℂ] H)) ∩
      Set.centralizer (A.algebras (ProperArc.ofIoo x r hxr) : Set (H →L[ℂ] H)) := by
  rw [hSA _ _ _ (OnePoint.some x) ?_ ?_, Set.centralizer_centralizer_centralizer,
    Set.centralizer_union]
  · change OnePoint.some x ∈ (ProperArc.ofIoo l r (hlx.trans hxr) : Set (OnePoint ℝ))
    rw [ProperArc.coe_ofIoo]
    exact ⟨x, ⟨hlx, hxr⟩, rfl⟩
  · simp only [ProperArc.coe_ofIoo, ← Set.image_union,
      Set.Ioo_union_Ioo_eq_Ioo_sdiff_singleton hlx.le hxr.le,
      Set.image_sdiff OnePoint.coe_injective, Set.image_singleton]

private theorem localRep_norm_le {A : CircleNet H} {U : Set ProperArc}
    {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : A.IsLocallyNormalRep U ρ)
    {I : ProperArc} (hI : I ∈ U) {b : H →L[ℂ] H} (hb : b ∈ A.algebras I) :
    ‖ρ b‖ ≤ ‖b‖ := by
  let M := (A.algebras I).toStarSubalgebra
  let _ : CStarAlgebra M :=
    StarSubalgebra.cstarAlgebra M (h_closed := isClosed_vonNeumannAlgebra (A.algebras I))
  let f : M →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun x ↦ ρ x
      map_one' := hρ.map_one
      map_zero' := by simpa using hρ.map_smul I hI 0 1 (one_mem _)
      map_add' := fun x y ↦ hρ.map_add I hI x x.property y y.property
      map_mul' := fun x y ↦ hρ.map_mul I hI x x.property y y.property
      commutes' := fun z ↦ by
        change ρ (z • 1) = algebraMap ℂ (H →L[ℂ] H) z
        rw [hρ.map_smul I hI z 1 (one_mem _), hρ.map_one, Algebra.algebraMap_eq_smul_one]
      map_star' := fun x ↦ hρ.map_star I hI x x.property }
  exact NonUnitalStarAlgHom.norm_apply_le f (⟨b, hb⟩ : M)

/-- Transport off the enlarged cell implements the localised endomorphism in the pasted
representation by conjugation on the selected copy. `module: single-cell-transport.transport` -/
theorem singleCell_transport
    (A : CircleNet H) (hSA : A.IsStronglyAdditive)
    (ι : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K)) (lam : (H →L[ℂ] H) → (K →L[ℂ] K))
    (hlam : A.IsLocallyNormalRep {J | J.IsBounded} lam)
    (x₁ x₂ x₃ x₄ : ℝ) (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) (h₃₄ : x₃ < x₄)
    (hcore : ∀ a ∈ A.algebras (ProperArc.ofIoo x₂ x₃ h₂₃), lam a = ι a)
    (hmid₁ : ∀ a ∈ A.algebras (ProperArc.ofIoo x₁ x₂ h₁₂),
      ∀ v ∈ (A.algebras (ProperArc.ofIoo x₁ x₂ h₁₂)).commutant, Commute (lam a) (ι v))
    (hmid₂ : ∀ a ∈ A.algebras (ProperArc.ofIoo x₃ x₄ h₃₄),
      ∀ v ∈ (A.algebras (ProperArc.ofIoo x₃ x₄ h₃₄)).commutant, Commute (lam a) (ι v))
    (hout : ∀ (c d : ℝ) (hcd : c < d), Disjoint (Set.Ioo c d) (Set.Ioo x₁ x₄) →
      ∀ a ∈ A.algebras (ProperArc.ofIoo c d hcd), ∀ v : H →L[ℂ] H, Commute (lam a) (ι v))
    (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) (hρ : A.IsLocalisedIn ρ (ProperArc.ofIoo x₂ x₃ h₂₃))
    (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H))
    (huK : ∀ a ∈ A.algebras (ProperArc.ofIoo x₁ (x₄) (h₁₂.trans (h₂₃.trans h₃₄))),
      u * ρ a * star u = a)
    (c d : ℝ) (hcd : c < d) (a : H →L[ℂ] H) (ha : a ∈ A.algebras (ProperArc.ofIoo c d hcd)) :
    ι (star u) * lam a * star (ι (star u)) = lam (ρ a) := by
  let C := ProperArc.ofIoo x₂ x₃ h₂₃
  let E := ProperArc.ofIoo x₁ x₄ (h₁₂.trans (h₂₃.trans h₃₄))
  have hCE : C ≤ E := ofIoo_le_of_endpoints h₁₂.le h₃₄.le
  let T : unitary (K →L[ℂ] K) := ⟨ι (star u), Unitary.map_mem ι (Unitary.star_mem hu)⟩
  let conj := Unitary.conjStarAlgAut ℂ (K →L[ℂ] K) T
  have hTstar : star (T : K →L[ℂ] K) = ι u := by simp [T, ← map_star]
  have htransport (b : H →L[ℂ] H) (hb : b ∈ A.algebras E) :
      ρ b = star u * b * u := by
    have hl := congrArg (fun z ↦ star u * z * u) (huK b hb)
    calc
      ρ b = (star u * u) * ρ b * (star u * u) := by
        rw [Unitary.star_mul_self_of_mem hu, one_mul, mul_one]
      _ = star u * (u * ρ b * star u) * u := by simp only [mul_assoc]
      _ = star u * b * u := hl
  have hcoreEq : EqOn (conj ∘ lam) (lam ∘ ρ) (A.algebras C : Set (H →L[ℂ] H)) := by
    intro b hb
    have hρb := hρ.endo C hρ.bounded le_rfl b hb
    change (T : K →L[ℂ] K) * lam b * star (T : K →L[ℂ] K) = lam (ρ b)
    rw [hTstar, hcore b hb, hcore _ hρb, htransport b (A.algebras.monotone hCE hb)]
    change ι (star u) * ι b * ι u = ι (star u * b * u)
    simp only [map_mul]
  have hfixed {J : ProperArc} (hJ : J.IsBounded)
      (hd : Disjoint (J : Set (OnePoint ℝ)) C)
      (hcomm : ∀ b ∈ A.algebras J, Commute (lam b) (ι (star u))) :
      EqOn (conj ∘ lam) (lam ∘ ρ) (A.algebras J : Set (H →L[ℂ] H)) := by
    intro b hb
    change (T : K →L[ℂ] K) * lam b * star (T : K →L[ℂ] K) = lam (ρ b)
    rw [hρ.localised J hJ hd b hb]
    exact (commute_unitary_iff_star_right_conjugate T.property).mp (hcomm b hb).symm
  have hmidEq {J : ProperArc} (hJ : J.IsBounded) (hJE : J ≤ E)
      (hd : Disjoint (J : Set (OnePoint ℝ)) C)
      (hmid : ∀ b ∈ A.algebras J,
        ∀ v ∈ (A.algebras J).commutant, Commute (lam b) (ι v)) :
      EqOn (conj ∘ lam) (lam ∘ ρ) (A.algebras J : Set (H →L[ℂ] H)) := by
    refine hfixed hJ hd fun b hb ↦ hmid b hb _ ?_
    change star u ∈ ((A.algebras J).commutant : Set (H →L[ℂ] H))
    rw [VonNeumannAlgebra.coe_commutant, Set.mem_centralizer_iff]
    intro v hv
    have he := htransport v (A.algebras.monotone hJE hv)
    rw [hρ.localised J hJ hd v hv] at he
    exact ((commute_unitary_iff_star_right_conjugate (Unitary.star_mem hu)).mpr
      (by simpa only [star_star] using he.symm)).symm
  have ofIoo_disjoint {l r s t : ℝ} {hlr : l < r} {hst : s < t}
      (hd : Disjoint (Ioo l r) (Ioo s t)) :
      Disjoint (ProperArc.ofIoo l r hlr : Set (OnePoint ℝ)) (ProperArc.ofIoo s t hst) := by
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo]
    exact Set.disjoint_image_of_injective OnePoint.coe_injective hd
  have disjointIoo {l r s t : ℝ} (hrs : r ≤ s) : Disjoint (Ioo l r) (Ioo s t) :=
    Set.disjoint_left.mpr fun _ hy hz ↦ (hy.2.trans_le hrs).not_gt hz.1
  have houtEq {l r : ℝ} (hlr : l < r) (hd : Disjoint (Ioo l r) (Ioo x₁ x₄)) :
      EqOn (conj ∘ lam) (lam ∘ ρ)
        (A.algebras (ProperArc.ofIoo l r hlr) : Set (H →L[ℂ] H)) :=
    hfixed (ProperArc.isBounded_ofIoo l r hlr)
      ((ofIoo_disjoint hd).mono_right hCE) fun b hb ↦ hout l r hlr hd b hb _
  let l := min c x₁ - 1
  let r := max d x₄ + 1
  have hlc : l < c := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hl₁ : l < x₁ := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have hdr : d < r := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₄r : x₄ < r := (le_max_right _ _).trans_lt (lt_add_one _)
  have h₃r := h₃₄.trans h₄r
  have h₂r := h₂₃.trans h₃r
  have h₁r := h₁₂.trans h₂r
  let G := ProperArc.ofIoo l r (hl₁.trans h₁r)
  have hG : G ∈ {J | J.IsBounded} := ProperArc.isBounded_ofIoo _ _ _
  have hCG : C ≤ G :=
    ofIoo_le_of_endpoints (hl₁.trans h₁₂).le h₃r.le
  let M := A.algebras G
  let S : Set (H →L[ℂ] H) :=
    (A.algebras (ProperArc.ofIoo l x₁ hl₁) : Set (H →L[ℂ] H)) ∪
    ((A.algebras (ProperArc.ofIoo x₁ x₂ h₁₂) : Set (H →L[ℂ] H)) ∪
    ((A.algebras C : Set (H →L[ℂ] H)) ∪
    ((A.algebras (ProperArc.ofIoo x₃ x₄ h₃₄) : Set (H →L[ℂ] H)) ∪
    (A.algebras (ProperArc.ofIoo x₄ r h₄r) : Set (H →L[ℂ] H)))))
  have hgen : Set.centralizer (Set.centralizer S) = (M : Set (H →L[ℂ] H)) := by
    have hsplit : Set.centralizer (M : Set (H →L[ℂ] H)) = Set.centralizer S := by
      simp only [M, G, S, C, Set.centralizer_union,
        centralizer_ofIoo_split A hSA hl₁ h₁r, centralizer_ofIoo_split A hSA h₁₂ h₂r,
        centralizer_ofIoo_split A hSA h₂₃ h₃r, centralizer_ofIoo_split A hSA h₃₄ h₄r]
    rw [← hsplit, M.centralizer_centralizer]
  have hS : EqOn (conj ∘ lam) (lam ∘ ρ) S := by
    have hleft := houtEq hl₁ (disjointIoo le_rfl)
    have hright := houtEq h₄r (disjointIoo le_rfl).symm
    have hmidLeft := hmidEq (ProperArc.isBounded_ofIoo _ _ h₁₂)
      (ofIoo_le_of_endpoints le_rfl (h₂₃.trans h₃₄).le)
      (ofIoo_disjoint (disjointIoo le_rfl)) hmid₁
    have hmidRight := hmidEq (ProperArc.isBounded_ofIoo _ _ h₃₄)
      (ofIoo_le_of_endpoints (h₁₂.trans h₂₃).le le_rfl)
      (ofIoo_disjoint (disjointIoo le_rfl).symm) hmid₂
    exact hleft.union (hmidLeft.union (hcoreEq.union (hmidRight.union hright)))
  have hρM : MapsTo ρ (M : Set (H →L[ℂ] H)) M := hρ.endo G hG hCG
  have hQ : IsNormalOn (M : Set (H →L[ℂ] H)) (lam ∘ ρ) :=
    (hlam.normal G hG).comp (hρ.rep.normal G hG)
      fun R ↦ ⟨R, fun b hb hbr ↦ ⟨hρM hb, (localRep_norm_le hρ.rep hG hb).trans hbr⟩⟩
  have hF : IsNormalOn (M : Set (H →L[ℂ] H)) (conj ∘ lam) :=
    (hlam.normal G hG).mul (T : K →L[ℂ] K) (star (T : K →L[ℂ] K))
  have hagree := eqOn_of_eqOn_generating M (conj ∘ lam) (lam ∘ ρ) hF hQ
    (fun b hb e he ↦ by simp only [Function.comp_apply, hlam.map_add G hG b hb e he, map_add])
    (fun b hb e he ↦ by
      simp only [Function.comp_apply, hρ.rep.map_add G hG b hb e he,
        hlam.map_add G hG _ (hρM hb) _ (hρM he)])
    (fun z b hb ↦ by simp only [Function.comp_apply, hlam.map_smul G hG z b hb, map_smul])
    (fun z b hb ↦ by
      simp only [Function.comp_apply, hρ.rep.map_smul G hG z b hb,
        hlam.map_smul G hG z _ (hρM hb)])
    (fun b hb e he ↦ by simp only [Function.comp_apply, hlam.map_mul G hG b hb e he, map_mul])
    (fun b hb e he ↦ by
      simp only [Function.comp_apply, hρ.rep.map_mul G hG b hb e he,
        hlam.map_mul G hG _ (hρM hb) _ (hρM he)])
    (fun b hb ↦ by simp only [Function.comp_apply, hlam.map_star G hG b hb, map_star])
    (fun b hb ↦ by
      simp only [Function.comp_apply, hρ.rep.map_star G hG b hb, hlam.map_star G hG _ (hρM hb)])
    (by simp only [Function.comp_apply, hρ.rep.map_one, hlam.map_one, map_one])
    S (hgen ▸ Set.subset_centralizer_centralizer) hgen hS
  have haM : a ∈ M := A.algebras.monotone (ofIoo_le_of_endpoints hlc.le hdr.le) ha
  exact hagree haM

end CircleNet
end CftAnyons
