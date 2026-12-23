/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DisjointRepresentations
public import CftAnyons.Defs.TwoCopyTransition
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.KaplanskyDensity
import CftAnyons.ForMathlib.VonNeumannAlgebra
import CftAnyons.Results.Nets.ArcGeneration

/-!
# Intertwiners in the algebra of two arcs

An operator in the algebra of two arcs that intertwines two disjoint endomorphisms on the algebra of
the first arc is zero. The spatial split turns the operator into one on `H ⊗ H`, and each of its
slices in the second factor intertwines the endomorphisms on all bounded arcs.
-/

@[expose] public section

open Set Filter Topology ContinuousLinearMap
open scoped CftAnyons.HilbertTensor

namespace CftAnyons
namespace CircleNet

/-! ### Extension of the intertwining relation -/

section Extension

variable {H K₁ K₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  {A : CircleNet H} {J : ProperArc} {π₁ : (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)}
  {π₂ : (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)}

/-- The members of `A(J)` that `T` intertwines together with their adjoints. -/
private def intertwinedAlgebra (h₁ : A.IsLocallyNormalRep {J} π₁)
    (h₂ : A.IsLocallyNormalRep {J} π₂) (T : K₁ →L[ℂ] K₂) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {b | b ∈ A.algebras J ∧ T ∘L π₁ b = π₂ b ∘L T ∧
    T ∘L π₁ (star b) = π₂ (star b) ∘L T}
  add_mem' := by
    rintro b d ⟨hb, hb₁, hb₂⟩ ⟨hd, hd₁, hd₂⟩
    refine ⟨add_mem hb hd, ?_, ?_⟩
    · rw [h₁.map_add J rfl b hb d hd, h₂.map_add J rfl b hb d hd, comp_add, add_comp, hb₁, hd₁]
    · rw [star_add, h₁.map_add J rfl _ (star_mem hb) _ (star_mem hd),
        h₂.map_add J rfl _ (star_mem hb) _ (star_mem hd), comp_add, add_comp, hb₂, hd₂]
  mul_mem' := by
    have key {b d : H →L[ℂ] H} (hb : b ∈ A.algebras J) (hd : d ∈ A.algebras J)
        (hb' : T ∘L π₁ b = π₂ b ∘L T) (hd' : T ∘L π₁ d = π₂ d ∘L T) :
        T ∘L π₁ (b * d) = π₂ (b * d) ∘L T := by
      rw [h₁.map_mul J rfl b hb d hd, h₂.map_mul J rfl b hb d hd, mul_def, mul_def,
        ← comp_assoc, hb', comp_assoc, hd', comp_assoc]
    rintro b d ⟨hb, hb₁, hb₂⟩ ⟨hd, hd₁, hd₂⟩
    exact ⟨mul_mem hb hd, key hb hd hb₁ hd₁,
      star_mul b d ▸ key (star_mem hd) (star_mem hb) hd₂ hb₂⟩
  star_mem' := by
    rintro b ⟨hb, hb₁, hb₂⟩
    exact ⟨star_mem hb, hb₂, by rwa [star_star]⟩
  algebraMap_mem' z := by
    have key (w : ℂ) : T ∘L π₁ (w • 1) = π₂ (w • 1) ∘L T := by
      rw [h₁.map_smul J rfl w 1 (one_mem _), h₂.map_smul J rfl w 1 (one_mem _), h₁.map_one,
        h₂.map_one, comp_smul, smul_comp, one_def, one_def, comp_id, id_comp]
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨(A.algebras J).toStarSubalgebra.smul_mem (one_mem _) z, key z, by
      rw [star_smul, star_one]; exact key _⟩

private theorem isClosed_intertwinedAlgebra (h₁ : A.IsLocallyNormalRep {J} π₁)
    (h₂ : A.IsLocallyNormalRep {J} π₂) (T : K₁ →L[ℂ] K₂) :
    IsClosed (intertwinedAlgebra h₁ h₂ T : Set (H →L[ℂ] H)) := by
  -- the relation passes to norm limits, because the representations are normal
  have key {b : ℕ → H →L[ℂ] H} {x : H →L[ℂ] H} (hb : ∀ n, b n ∈ A.algebras J)
      (hT : ∀ n, T ∘L π₁ (b n) = π₂ (b n) ∘L T) (hx : Tendsto b atTop (𝓝 x)) :
      T ∘L π₁ x = π₂ x ∘L T := by
    have hxJ : x ∈ A.algebras J :=
      (A.algebras J).isClosed.mem_of_tendsto hx (Eventually.of_forall hb)
    have hbound : ∀ᶠ n in atTop, b n ∈ A.algebras J ∧ ‖b n‖ ≤ ‖x‖ + 1 :=
      (hx.norm.eventually_lt_const (lt_add_one ‖x‖)).mono fun n hn ↦ ⟨hb n, hn.le⟩
    have hstrong (ξ : H) : Tendsto (fun n ↦ b n ξ) atTop (𝓝 (x ξ)) :=
      ((ContinuousLinearMap.apply ℂ H ξ).continuous.tendsto x).comp hx
    refine ContinuousLinearMap.ext fun η ↦ tendsto_nhds_unique
      ((T.continuous.tendsto _).comp (locallyNormal_tendsto_apply h₁ rfl hbound
        ⟨hxJ, (lt_add_one _).le⟩ hstrong η)) ?_
    exact (locallyNormal_tendsto_apply h₂ rfl hbound ⟨hxJ, (lt_add_one _).le⟩ hstrong
      (T η)).congr fun n ↦ (congr($(hT n) η)).symm
  refine IsSeqClosed.isClosed fun b x hb hx ↦ ⟨?_, ?_, ?_⟩
  · exact (A.algebras J).isClosed.mem_of_tendsto hx (Eventually.of_forall fun n ↦ (hb n).1)
  · exact key (fun n ↦ (hb n).1) (fun n ↦ (hb n).2.1) hx
  · exact key (fun n ↦ star_mem (hb n).1) (fun n ↦ (hb n).2.2) hx.star

/-- By Kaplansky density the intertwining relation passes to a self-adjoint contraction in the
bicommutant. -/
private theorem intertwines_of_isSelfAdjoint_of_norm_le_one (h₁ : A.IsLocallyNormalRep {J} π₁)
    (h₂ : A.IsLocallyNormalRep {J} π₂) (T : K₁ →L[ℂ] K₂) {b : H →L[ℂ] H} (hbJ : b ∈ A.algebras J)
    (hb : b ∈ centralizer (centralizer (intertwinedAlgebra h₁ h₂ T : Set (H →L[ℂ] H))))
    (hsa : IsSelfAdjoint b) (hn : ‖b‖ ≤ 1) : T ∘L π₁ b = π₂ b ∘L T := by
  refine ContinuousLinearMap.ext fun η ↦ eq_of_forall_dist_le fun ε hε ↦ ?_
  have hT : 0 < ‖T‖ + 1 := by positivity
  have hε' : 0 < ε / (‖T‖ + 1) := by positivity
  obtain ⟨s₁, δ₁, hs₁, hδ₁, htest₁⟩ :=
    isNormalOn_iff_finite_tests.1 (h₁.normal J rfl) 1 b hbJ hn η _ hε'
  obtain ⟨s₂, δ₂, hs₂, hδ₂, htest₂⟩ :=
    isNormalOn_iff_finite_tests.1 (h₂.normal J rfl) 1 b hbJ hn (T η) _ hε'
  let : Fintype ↑(s₁ ∪ s₂) := (hs₁.union hs₂).fintype
  let e := Fintype.equivFin ↑(s₁ ∪ s₂)
  obtain ⟨z, hz, -, hzn, htest⟩ :=
    CftAnyons.StarSubalgebra.exists_norm_le_one_forall_norm_sub_lt _
      (isClosed_intertwinedAlgebra h₁ h₂ T) b hb hsa hn (fun i ↦ (e.symm i : H)) (lt_min hδ₁ hδ₂)
  have hclose (ξ : H) (hξ : ξ ∈ s₁ ∪ s₂) : ‖z ξ - b ξ‖ < min δ₁ δ₂ := by
    simpa only [e.symm_apply_apply, norm_sub_rev] using htest (e ⟨ξ, hξ⟩)
  have hz₁ := htest₁ z hz.1 hzn fun ξ hξ ↦ (hclose ξ (.inl hξ)).trans_le (min_le_left _ _)
  have hz₂ := htest₂ z hz.1 hzn fun ξ hξ ↦ (hclose ξ (.inr hξ)).trans_le (min_le_right _ _)
  have hzT : T (π₁ z η) = π₂ z (T η) := congr($(hz.2.1) η)
  calc dist (T (π₁ b η)) (π₂ b (T η))
      ≤ dist (T (π₁ b η)) (T (π₁ z η)) + dist (T (π₁ z η)) (π₂ b (T η)) := dist_triangle _ _ _
    _ ≤ ‖T‖ * (ε / (‖T‖ + 1)) + ε / (‖T‖ + 1) := by
      refine add_le_add ?_ (by rw [hzT, dist_eq_norm]; exact hz₂.le)
      rw [dist_eq_norm, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
      exact T.le_opNorm_of_le hz₁.le
    _ = ε := by field_simp

end Extension

/-- An operator that intertwines two locally normal representations of the algebra of an arc `J` on
smaller arcs whose algebras generate it intertwines them on `J`.
`module: intertwiner-slices.extend` -/
theorem IsLocallyNormalRep.intertwines_of_generating {H K₁ K₂ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {A : CircleNet H} {J : ProperArc} {π₁ : (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)}
    {π₂ : (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)} (h₁ : A.IsLocallyNormalRep {J} π₁)
    (h₂ : A.IsLocallyNormalRep {J} π₂) {G : Set ProperArc} (hG : ∀ K ∈ G, K ≤ J)
    (hgen : (A.algebras J : Set (H →L[ℂ] H)) =
      centralizer (centralizer (⋃ K ∈ G, (A.algebras K : Set (H →L[ℂ] H)))))
    {T : K₁ →L[ℂ] K₂} (hT : ∀ K ∈ G, ∀ a ∈ A.algebras K, T ∘L π₁ a = π₂ a ∘L T) :
    ∀ a ∈ A.algebras J, T ∘L π₁ a = π₂ a ∘L T := by
  have hsub : (⋃ K ∈ G, (A.algebras K : Set (H →L[ℂ] H))) ⊆ intertwinedAlgebra h₁ h₂ T :=
    iUnion₂_subset fun K hK a ha ↦
      ⟨A.algebras.monotone (hG K hK) ha, hT K hK a ha, hT K hK _ (star_mem ha)⟩
  -- self-adjoint members, by scaling to norm at most one
  have hsa (b : H →L[ℂ] H) (hb : b ∈ A.algebras J) (hs : IsSelfAdjoint b) :
      T ∘L π₁ b = π₂ b ∘L T := by
    have hr : 0 < ‖b‖ + 1 := by positivity
    have hrC : ((‖b‖ + 1 : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hr.ne')
    have hmem := (A.algebras J).toStarSubalgebra.smul_mem hb ((‖b‖ + 1 : ℝ) : ℂ)⁻¹
    have h := intertwines_of_isSelfAdjoint_of_norm_le_one h₁ h₂ T hmem
      (centralizer_subset (centralizer_subset hsub) (hgen.subset hmem))
      (IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) hs) (by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_eq_div,
          div_le_one hr]
        exact (lt_add_one _).le)
    rw [h₁.map_smul J rfl _ b hb, h₂.map_smul J rfl _ b hb, comp_smul, smul_comp] at h
    exact smul_right_injective _ hrC h
  intro a ha
  let x : (A.algebras J).toStarSubalgebra := ⟨a, ha⟩
  have hre := (realPart x).val.property
  have him := (imaginaryPart x).val.property
  have hsum : ((realPart x).val : H →L[ℂ] H) + Complex.I • ((imaginaryPart x).val : H →L[ℂ] H) =
      a := congrArg Subtype.val (realPart_add_I_smul_imaginaryPart x)
  have himI := (A.algebras J).toStarSubalgebra.smul_mem him Complex.I
  rw [← hsum, h₁.map_add J rfl _ hre _ himI, h₂.map_add J rfl _ hre _ himI,
    h₁.map_smul J rfl _ _ him, h₂.map_smul J rfl _ _ him, comp_add, add_comp, comp_smul, smul_comp,
    hsa _ hre (congrArg Subtype.val (realPart x).property),
    hsa _ him (congrArg Subtype.val (imaginaryPart x).property)]

/-! ### Slices of an operator on the tensor square -/

section Slices

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The slice of an operator on `H ⊗ H` between the vectors `η` and `ζ` of the second factor. -/
private noncomputable def slice (X : H ⊗̂ H →L[ℂ] H ⊗̂ H) (η ζ : H) : H →L[ℂ] H :=
  adjoint (HilbertTensor.tmul.flip η) ∘L X ∘L HilbertTensor.tmul.flip ζ

private theorem inner_slice (X : H ⊗̂ H →L[ℂ] H ⊗̂ H) (η ζ ξ ξ' : H) :
    inner ℂ ξ (slice X η ζ ξ') =
      inner ℂ (HilbertTensor.tmul ξ η) (X (HilbertTensor.tmul ξ' ζ)) := by
  simp [slice, adjoint_inner_right]

/-- An operator all of whose slices vanish is zero. -/
private theorem eq_zero_of_slice {X : H ⊗̂ H →L[ℂ] H ⊗̂ H} (h : ∀ η ζ, slice X η ζ = 0) : X = 0 :=
  HilbertTensor.ext_tmul fun ξ' ζ ↦ HilbertTensor.ext_inner_left fun ξ η ↦ by
    rw [← inner_slice, h]; simp

/-- Slices keep an intertwining relation in the first factor. -/
private theorem slice_mul {X : H ⊗̂ H →L[ℂ] H ⊗̂ H} {c d : H →L[ℂ] H}
    (h : X * HilbertTensor.map c 1 = HilbertTensor.map d 1 * X) (η ζ : H) :
    slice X η ζ * c = d * slice X η ζ := by
  refine ContinuousLinearMap.ext fun ξ' ↦ ext_inner_left ℂ fun ξ ↦ ?_
  have h' : X (HilbertTensor.tmul (c ξ') ζ) =
      HilbertTensor.map d 1 (X (HilbertTensor.tmul ξ' ζ)) := by
    simpa using congr($h (HilbertTensor.tmul ξ' ζ))
  calc inner ℂ ξ (slice X η ζ (c ξ'))
      = inner ℂ (HilbertTensor.map (adjoint d) (adjoint 1) (HilbertTensor.tmul ξ η))
          (X (HilbertTensor.tmul ξ' ζ)) := by
        rw [inner_slice, h', ← HilbertTensor.adjoint_map, adjoint_inner_left]
    _ = inner ℂ (adjoint d ξ) (slice X η ζ ξ') := by
        rw [inner_slice, HilbertTensor.map_tmul, ← star_eq_adjoint 1, star_one, one_apply_eq_self]
    _ = inner ℂ ξ (d (slice X η ζ ξ')) := adjoint_inner_left _ _ _

end Slices

/-- A proper arc that misses the finite boundary of a bounded arc lies in it or is disjoint from
it. -/
private theorem exists_finite_le_or_disjoint {I : ProperArc} (hI : I.IsBounded) :
    ∃ F : Set (OnePoint ℝ), F.Finite ∧ ∀ K : ProperArc, Disjoint (K : Set (OnePoint ℝ)) F →
      K ≤ I ∨ Disjoint (K : Set (OnePoint ℝ)) I := by
  obtain ⟨a, b, hab, rfl⟩ := hI.eq_ofIoo
  refine ⟨{(a : OnePoint ℝ), (b : OnePoint ℝ)}, by simp, fun K hK ↦ ?_⟩
  -- on `K` the interval agrees with its closure
  have key : ∀ z ∈ (K : Set (OnePoint ℝ)), z ∈ closure (ProperArc.ofIoo a b hab : Set _) →
      z ∈ (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) := by
    intro z hzK hz
    rw [ProperArc.coe_ofIoo] at hz ⊢
    obtain ⟨t, ht, rfl⟩ := closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image OnePoint.continuous_coe).isClosed hz
    have hne := disjoint_left.1 hK hzK
    simp only [mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe, not_or] at hne
    exact mem_image_of_mem _ ⟨ht.1.lt_of_ne' hne.1, ht.2.lt_of_ne hne.2⟩
  by_contra! h
  obtain ⟨x, hxK, hxI⟩ := not_subset.1 h.1
  obtain ⟨y, hyK, hyI⟩ := not_disjoint_iff.1 h.2
  obtain ⟨z, -, hz, hz'⟩ := K.isConnected.isPreconnected _ _ (ProperArc.ofIoo a b hab).isOpen
    isClosed_closure.isOpen_compl
    (fun z hz ↦ (em (z ∈ closure (ProperArc.ofIoo a b hab : Set _))).imp (key z hz) id)
    ⟨y, hyK, hyI⟩ ⟨x, hxK, fun hx ↦ hxI (key x hxK hx)⟩
  exact hz' (subset_closure hz)

/-- An operator in `A(I)` that intertwines two endomorphisms localised in `I` on `A(I)` intertwines
them on every bounded arc. -/
private theorem intertwines_of_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : CircleNet H} (hadd : A.IsStronglyAdditive) {I : ProperArc}
    {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : A.IsLocalisedIn ρ I) (hσ : A.IsLocalisedIn σ I)
    {S : H →L[ℂ] H} (hS : S ∈ A.algebras I) (hSi : ∀ a ∈ A.algebras I, S * ρ a = σ a * S)
    {J : ProperArc} (hJ : J.IsBounded) : ∀ a ∈ A.algebras J, S ∘L ρ a = σ a ∘L S := by
  obtain ⟨F, hF, hFI⟩ := exists_finite_le_or_disjoint hρ.bounded
  have hsub : ({J} : Set ProperArc) ⊆ {J | J.IsBounded} := singleton_subset_iff.2 hJ
  refine (hρ.rep.mono hsub).intertwines_of_generating (hσ.rep.mono hsub)
    (G := {K | K ≤ J ∧ Disjoint (K : Set (OnePoint ℝ)) F}) (fun K hK ↦ hK.1) ?_ ?_
  · rw [hadd.generated_off_finite J hF, iUnion_subtype]
    rfl
  · rintro K ⟨hKJ, hKF⟩ a ha
    rcases hFI K hKF with hK | hK
    · exact hSi a (A.algebras.monotone hK ha)
    · have hKb : K.IsBounded := fun h ↦ hJ (closure_mono hKJ h)
      rw [hρ.localised K hKb hK a ha, hσ.localised K hKb hK a ha]
      exact (A.locality hK a ha S hS).eq.symm

/-- Let `ρ` and `σ` be disjoint and localised in `I₁`. An operator in the algebra of `I₁` and `I₂`
that intertwines `ρ` and `σ` on the algebra of `I₁` is zero.
`module: intertwiner-slices.vanish` -/
theorem AreDisjoint.eq_zero_of_mem_twoArcAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} (hadd : A.IsStronglyAdditive)
    (hs : A.HasSpatialSplit) {I₁ I₂ : ProperArc}
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : A.IsLocalisedIn ρ I₁) (hσ : A.IsLocalisedIn σ I₁)
    (hd : A.AreDisjoint ρ σ) {T : H →L[ℂ] H} (hT : T ∈ A.twoArcAlgebra I₁ I₂)
    (hTi : ∀ a ∈ A.algebras I₁, T * ρ a = σ a * T) : T = 0 := by
  obtain ⟨W, hW⟩ := hs I₁ I₂ h₁₂
  have hW₁ (a : H →L[ℂ] H) (ha : a ∈ A.algebras I₁) :
      W.conjStarAlgEquiv a = HilbertTensor.map a 1 := by simpa using hW a ha 1 (one_mem _)
  have hW₂ (b : H →L[ℂ] H) (hb : b ∈ A.algebras I₂) :
      W.conjStarAlgEquiv b = HilbertTensor.map 1 b := by simpa using hW 1 (one_mem _) b hb
  set X := W.conjStarAlgEquiv T
  have hX (a : H →L[ℂ] H) (ha : a ∈ A.algebras I₁) :
      X * HilbertTensor.map (ρ a) 1 = HilbertTensor.map (σ a) 1 * X := by
    rw [← hW₁ _ (hρ.endo I₁ hρ.bounded le_rfl a ha), ← hW₁ _ (hσ.endo I₁ hρ.bounded le_rfl a ha),
      ← map_mul, ← map_mul, hTi a ha]
  -- `X` commutes with `c ⊗ 1` for `c` in the commutant of the algebra of `I₁`
  have hXc (c : H →L[ℂ] H) (hc : c ∈ centralizer (A.algebras I₁ : Set (H →L[ℂ] H))) :
      X * HilbertTensor.map c 1 = HilbertTensor.map c 1 * X := by
    have hmem : W.conjStarAlgEquiv.symm (HilbertTensor.map c 1) ∈
        centralizer (A.algebras I₁ ∪ A.algebras I₂ : Set (H →L[ℂ] H)) := by
      rintro b (hb | hb)
      · refine W.conjStarAlgEquiv.injective
          (show W.conjStarAlgEquiv (b * _) = W.conjStarAlgEquiv (_ * b) from ?_)
        rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply, hW₁ b hb, mul_def, mul_def,
          ← HilbertTensor.map_comp, ← HilbertTensor.map_comp, ← mul_def, hc b hb]
        rfl
      · refine W.conjStarAlgEquiv.injective
          (show W.conjStarAlgEquiv (b * _) = W.conjStarAlgEquiv (_ * b) from ?_)
        rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply, hW₂ b hb, mul_def, mul_def,
          ← HilbertTensor.map_comp, ← HilbertTensor.map_comp]
        rfl
    rw [← SetLike.mem_coe, coe_twoArcAlgebra] at hT
    have h := congrArg W.conjStarAlgEquiv (hT _ hmem)
    rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hslice (η ζ : H) : slice X η ζ = 0 := by
    refine hd _ fun J hJ ↦ intertwines_of_mem hadd hρ hσ ?_ (fun a ha ↦ slice_mul (hX a ha) η ζ) hJ
    rw [← SetLike.mem_coe, ← (A.algebras I₁).centralizer_centralizer]
    exact fun c hc ↦ (slice_mul (hXc c hc) η ζ).symm
  exact (map_eq_zero_iff _ W.conjStarAlgEquiv.injective).1 (eq_zero_of_slice hslice)

end CircleNet
end CftAnyons
